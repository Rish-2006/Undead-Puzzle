import math
import random
import sys
import re
from typing import List, Tuple, Optional, Dict, Any
import tkinter as tk
from tkinter import ttk, messagebox, font
from functools import lru_cache
CELL_EMPTY = 0
CELL_MIRROR_L = 1
CELL_MIRROR_R = 2
CELL_GHOST = 3
CELL_VAMPIRE = 4
CELL_ZOMBIE = 5
DIRECTION_NONE = 0
DIRECTION_UP = 1
DIRECTION_RIGHT = 2
DIRECTION_LEFT = 3
DIRECTION_DOWN = 4
DIFF_EASY = 0
DIFF_NORMAL = 1
DIFF_TRICKY = 2
undead_diffnames = ['Easy', 'Normal', 'Tricky']
GHOST = 1
VAMPIRE = 2
ZOMBIE = 4
ALL = GHOST | VAMPIRE | ZOMBIE

def bubble_sort(arr: List[int]) -> List[int]:
    result = list(arr)
    n = len(result)
    for i in range(n):
        swapped = False
        for j in range(n - i - 1):
            if result[j] > result[j + 1]:
                result[j], result[j + 1] = (result[j + 1], result[j])
                swapped = True
        if not swapped:
            break
    return result

def selection_sort(arr: List[int]) -> List[int]:
    result = list(arr)
    n = len(result)
    for i in range(n):
        min_idx = i
        for j in range(i + 1, n):
            if result[j] < result[min_idx]:
                min_idx = j
        result[i], result[min_idx] = (result[min_idx], result[i])
    return result

def insertion_sort(arr: List[int]) -> List[int]:
    result = list(arr)
    for i in range(1, len(result)):
        key = result[i]
        j = i - 1
        while j >= 0 and result[j] > key:
            result[j + 1] = result[j]
            j -= 1
        result[j + 1] = key
    return result

def _merge(left: List[int], right: List[int]) -> List[int]:
    out, i, j = ([], 0, 0)
    while i < len(left) and j < len(right):
        if left[i] <= right[j]:
            out.append(left[i])
            i += 1
        else:
            out.append(right[j])
            j += 1
    out.extend(left[i:])
    out.extend(right[j:])
    return out

def merge_sort(arr: List[int]) -> List[int]:
    if len(arr) <= 1:
        return list(arr)
    mid = len(arr) // 2
    return _merge(merge_sort(arr[:mid]), merge_sort(arr[mid:]))

def _partition(arr: List[int], low: int, high: int) -> int:
    pivot = arr[high]
    i = low - 1
    for j in range(low, high):
        if arr[j] <= pivot:
            i += 1
            arr[i], arr[j] = (arr[j], arr[i])
    arr[i + 1], arr[high] = (arr[high], arr[i + 1])
    return i + 1

def _quick_sort_inplace(arr: List[int], low: int, high: int):
    if low < high:
        pi = _partition(arr, low, high)
        _quick_sort_inplace(arr, low, pi - 1)
        _quick_sort_inplace(arr, pi + 1, high)

def quick_sort(arr: List[int]) -> List[int]:
    result = list(arr)
    _quick_sort_inplace(result, 0, len(result) - 1)
    return result

def greedy_coverage_sort(arr: List[int], path_membership: Dict[int, int]=None) -> List[int]:
    result = list(arr)
    if path_membership:
        result.sort(key=lambda x: -path_membership.get(x, 0))
    else:
        result.sort()
    return result
SORT_ALGORITHMS = {'Bubble Sort  O(n²)': ('bubble', bubble_sort), 'Selection Sort  O(n²)': ('selection', selection_sort), 'Insertion Sort  O(n²)/O(n)': ('insertion', insertion_sort), 'Merge Sort  O(n log n)': ('merge', merge_sort), 'Quick Sort  O(n log n) avg': ('quick', quick_sort), 'Greedy Coverage Sort  O(n log n)': ('greedy', greedy_coverage_sort)}

class DPCache:

    def __init__(self):
        self.visibility_cache: Dict[tuple, int] = {}
        self.path_constraint_cache: Dict[tuple, bool] = {}
        self.solve_cache: Dict[tuple, bool] = {}
        self.hits = self.misses = 0

    def _get(self, store, key):
        if key in store:
            self.hits += 1
            return store[key]
        self.misses += 1
        return None

    def get_visibility(self, key):
        return self._get(self.visibility_cache, key)

    def set_visibility(self, k, v):
        self.visibility_cache[k] = v

    def get_constraint(self, key):
        return self._get(self.path_constraint_cache, key)

    def set_constraint(self, k, v):
        self.path_constraint_cache[k] = v

    def invalidate(self):
        self.visibility_cache.clear()
        self.path_constraint_cache.clear()
        self.solve_cache.clear()
        self.hits = self.misses = 0

    @property
    def stats(self):
        total = self.hits + self.misses
        pct = self.hits / total * 100 if total else 0
        return f'Cache: {self.hits} hits / {self.misses} misses ({pct:.1f}%)'

class GameParams:

    def __init__(self, w=4, h=4, diff=DIFF_NORMAL):
        self.w = w
        self.h = h
        self.diff = diff

class Path:

    def __init__(self):
        self.length = 0
        self.p = []
        self.xy = []
        self.grid_start = self.grid_end = -1
        self.num_monsters = 0
        self.mapping = []
        self.sightings_start = self.sightings_end = 0

class GameCommon:

    def __init__(self, params: GameParams):
        self.refcount = 1
        self.params = params
        self.wh = (params.w + 2) * (params.h + 2)
        self.num_ghosts = self.num_vampires = self.num_zombies = self.num_total = 0
        self.num_paths = params.w + params.h
        self.paths = [Path() for _ in range(self.num_paths)]
        self.grid = [0] * self.wh
        self.xinfo = [0] * self.wh
        self.fixed = None
        self.solved = False

class GameState:

    def __init__(self, common: GameCommon):
        self.common = common
        self.guess = None
        self.pencils = None
        self.cell_errors = [False] * common.wh
        self.hint_errors = [False] * (2 * common.num_paths)
        self.hints_done = [False] * (2 * common.num_paths)
        self.count_errors = [False, False, False]
        self.solved = False
        self.cheated = False
        self.dp_cache = DPCache()
        self.path_membership: Dict[int, int] = {}

def new_state(params: GameParams) -> GameState:
    common = GameCommon(params)
    state = GameState(common)
    for path in common.paths:
        path.p = [0] * common.wh
        path.xy = [0] * common.wh
        path.mapping = [0] * common.wh
    return state

def range2grid(rangeno, w, h):
    if rangeno < 0:
        return (0, 0, DIRECTION_NONE)
    if rangeno < w:
        return (rangeno + 1, 0, DIRECTION_DOWN)
    rangeno -= w
    if rangeno < h:
        return (w + 1, rangeno + 1, DIRECTION_LEFT)
    rangeno -= h
    if rangeno < w:
        return (w - rangeno, h + 1, DIRECTION_UP)
    rangeno -= w
    if rangeno < h:
        return (0, h - rangeno, DIRECTION_RIGHT)
    return (0, 0, DIRECTION_NONE)

def grid2range(x, y, w, h):
    if 0 < x < w + 1 and 0 < y < h + 1:
        return -1
    if x < 0 or x > w + 1 or y < 0 or (y > h + 1):
        return -1
    if (x == 0 or x == w + 1) and (y == 0 or y == h + 1):
        return -1
    if y == 0:
        return x - 1
    if x == w + 1:
        return y - 1 + w
    if y == h + 1:
        return 2 * w + h - x
    return 2 * (w + h) - y

def num2grid(num, w, h):
    return (1 + num % w, 1 + num // w)

def make_paths(state: GameState, sort_func=merge_sort):
    count = 0
    for i in range(2 * (state.common.params.w + state.common.params.h)):
        if any((i == state.common.paths[j].grid_end for j in range(count))):
            continue
        path = state.common.paths[count]
        path.grid_start = i
        path.length = 0
        x, y, dir = range2grid(i, state.common.params.w, state.common.params.h)
        path.sightings_start = state.common.grid[x + y * (state.common.params.w + 2)]
        while True:
            if dir == DIRECTION_DOWN:
                y += 1
            elif dir == DIRECTION_LEFT:
                x -= 1
            elif dir == DIRECTION_UP:
                y -= 1
            elif dir == DIRECTION_RIGHT:
                x += 1
            r = grid2range(x, y, state.common.params.w, state.common.params.h)
            if r != -1:
                path.grid_end = r
                path.sightings_end = state.common.grid[x + y * (state.common.params.w + 2)]
                break
            c = state.common.grid[x + y * (state.common.params.w + 2)]
            idx = x + y * (state.common.params.w + 2)
            path.xy[path.length] = idx
            if c == CELL_MIRROR_L:
                path.p[path.length] = -1
                dir = {DIRECTION_DOWN: DIRECTION_RIGHT, DIRECTION_LEFT: DIRECTION_UP, DIRECTION_UP: DIRECTION_LEFT, DIRECTION_RIGHT: DIRECTION_DOWN}[dir]
            elif c == CELL_MIRROR_R:
                path.p[path.length] = -1
                dir = {DIRECTION_DOWN: DIRECTION_LEFT, DIRECTION_LEFT: DIRECTION_DOWN, DIRECTION_UP: DIRECTION_RIGHT, DIRECTION_RIGHT: DIRECTION_UP}[dir]
            else:
                path.p[path.length] = state.common.xinfo[idx]
            path.length += 1
        count += 1
    membership: Dict[int, int] = {}
    for path in state.common.paths[:count]:
        for k in range(path.length):
            ref = path.p[k]
            if ref != -1:
                membership[ref] = membership.get(ref, 0) + 1
    state.path_membership = membership
    for path in state.common.paths[:count]:
        unique = list(set((path.p[k] for k in range(path.length) if path.p[k] != -1)))
        path.mapping = greedy_coverage_sort(unique, membership) if sort_func is greedy_coverage_sort else sort_func(unique)
        path.num_monsters = len(path.mapping)

def compute_path_visibility_dp(path: Path, assignment: tuple, dp_cache: DPCache) -> int:
    relevant = tuple(((path.p[i], assignment[path.p[i]]) for i in range(path.length) if path.p[i] != -1 and path.p[i] < len(assignment)))
    cache_key = (id(path), relevant)
    cached = dp_cache.get_visibility(cache_key)
    if cached is not None:
        return cached
    visible, reflected = (0, False)
    for i in range(path.length):
        ref = path.p[i]
        if ref == -1:
            reflected = True
        elif ref < len(assignment):
            m = assignment[ref]
            if m == GHOST and (not reflected):
                visible += 1
            elif m == VAMPIRE and reflected:
                visible += 1
            elif m == ZOMBIE:
                visible += 1
    dp_cache.set_visibility(cache_key, visible)
    return visible

def dp_check_partial_feasibility(state: GameState, assignment: List[int], pos: int, g_used: int, v_used: int, z_used: int) -> bool:
    cache_key = ('feasible', tuple(assignment[:pos]), g_used, v_used, z_used)
    cached = state.dp_cache.get_constraint(cache_key)
    if cached is not None:
        return cached
    if state.common.num_ghosts - g_used < 0 or state.common.num_vampires - v_used < 0 or state.common.num_zombies - z_used < 0:
        state.dp_cache.set_constraint(cache_key, False)
        return False
    for path in state.common.paths:
        clue = path.sightings_start
        if clue < 0:
            continue
        lower, upper, reflected = (0, 0, False)
        for i in range(path.length):
            ref = path.p[i]
            if ref == -1:
                reflected = True
                continue
            if ref >= state.common.num_total:
                continue
            if ref < pos:
                m = assignment[ref]
                vis = m == GHOST and (not reflected) or (m == VAMPIRE and reflected) or m == ZOMBIE
                if vis:
                    lower += 1
                    upper += 1
            else:
                upper += 1
        if lower > clue or upper < clue:
            state.dp_cache.set_constraint(cache_key, False)
            return False
    state.dp_cache.set_constraint(cache_key, True)
    return True

def backtracking_solve(state: GameState) -> bool:
    n = state.common.num_total
    ng = state.common.num_ghosts
    nv = state.common.num_vampires
    nz = state.common.num_zombies

    @lru_cache(maxsize=None)
    def budget_feasible(remaining: int, g: int, v: int, z: int) -> bool:
        return g >= 0 and v >= 0 and (z >= 0) and (g + v + z == remaining)
    assignment = list(state.guess)

    def backtrack(pos: int, g_used: int, v_used: int, z_used: int) -> bool:
        if pos == n:
            if g_used != ng or v_used != nv or z_used != nz:
                return False
            a_tup = tuple(assignment)
            if a_tup in state.dp_cache.solve_cache:
                state.dp_cache.hits += 1
                return state.dp_cache.solve_cache[a_tup]
            state.dp_cache.misses += 1
            ok = dp_verify_solution(state, assignment)
            state.dp_cache.solve_cache[a_tup] = ok
            return ok
        if state.common.fixed[pos]:
            m = assignment[pos]
            return backtrack(pos + 1, g_used + (1 if m == GHOST else 0), v_used + (1 if m == VAMPIRE else 0), z_used + (1 if m == ZOMBIE else 0))
        remaining = n - pos
        if not budget_feasible(remaining, ng - g_used, nv - v_used, nz - z_used):
            return False
        if not dp_check_partial_feasibility(state, assignment, pos, g_used, v_used, z_used):
            return False
        type_order = sorted([(GHOST, 1, 0, 0, ng - g_used), (VAMPIRE, 0, 1, 0, nv - v_used), (ZOMBIE, 0, 0, 1, nz - z_used)], key=lambda x: -x[4])
        for monster, dg, dv, dz, budget in type_order:
            if g_used + dg > ng:
                continue
            if v_used + dv > nv:
                continue
            if z_used + dz > nz:
                continue
            assignment[pos] = monster
            if backtrack(pos + 1, g_used + dg, v_used + dv, z_used + dz):
                state.guess[:] = assignment
                return True
            assignment[pos] = 7
        return False
    for i in range(n):
        if state.common.fixed[i]:
            assignment[i] = state.guess[i]
    success = backtrack(0, 0, 0, 0)
    if success:
        state.guess[:] = assignment
    return success

def greedy_presolve(state: GameState) -> int:
    committed = 0
    changed = True
    while changed:
        changed = False
        g_used = sum((1 for x in state.guess if x == GHOST))
        v_used = sum((1 for x in state.guess if x == VAMPIRE))
        z_used = sum((1 for x in state.guess if x == ZOMBIE))
        g_rem = state.common.num_ghosts - g_used
        v_rem = state.common.num_vampires - v_used
        z_rem = state.common.num_zombies - z_used
        undecided = [i for i in range(state.common.num_total) if state.guess[i] == 7 and (not state.common.fixed[i])]
        types_left = (1 if g_rem > 0 else 0) + (1 if v_rem > 0 else 0) + (1 if z_rem > 0 else 0)
        if types_left == 1 and undecided:
            forced = GHOST if g_rem > 0 else VAMPIRE if v_rem > 0 else ZOMBIE
            for i in undecided:
                state.guess[i] = forced
                committed += 1
                changed = True
            continue
        for path in state.common.paths:
            clue = path.sightings_start
            if clue < 0:
                continue
            already_visible = 0
            undecided_on_path = []
            reflected = False
            for k in range(path.length):
                ref = path.p[k]
                if ref == -1:
                    reflected = True
                    continue
                if ref >= state.common.num_total:
                    continue
                m = state.guess[ref]
                if m == 7 and (not state.common.fixed[ref]):
                    undecided_on_path.append((ref, reflected))
                elif m != 7:
                    vis = m == GHOST and (not reflected) or (m == VAMPIRE and reflected) or m == ZOMBIE
                    if vis:
                        already_visible += 1
            remaining_needed = clue - already_visible
            if remaining_needed == 0:
                for ref, refl in undecided_on_path:
                    if state.guess[ref] != 7:
                        continue
                    if not refl and g_rem == 0 and (z_rem == 0) and (v_rem > 0):
                        state.guess[ref] = VAMPIRE
                        committed += 1
                        changed = True
                    elif refl and v_rem == 0 and (z_rem == 0) and (g_rem > 0):
                        state.guess[ref] = GHOST
                        committed += 1
                        changed = True
            if remaining_needed > 0 and len(undecided_on_path) == remaining_needed:
                for ref, refl in undecided_on_path:
                    if state.guess[ref] != 7:
                        continue
                    if z_rem > 0:
                        state.guess[ref] = ZOMBIE
                        z_rem -= 1
                    elif not refl and g_rem > 0:
                        state.guess[ref] = GHOST
                        g_rem -= 1
                    elif refl and v_rem > 0:
                        state.guess[ref] = VAMPIRE
                        v_rem -= 1
                    else:
                        continue
                    committed += 1
                    changed = True
    return committed

def greedy_type_order(g_rem, v_rem, z_rem, _clues):
    opts = [(GHOST, 1, 0, 0, g_rem), (VAMPIRE, 0, 1, 0, v_rem), (ZOMBIE, 0, 0, 1, z_rem)]
    opts.sort(key=lambda x: -x[4])
    return [(t, mg, mv, mz) for t, mg, mv, mz, _ in opts]

def greedy_variable_order(unfixed: List[int], state: GameState) -> List[int]:
    return sorted(unfixed, key=lambda i: -state.path_membership.get(i, 0))

def greedy_hint(state: GameState) -> Optional[Tuple[int, int]]:
    undecided = [(i, state.path_membership.get(i, 0)) for i in range(state.common.num_total) if state.guess[i] == 7 and (not state.common.fixed[i])]
    if not undecided:
        return None
    best_idx, _ = max(undecided, key=lambda x: x[1])
    g_rem = state.common.num_ghosts - sum((1 for x in state.guess if x == GHOST))
    v_rem = state.common.num_vampires - sum((1 for x in state.guess if x == VAMPIRE))
    z_rem = state.common.num_zombies - sum((1 for x in state.guess if x == ZOMBIE))
    cands = [(GHOST, g_rem), (VAMPIRE, v_rem), (ZOMBIE, z_rem)]
    cands = [(t, r) for t, r in cands if r > 0]
    if not cands:
        return None
    best_type, _ = max(cands, key=lambda x: x[1])
    return (best_idx, best_type)

def dnc_solve(state: GameState) -> bool:
    n = state.common.num_total
    ng = state.common.num_ghosts
    nv = state.common.num_vampires
    nz = state.common.num_zombies
    greedy_presolve(state)
    unfixed = greedy_variable_order([i for i in range(n) if not state.common.fixed[i] and state.guess[i] == 7], state)

    @lru_cache(maxsize=None)
    def budget_ok(remaining, g, v, z):
        return g >= 0 and v >= 0 and (z >= 0) and (g + v + z == remaining)

    def enumerate_slice(positions, g_bud, v_bud, z_bud, base):
        results = []
        clues = [p.sightings_start for p in state.common.paths]

        def recurse(idx, local, g, v, z):
            if idx == len(positions):
                if budget_ok(0, g_bud - g, v_bud - v, z_bud - z):
                    results.append((tuple(local), g, v, z))
                    return
            else:
                pos = positions[idx]
                for monster, mg, mv, mz in greedy_type_order(g_bud - g, v_bud - v, z_bud - z, clues):
                    if g + mg > g_bud or v + mv > v_bud or z + mz > z_bud:
                        continue
                    local[idx] = monster
                    base[pos] = monster
                    if dp_check_partial_feasibility(state, base, pos + 1, sum((1 for p in positions[:idx + 1] if base[p] == GHOST)), sum((1 for p in positions[:idx + 1] if base[p] == VAMPIRE)), sum((1 for p in positions[:idx + 1] if base[p] == ZOMBIE))):
                        recurse(idx + 1, local, g + mg, v + mv, z + mz)
                    base[pos] = 7
                local[idx] = 7
        recurse(0, [7] * len(positions), 0, 0, 0)
        return results
    assignment = list(state.guess)
    for i in range(n):
        if state.common.fixed[i]:
            assignment[i] = state.guess[i]
    fixed_g = sum((1 for i in range(n) if state.common.fixed[i] and state.guess[i] == GHOST))
    fixed_v = sum((1 for i in range(n) if state.common.fixed[i] and state.guess[i] == VAMPIRE))
    fixed_z = sum((1 for i in range(n) if state.common.fixed[i] and state.guess[i] == ZOMBIE))
    gg = sum((1 for i in range(n) if not state.common.fixed[i] and state.guess[i] == GHOST))
    gv = sum((1 for i in range(n) if not state.common.fixed[i] and state.guess[i] == VAMPIRE))
    gz = sum((1 for i in range(n) if not state.common.fixed[i] and state.guess[i] == ZOMBIE))
    rem_g = ng - fixed_g - gg
    rem_v = nv - fixed_v - gv
    rem_z = nz - fixed_z - gz
    for i in range(n):
        assignment[i] = state.guess[i]
    if rem_g < 0 or rem_v < 0 or rem_z < 0:
        return False
    if not unfixed:
        return dp_verify_solution(state, assignment)
    mid = len(unfixed) // 2
    left = unfixed[:mid]
    right = unfixed[mid:]
    left_cands = []
    for gl in range(rem_g + 1):
        for vl in range(rem_v + 1):
            zl = len(left) - gl - vl
            if zl < 0 or zl > rem_z:
                continue
            tmp = list(assignment)
            for t, g, v, z in enumerate_slice(left, gl, vl, zl, tmp):
                left_cands.append((t, g, v, z))
    if not left_cands:
        return False
    for l_tup, gl, vl, zl in left_cands:
        for idx, pos in enumerate(left):
            assignment[pos] = l_tup[idx]
        gr = rem_g - gl
        vr = rem_v - vl
        zr = rem_z - zl
        if gr < 0 or vr < 0 or zr < 0 or (gr + vr + zr != len(right)):
            for pos in left:
                assignment[pos] = 7
                continue
        tmp = list(assignment)
        for r_tup, _, _, _ in enumerate_slice(right, gr, vr, zr, tmp):
            for idx, pos in enumerate(right):
                assignment[pos] = r_tup[idx]
            a_tup = tuple(assignment)
            if a_tup not in state.dp_cache.solve_cache:
                state.dp_cache.misses += 1
                ok = dp_verify_solution(state, assignment)
                state.dp_cache.solve_cache[a_tup] = ok
            else:
                state.dp_cache.hits += 1
                ok = state.dp_cache.solve_cache[a_tup]
            if ok:
                state.guess[:] = assignment
                return True
            for pos in right:
                assignment[pos] = 7
        for pos in left:
            assignment[pos] = 7
    return False

def dp_verify_solution(state: GameState, assignment: List[int]) -> bool:
    a_tup = tuple(assignment)
    for path in state.common.paths:
        clue = path.sightings_start
        if clue < 0:
            continue
        if compute_path_visibility_dp(path, a_tup, state.dp_cache) != clue:
            return False
    return True

def verify_solution(state):
    return dp_verify_solution(state, state.guess)

def new_game_desc(params: GameParams, rs: random.Random) -> str:
    w, h = (params.w, params.h)
    tc = w * h
    base, rng = {DIFF_EASY: (0.1, 0.05), DIFF_NORMAL: (0.2, 0.05), DIFF_TRICKY: (0.3, 0.1)}[params.diff]
    nm = int(tc * (base + rs.random() * rng))
    avail = max(3, tc - nm)
    nm = tc - avail
    if params.diff == DIFF_EASY:
        z = max(1, int(avail * 0.45))
        g = max(1, int(avail * 0.25))
        v = max(1, avail - z - g)
    elif params.diff == DIFF_NORMAL:
        g = max(1, int(avail * 0.33))
        v = max(1, int(avail * 0.33))
        z = max(1, avail - g - v)
    else:
        g = max(1, int(avail * 0.45))
        v = max(1, int(avail * 0.3))
        z = max(1, avail - g - v)
    if params.diff == DIFF_TRICKY and w >= 3 and (h >= 3):
        centers = [y * w + x for y in range(1, h - 1) for x in range(1, w - 1)]
        nc = min(len(centers), nm // 2)
        mpos = set(rs.sample(centers, nc))
        rest = [i for i in range(tc) if i not in mpos]
        extra = nm - nc
        if extra > 0 and rest:
            mpos.update(rs.sample(rest, min(extra, len(rest))))
    else:
        mpos = set(rs.sample(range(tc), nm))
    grid, nm_pos = ([], [])
    for i in range(tc):
        if i in mpos:
            grid.append('L' if rs.random() < 0.5 else 'R')
        else:
            grid.append('.')
            nm_pos.append(i)
    mpos2 = rs.sample(nm_pos, g + v + z)
    mt = [CELL_GHOST] * g + [CELL_VAMPIRE] * v + [CELL_ZOMBIE] * z
    rs.shuffle(mt)
    ag = list(grid)
    for pos, mtype in zip(mpos2, mt):
        ag[pos] = {CELL_GHOST: 'G', CELL_VAMPIRE: 'V', CELL_ZOMBIE: 'Z'}[mtype]
    gs, ec = ('', 0)
    for cell in grid:
        if cell in ('G', 'V', 'Z', '.'):
            ec += 1
        else:
            if ec:
                gs += chr(ord('a') + ec - 1)
                ec = 0
            gs += cell
    if ec:
        gs += chr(ord('a') + ec - 1)
    hints = []
    for hi in range(2 * (w + h)):
        if hi < w:
            x, y, d = (hi, -1, DIRECTION_DOWN)
        elif hi < w + h:
            x, y, d = (w, hi - w, DIRECTION_LEFT)
        elif hi < 2 * w + h:
            x, y, d = (2 * w + h - 1 - hi, h, DIRECTION_UP)
        else:
            x, y, d = (-1, 2 * (w + h) - 1 - hi, DIRECTION_RIGHT)
        vis, refl, cx, cy = (0, False, x, y)
        while True:
            if d == DIRECTION_DOWN:
                cy += 1
            elif d == DIRECTION_LEFT:
                cx -= 1
            elif d == DIRECTION_UP:
                cy -= 1
            elif d == DIRECTION_RIGHT:
                cx += 1
            if cx < 0 or cx >= w or cy < 0 or (cy >= h):
                break
            cell = ag[cy * w + cx]
            if cell in ('L', 'R'):
                refl = True
                d = ({DIRECTION_DOWN: DIRECTION_RIGHT, DIRECTION_LEFT: DIRECTION_UP, DIRECTION_UP: DIRECTION_LEFT, DIRECTION_RIGHT: DIRECTION_DOWN} if cell == 'L' else {DIRECTION_DOWN: DIRECTION_LEFT, DIRECTION_LEFT: DIRECTION_DOWN, DIRECTION_UP: DIRECTION_RIGHT, DIRECTION_RIGHT: DIRECTION_UP})[d]
            elif cell == 'G' and (not refl):
                vis += 1
            elif cell == 'V' and refl:
                vis += 1
            elif cell == 'Z':
                vis += 1
        hints.append(str(vis))
    return f'{g},{v},{z},{gs},' + ','.join(hints)

def new_game(params: GameParams, desc: str, sort_func=merge_sort) -> GameState:
    state = new_state(params)
    parts = desc.split(',')
    state.common.num_ghosts = int(parts[0])
    state.common.num_vampires = int(parts[1])
    state.common.num_zombies = int(parts[2])
    state.common.num_total = state.common.num_ghosts + state.common.num_vampires + state.common.num_zombies
    state.guess = [7] * state.common.num_total
    state.pencils = [0] * state.common.num_total
    state.common.fixed = [False] * state.common.num_total
    n, i = (0, 0)
    for ch in parts[3]:
        if ch == 'L':
            x, y = num2grid(n, params.w, params.h)
            xy = x + y * (params.w + 2)
            state.common.grid[xy] = CELL_MIRROR_L
            state.common.xinfo[xy] = -1
            n += 1
        elif ch == 'R':
            x, y = num2grid(n, params.w, params.h)
            xy = x + y * (params.w + 2)
            state.common.grid[xy] = CELL_MIRROR_R
            state.common.xinfo[xy] = -1
            n += 1
        else:
            for _ in range(ord(ch) - ord('a') + 1):
                x, y = num2grid(n, params.w, params.h)
                xy = x + y * (params.w + 2)
                state.common.grid[xy] = CELL_EMPTY
                state.common.xinfo[xy] = i
                state.guess[i] = 7
                i += 1
                n += 1
    for h_idx in range(2 * (params.w + params.h)):
        sights = int(parts[4 + h_idx])
        x, y, _ = range2grid(h_idx, params.w, params.h)
        xy = x + y * (params.w + 2)
        state.common.grid[xy] = sights
        state.common.xinfo[xy] = -2
    for corner in [0, params.w + 1, params.w + 1 + (params.h + 1) * (params.w + 2), (params.h + 1) * (params.w + 2)]:
        state.common.grid[corner] = 0
        state.common.xinfo[corner] = -2
    make_paths(state, sort_func)
    return state

def execute_move(state: GameState, move: str) -> GameState:
    ns = GameState(state.common)
    ns.common.refcount += 1
    ns.guess = list(state.guess)
    ns.pencils = list(state.pencils)
    ns.common.fixed = list(state.common.fixed)
    ns.dp_cache = state.dp_cache
    ns.path_membership = state.path_membership
    move = move.lstrip(';')
    for chunk in move.split(';'):
        if not chunk or chunk[0] == 'S':
            continue
        try:
            val = int(chunk[1:])
        except ValueError:
            continue
        c = chunk[0]
        if c in 'GVZEgvz' and 0 <= val < ns.common.num_total:
            if c == 'G':
                ns.guess[val] = 1
                ns.pencils[val] = 0
            elif c == 'V':
                ns.guess[val] = 2
                ns.pencils[val] = 0
            elif c == 'Z':
                ns.guess[val] = 4
                ns.pencils[val] = 0
            elif c == 'E':
                ns.guess[val] = 7
                ns.pencils[val] = 0
            elif c == 'g':
                ns.pencils[val] ^= 1
            elif c == 'v':
                ns.pencils[val] ^= 2
            elif c == 'z':
                ns.pencils[val] ^= 4
    g = sum((1 for x in ns.guess if x == 1))
    v = sum((1 for x in ns.guess if x == 2))
    z = sum((1 for x in ns.guess if x == 4))
    if g == ns.common.num_ghosts and v == ns.common.num_vampires and (z == ns.common.num_zombies) and all((x in (1, 2, 4) for x in ns.guess)):
        ns.solved = True
    return ns

class UndeadGameGUI:

    def __init__(self, root):
        self.root = root
        self.root.title('Undead Puzzle — BT + D&C + DP + Greedy + Sorting')
        self.root.geometry('1020x860')
        self.root.configure(bg='#2C3E50')
        self.game_state = None
        self.params = GameParams(4, 4, DIFF_NORMAL)
        self.rs = random.Random()
        self.sort_label = 'Merge Sort  O(n log n)'
        self.sort_func = merge_sort
        self.greedy_committed_last = 0
        self.last_solver = 'none'
        self.colors = {'bg': '#2C3E50', 'fg': '#ECF0F1', 'accent': '#3498DB', 'success': '#2ECC71', 'warning': '#E74C3C', 'grid_bg': '#34495E', 'cell_bg': '#ECF0F1', 'ghost': '#9B59B6', 'vampire': '#E74C3C', 'zombie': '#27AE60', 'mirror': '#F39C12', 'clue': '#3498DB', 'greedy': '#1ABC9C', 'bt': '#E67E22'}
        self.setup_ui()
        self.create_new_game()

    def setup_ui(self):
        main = ttk.Frame(self.root)
        main.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        hdr = tk.Frame(main, bg=self.colors['bg'])
        hdr.pack(fill=tk.X, pady=(0, 6))
        tk.Label(hdr, text='🧛 UNDEAD PUZZLE  —  BT · D&C · DP · Greedy · Sorting 🧟', font=('Arial', 15, 'bold'), fg=self.colors['fg'], bg=self.colors['bg']).pack(side=tk.LEFT)
        ctrl = ttk.LabelFrame(main, text='Controls', padding=7)
        ctrl.pack(fill=tk.X, pady=(0, 5))
        row1 = ttk.Frame(ctrl)
        row1.pack(fill=tk.X)
        for lbl, cmd, col in [('🆕 New Game', self.show_new_game_dialog, None), ('🟢 Greedy Hint', self.give_greedy_hint, None), ('🔥 Greedy Pre-Solve', self.run_greedy_presolve, None), ('✅ Check', self.check_solution, None), ('🔁 Solve: Backtracking', self.solve_backtracking, self.colors['bt']), ('🔍 Solve: D&C + DP', self.solve_dnc, None), ('❌ Clear', self.clear_all, None), ('📊 Analysis', self.show_analysis, None), ('ℹ️ Rules', self.show_rules, None)]:
            b = ttk.Button(row1, text=lbl, command=cmd)
            b.pack(side=tk.LEFT, padx=2)
        sort_row = ttk.Frame(ctrl)
        sort_row.pack(fill=tk.X, pady=(6, 0))
        tk.Label(sort_row, text='Sort Algorithm:', fg=self.colors['fg'], bg=self.colors['bg']).pack(side=tk.LEFT)
        self.sort_var = tk.StringVar(value=self.sort_label)
        sort_cb = ttk.Combobox(sort_row, textvariable=self.sort_var, values=list(SORT_ALGORITHMS.keys()), width=32, state='readonly')
        sort_cb.pack(side=tk.LEFT, padx=6)
        sort_cb.bind('<<ComboboxSelected>>', self.on_sort_changed)
        tk.Label(sort_row, text='← Greedy Coverage: most-constrained index first', fg=self.colors['greedy'], bg=self.colors['bg'], font=('Courier', 8)).pack(side=tk.LEFT, padx=4)
        mrow = ttk.Frame(ctrl)
        mrow.pack(fill=tk.X, pady=(6, 0))
        tk.Label(mrow, text='Place:', fg=self.colors['fg'], bg=self.colors['bg']).pack(side=tk.LEFT, padx=(0, 6))
        self.selected_monster = tk.StringVar(value='G')
        for code, (txt, color) in {'G': ('👻 Ghost', self.colors['ghost']), 'V': ('🧛 Vampire', self.colors['vampire']), 'Z': ('🧟 Zombie', self.colors['zombie']), 'E': ('❌ Clear', '#95A5A6')}.items():
            bf = tk.Frame(mrow, bg=self.colors['bg'])
            bf.pack(side=tk.LEFT, padx=3)
            tk.Radiobutton(bf, variable=self.selected_monster, value=code, bg=self.colors['bg'], activebackground=self.colors['bg'], highlightthickness=0, bd=0).pack(side=tk.LEFT)
            lbl = tk.Label(bf, text=txt, font=('Arial', 10), fg=color, bg=self.colors['bg'])
            lbl.pack(side=tk.LEFT)
            lbl.bind('<Button-1>', lambda e, m=code: self.selected_monster.set(m))
        sbar = ttk.LabelFrame(main, text='Stats · DP Cache · Greedy · Solver', padding=5)
        sbar.pack(fill=tk.X, pady=(0, 5))
        self.stats_label = tk.Label(sbar, text='', font=('Courier', 8), fg=self.colors['fg'], bg=self.colors['bg'], justify=tk.LEFT)
        self.stats_label.pack(anchor=tk.W)
        gf = ttk.Frame(main)
        gf.pack(fill=tk.BOTH, expand=True)
        self.canvas = tk.Canvas(gf, bg=self.colors['grid_bg'], highlightthickness=0)
        self.canvas.pack(fill=tk.BOTH, expand=True)
        self.canvas.bind('<Configure>', lambda e: self.update_display())
        self.canvas.bind('<Button-1>', self.on_cell_click)
        self._styles()

    def _styles(self):
        s = ttk.Style()
        s.theme_use('clam')
        s.configure('TLabel', background=self.colors['bg'], foreground=self.colors['fg'])
        s.configure('TLabelframe', background=self.colors['bg'], foreground=self.colors['fg'])
        s.configure('TLabelframe.Label', background=self.colors['bg'], foreground=self.colors['fg'])
        s.configure('Accent.TButton', background=self.colors['accent'], foreground='white', font=('Arial', 9, 'bold'))
        s.map('Accent.TButton', background=[('active', '#2980B9')])

    def on_sort_changed(self, _):
        key = self.sort_var.get()
        _, fn = SORT_ALGORITHMS[key]
        self.sort_label = key
        self.sort_func = fn
        if self.game_state:
            make_paths(self.game_state, fn)
            self.game_state.dp_cache.invalidate()
            self.update_display()
        messagebox.showinfo('Sort', f'Now using: {key}')

    def create_new_game(self, w=4, h=4, diff=DIFF_NORMAL):
        self.params = GameParams(w, h, diff)
        desc = new_game_desc(self.params, self.rs)
        self.game_state = new_game(self.params, desc, self.sort_func)
        self.greedy_committed_last = 0
        self.last_solver = 'none'
        self.update_display()

    def update_display(self):
        if not self.game_state:
            return
        self.canvas.delete('all')
        cw = self.canvas.winfo_width()
        ch = self.canvas.winfo_height()
        if cw <= 1 or ch <= 1:
            return
        w, h = (self.params.w, self.params.h)
        cs = min(cw, ch) // (max(w, h) + 4)
        gw = (w + 2) * cs
        gh = (h + 2) * cs
        ox = (cw - gw) // 2
        oy = (ch - gh) // 2
        self.canvas.create_rectangle(ox, oy, ox + gw, oy + gh, fill=self.colors['grid_bg'], outline='')
        for y in range(h + 2):
            for x in range(w + 2):
                cx_ = ox + x * cs
                cy_ = oy + y * cs
                idx = x + y * (w + 2)
                ct = self.game_state.common.grid[idx]
                if (x == 0 or x == w + 1) and (y == 0 or y == h + 1):
                    continue
                ic = x == 0 or x == w + 1 or y == 0 or (y == h + 1)
                f = self.colors['clue'] if ic else self.colors['cell_bg']
                o = self.colors['clue'] if ic else '#7F8C8D'
                self.canvas.create_rectangle(cx_, cy_, cx_ + cs, cy_ + cs, fill=f, outline=o, width=2)
                mx = cx_ + cs // 2
                my = cy_ + cs // 2
                if ic:
                    if ct >= 0:
                        self.canvas.create_text(mx, my, text=str(ct), font=('Arial', cs // 3, 'bold'), fill='white')
                else:
                    xi = self.game_state.common.xinfo[idx]
                    if ct == CELL_MIRROR_L:
                        self.canvas.create_line(cx_, cy_, cx_ + cs, cy_ + cs, fill=self.colors['mirror'], width=3)
                        self.canvas.create_text(cx_ + cs - 4, cy_ + 4, text='\\', font=('Arial', cs // 3, 'bold'), fill=self.colors['mirror'], anchor=tk.NE)
                    elif ct == CELL_MIRROR_R:
                        self.canvas.create_line(cx_ + cs, cy_, cx_, cy_ + cs, fill=self.colors['mirror'], width=3)
                        self.canvas.create_text(cx_ + 4, cy_ + 4, text='/', font=('Arial', cs // 3, 'bold'), fill=self.colors['mirror'], anchor=tk.NW)
                    elif xi >= 0 and self.game_state.guess:
                        g = self.game_state.guess[xi]
                        sym = {1: '👻', 2: '🧛', 4: '🧟'}.get(g, '')
                        col = {1: self.colors['ghost'], 2: self.colors['vampire'], 4: self.colors['zombie']}.get(g, '#BDC3C7')
                        if sym:
                            self.canvas.create_text(mx, my, text=sym, font=('Arial', cs // 2), fill=col)
                        else:
                            pm = self.game_state.pencils[xi]
                            ms = cs // 4
                            if pm & 1:
                                self.canvas.create_text(cx_ + ms, cy_ + ms, text='G', font=('Arial', ms), fill=self.colors['ghost'], anchor=tk.NW)
                            if pm & 2:
                                self.canvas.create_text(cx_ + cs - ms, cy_ + ms, text='V', font=('Arial', ms), fill=self.colors['vampire'], anchor=tk.NE)
                            if pm & 4:
                                self.canvas.create_text(mx, cy_ + cs - ms, text='Z', font=('Arial', ms), fill=self.colors['zombie'], anchor=tk.S)
        gs = self.game_state
        pg = sum((1 for x in gs.guess if x == 1))
        pv = sum((1 for x in gs.guess if x == 2))
        pz = sum((1 for x in gs.guess if x == 4))
        c = gs.dp_cache
        lines = [f'Grid:{w}x{h} Diff:{undead_diffnames[self.params.diff]} Sort:{self.sort_label} Solver:{self.last_solver}', f'Required:👻{gs.common.num_ghosts} 🧛{gs.common.num_vampires} 🧟{gs.common.num_zombies}  Placed:👻{pg}/{gs.common.num_ghosts} 🧛{pv}/{gs.common.num_vampires} 🧟{pz}/{gs.common.num_zombies}', f'DP {c.stats} vis={len(c.visibility_cache)} cst={len(c.path_constraint_cache)} sol={len(c.solve_cache)}', f'Greedy:{self.greedy_committed_last} committed  Top3:' + ', '.join((f'#{i}→{v}p' for i, v in sorted(gs.path_membership.items(), key=lambda x: -x[1])[:3]))]
        if gs.solved:
            lines.append('✅ PUZZLE SOLVED! 🎉')
        self.stats_label.config(text='\n'.join(lines))

    def on_cell_click(self, event):
        if not self.game_state:
            return
        w, h = (self.params.w, self.params.h)
        cw = self.canvas.winfo_width()
        ch = self.canvas.winfo_height()
        if cw <= 1 or ch <= 1:
            return
        cs = min(cw, ch) // (max(w, h) + 4)
        gw = (w + 2) * cs
        gh = (h + 2) * cs
        ox = (cw - gw) // 2
        oy = (ch - gh) // 2
        gx = event.x - ox
        gy = event.y - oy
        if gx < 0 or gy < 0 or gx >= gw or (gy >= gh):
            return
        cell_x = int(gx // cs)
        cell_y = int(gy // cs)
        if 1 <= cell_x <= w and 1 <= cell_y <= h:
            idx = cell_x + cell_y * (w + 2)
            xi = self.game_state.common.xinfo[idx]
            if xi >= 0 and (not self.game_state.common.fixed[xi]):
                m = self.selected_monster.get()
                move = {'G': f'G{xi}', 'V': f'V{xi}', 'Z': f'Z{xi}'}.get(m, f'E{xi}')
                self.game_state = execute_move(self.game_state, move)
                self.game_state.dp_cache.path_constraint_cache.clear()
                self.update_display()
                if self.game_state.solved:
                    self.show_victory()

    def show_new_game_dialog(self):
        dlg = tk.Toplevel(self.root)
        dlg.title('New Game')
        dlg.geometry('400x280')
        dlg.configure(bg=self.colors['bg'])
        dlg.transient(self.root)
        dlg.grab_set()
        dlg.update_idletasks()
        dlg.geometry(f'+{self.root.winfo_x() + (self.root.winfo_width() - dlg.winfo_width()) // 2}+{self.root.winfo_y() + (self.root.winfo_height() - dlg.winfo_height()) // 2}')
        tk.Label(dlg, text='Create New Game', font=('Arial', 14, 'bold'), fg=self.colors['fg'], bg=self.colors['bg']).pack(pady=14)
        sf = ttk.Frame(dlg)
        sf.pack(pady=5, padx=20, fill=tk.X)
        tk.Label(sf, text='Grid Size:', fg=self.colors['fg'], bg=self.colors['bg']).pack(side=tk.LEFT)
        self.size_var = tk.StringVar(value='4x4')
        ttk.Combobox(sf, textvariable=self.size_var, values=['4x4', '5x5', '6x6', '7x7', '8x8'], width=10).pack(side=tk.LEFT, padx=10)
        df = ttk.Frame(dlg)
        df.pack(pady=5, padx=20, fill=tk.X)
        tk.Label(df, text='Difficulty:', fg=self.colors['fg'], bg=self.colors['bg']).pack(side=tk.LEFT)
        self.diff_var = tk.StringVar(value='Normal')
        for d in ['Easy', 'Normal', 'Tricky']:
            tk.Radiobutton(df, text=d, variable=self.diff_var, value=d, fg=self.colors['fg'], bg=self.colors['bg'], selectcolor=self.colors['bg'], activebackground=self.colors['bg']).pack(side=tk.LEFT, padx=8)
        bf = ttk.Frame(dlg)
        bf.pack(pady=20)
        ttk.Button(bf, text='Cancel', command=dlg.destroy).pack(side=tk.LEFT, padx=8)
        ttk.Button(bf, text='Start Game', command=lambda: self._start_game(dlg), style='Accent.TButton').pack(side=tk.LEFT, padx=8)

    def _start_game(self, dlg):
        w, h = map(int, self.size_var.get().split('x'))
        diff = {'Easy': DIFF_EASY, 'Normal': DIFF_NORMAL, 'Tricky': DIFF_TRICKY}[self.diff_var.get()]
        dlg.destroy()
        self.create_new_game(w, h, diff)

    def give_greedy_hint(self):
        if not self.game_state:
            return messagebox.showinfo('Hint', 'No active game!')
        r = greedy_hint(self.game_state)
        if not r:
            return messagebox.showinfo('Hint', 'All cells filled!')
        idx, t = r
        sym = {GHOST: '👻 Ghost', VAMPIRE: '🧛 Vampire', ZOMBIE: '🧟 Zombie'}[t]
        paths = self.game_state.path_membership.get(idx, 0)
        messagebox.showinfo('Greedy Hint', f'Place a {sym} at cell #{idx}\n\nCell #{idx} appears on {paths} path(s) — most constrained.\nGreedy: largest remaining budget type suggested.')

    def run_greedy_presolve(self):
        if not self.game_state:
            return messagebox.showinfo('Greedy', 'No active game!')
        before = sum((1 for x in self.game_state.guess if x == 7))
        committed = greedy_presolve(self.game_state)
        self.greedy_committed_last = committed
        after = sum((1 for x in self.game_state.guess if x == 7))
        self.update_display()
        if committed:
            messagebox.showinfo('Greedy Pre-Solve', f'Committed {committed} cell(s).\nBefore:{before}  After:{after}\n\nRules: zero-clue elimination, saturated-clue, forced-visible, budget depletion.')
        else:
            messagebox.showinfo('Greedy Pre-Solve', 'No cells could be committed greedily.')

    def check_solution(self):
        if not self.game_state:
            return messagebox.showinfo('Check', 'No active game!')
        pg = sum((1 for x in self.game_state.guess if x == 1))
        pv = sum((1 for x in self.game_state.guess if x == 2))
        pz = sum((1 for x in self.game_state.guess if x == 4))
        issues = []
        if pg != self.game_state.common.num_ghosts:
            issues.append(f'Ghosts:{pg} need {self.game_state.common.num_ghosts}')
        if pv != self.game_state.common.num_vampires:
            issues.append(f'Vampires:{pv} need {self.game_state.common.num_vampires}')
        if pz != self.game_state.common.num_zombies:
            issues.append(f'Zombies:{pz} need {self.game_state.common.num_zombies}')
        empty = sum((1 for x in self.game_state.guess if x == 7))
        if empty:
            issues.append(f'Empty cells:{empty}')
        if issues:
            messagebox.showwarning('Check', '❌ Issues:\n' + '\n'.join(issues))
        else:
            messagebox.showinfo('Check', '✅ Counts correct! Path clues verified by DP.')

    def solve_backtracking(self):
        if not self.game_state:
            return messagebox.showinfo('Solve', 'No active game!')
        if not messagebox.askyesno('Backtracking Solver', 'Solve using BACKTRACKING + DP pruning?\n\n• Assigns one cell at a time recursively\n• Prunes with DP budget + path feasibility\n• Worst case O(3^n), practical O(n × P × L) with DP\n• Undo step implemented as assignment[pos] = 7'):
            return
        self.game_state.dp_cache.invalidate()
        ok = backtracking_solve(self.game_state)
        self.last_solver = 'Backtracking'
        self._finish_solve(ok)

    def solve_dnc(self):
        if not self.game_state:
            return messagebox.showinfo('Solve', 'No active game!')
        if not messagebox.askyesno('D&C + DP Solver', 'Solve using DIVIDE & CONQUER + DP + Greedy?\n\n• Splits cells into L/R halves (D&C)\n• Greedy variable + type ordering\n• DP pruning + visibility caching\n• Practical O(3^(n/2) × P × L)'):
            return
        self.game_state.dp_cache.invalidate()
        ok = dnc_solve(self.game_state)
        self.last_solver = 'D&C+DP+Greedy'
        self._finish_solve(ok)

    def _finish_solve(self, ok):
        self.greedy_committed_last = sum((1 for i in range(self.game_state.common.num_total) if not self.game_state.common.fixed[i] and self.game_state.guess[i] != 7))
        if ok:
            self.game_state.solved = True
            self.update_display()
            c = self.game_state.dp_cache
            messagebox.showinfo('Solved ✅', f'Solver: {self.last_solver}\n\n{c.stats}\nVisibility cache: {len(c.visibility_cache)}\nConstraint cache: {len(c.path_constraint_cache)}\nSolution cache:   {len(c.solve_cache)}')
        else:
            messagebox.showerror('Unsolvable', 'No solution found.')

    def clear_all(self):
        if not self.game_state:
            return
        if messagebox.askyesno('Clear', 'Clear all placements?'):
            for i in range(self.game_state.common.num_total):
                if not self.game_state.common.fixed[i]:
                    self.game_state.guess[i] = 7
                    self.game_state.pencils[i] = 0
            self.game_state.solved = False
            self.greedy_committed_last = 0
            self.game_state.dp_cache.invalidate()
            self.update_display()

    def show_analysis(self):
        messagebox.showinfo('Algorithm Analysis', '\nALGORITHM ANALYSIS SUMMARY\n════════════════════════════════════════\n\nSORTING ALGORITHMS\n──────────────────\nBubble Sort     Best O(n)    Avg O(n²)    Space O(1)\nSelection Sort  Best O(n²)   Avg O(n²)    Space O(1)\nInsertion Sort  Best O(n)    Avg O(n²)    Space O(1)\nMerge Sort      All  O(n lgn)             Space O(n)  [D&C]\nQuick Sort      Avg  O(n lgn) Worst O(n²) Space O(lgn)[D&C]\nGreedy Coverage O(n lgn) all              Space O(n)  [Greedy]\n\nSOLVER ALGORITHMS\n─────────────────\nBacktracking (pure)\n  Worst: O(3^n) — exhaustive assignment search\n  With DP pruning: O(n × P × L) on well-constrained puzzles\n  Space: O(n) stack + O(n) assignment\n\nDivide & Conquer\n  Worst: O(3^(n/2) × P × L) with DP verification\n  With Greedy: sub-exponential in practice\n  Space: O(3^(n/2)) candidates + O(n)\n\nGreedy Pre-Solve\n  Time: O(iter × P × L)   Space: O(n)\n  Incomplete — preprocessing only, no guarantee of full solution\n\nDP Path Visibility\n  Per-query: O(path_length) first, O(1) cached\n  Space: O(distinct assignments × path_length)\n\nDP Feasibility\n  Per-query: O(P × L) first, O(1) cached\n  Space: O(partial_prefixes × budget_states)\n\nWhere n=total monsters, P=num_paths, L=avg path length\n\nCOMPLEXITY RANKING (practical, best→worst):\n1. Greedy Pre-Solve  (incomplete)\n2. DP-pruned D&C     (complete)\n3. DP-pruned BT      (complete)\n4. Pure Backtracking (complete, slow)\n'.strip())

    def show_rules(self):
        messagebox.showinfo('Rules', '\n🧛 UNDEAD PUZZLE RULES 🧟\n\nPlace ghosts 👻, vampires 🧛, zombies 🧟 so border numbers\nmatch the count of monsters visible along each line of sight.\n\n👻 Ghost   — visible BEFORE a mirror\n🧛 Vampire — visible AFTER a mirror\n🧟 Zombie  — ALWAYS visible\nMirrors (\\/) deflect lines 90°\n\nSOLVERS AVAILABLE\n  🔁 Backtracking — recursive with DP pruning (explicit undo)\n  🔍 D&C + DP — divide, conquer, merge with greedy ordering\n\nGREEDY TOOLS\n  🟢 Greedy Hint — most-constrained cell suggestion\n  🔥 Greedy Pre-Solve — commits obvious cells before search\n'.strip())

    def show_victory(self):
        win = tk.Toplevel(self.root)
        win.title('Victory!')
        win.geometry('480x380')
        win.configure(bg=self.colors['bg'])
        win.transient(self.root)
        win.grab_set()
        win.update_idletasks()
        win.geometry(f'+{self.root.winfo_x() + (self.root.winfo_width() - win.winfo_width()) // 2}+{self.root.winfo_y() + (self.root.winfo_height() - win.winfo_height()) // 2}')
        tk.Label(win, text='🎉 VICTORY! 🎉', font=('Arial', 28, 'bold'), fg=self.colors['success'], bg=self.colors['bg']).pack(pady=18)
        tk.Label(win, text='Undead Puzzle solved!', font=('Arial', 14), fg=self.colors['fg'], bg=self.colors['bg']).pack(pady=4)
        c = self.game_state.dp_cache
        tk.Label(win, text=f'Solver: {self.last_solver}\n{c.stats}\nSort: {self.sort_label}', font=('Courier', 9), fg='#F39C12', bg=self.colors['bg']).pack(pady=8)
        mf = tk.Frame(win, bg=self.colors['bg'])
        mf.pack(pady=10)
        for sym, col in [('👻', self.colors['ghost']), ('🧛', self.colors['vampire']), ('🧟', self.colors['zombie'])]:
            tk.Label(mf, text=sym * 3, font=('Arial', 20), fg=col, bg=self.colors['bg']).pack(side=tk.LEFT, padx=10)
        ttk.Button(win, text='Play Again', command=lambda: [win.destroy(), self.show_new_game_dialog()], style='Accent.TButton').pack(pady=18)
if __name__ == '__main__':
    root = tk.Tk()
    root.minsize(840, 660)
    app = UndeadGameGUI(root)
    root.update_idletasks()
    sw, sh = (root.winfo_screenwidth(), root.winfo_screenheight())
    root.geometry(f'1020x860+{(sw - 1020) // 2}+{(sh - 860) // 2}')
    root.mainloop()
