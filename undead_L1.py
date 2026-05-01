import math
import random
import sys
import re
from typing import List, Tuple, Optional, Dict, Any

# Enums
CELL_EMPTY = 0
CELL_MIRROR_L = 1
CELL_MIRROR_R = 2
CELL_GHOST = 3
CELL_VAMPIRE = 4
CELL_ZOMBIE = 5
CELL_UNDEF = 6

DIRECTION_NONE = 0
DIRECTION_UP = 1
DIRECTION_RIGHT = 2
DIRECTION_LEFT = 3
DIRECTION_DOWN = 4

DIFF_EASY = 0
DIFF_NORMAL = 1
DIFF_TRICKY = 2
DIFFCOUNT = 3

undead_diffnames = ["Easy", "Normal", "Tricky", "(count)"]
undead_diffchars = "ent"

# Colors (simplified for text-based; in GUI would use actual colors)
COL_BACKGROUND = 0
COL_GRID = 1
COL_TEXT = 2
COL_ERROR = 3
COL_HIGHLIGHT = 4
COL_FLASH = 5
COL_GHOST = 6
COL_ZOMBIE = 7
COL_VAMPIRE = 8
COL_DONE = 9
NCOLOURS = 10

class GameParams:
    # Constructor name fixed: __init__
    def __init__(self, w: int = 4, h: int = 4, diff: int = DIFF_NORMAL):
        self.w = w
        self.h = h
        self.diff = diff

def default_params() -> GameParams:
    return GameParams(4, 4, DIFF_NORMAL)

undead_presets = [
    GameParams(4, 4, DIFF_EASY),
    GameParams(4, 4, DIFF_NORMAL),
    GameParams(4, 4, DIFF_TRICKY),
    GameParams(5, 5, DIFF_EASY),
    GameParams(5, 5, DIFF_NORMAL),
    GameParams(5, 5, DIFF_TRICKY),
    GameParams(7, 7, DIFF_EASY),
    GameParams(7, 7, DIFF_NORMAL)
]

DEFAULT_PRESET = 1

def game_fetch_preset(i: int) -> Tuple[bool, str, GameParams]:
    if i < 0 or i >= len(undead_presets):
        return False, "", None
    params = GameParams()
    params.w = undead_presets[i].w
    params.h = undead_presets[i].h
    params.diff = undead_presets[i].diff
    name = f"{params.w}x{params.h} {undead_diffnames[params.diff]}"
    return True, name, params

def free_params(params: GameParams):
    pass  # Python GC

def dup_params(params: GameParams) -> GameParams:
    return GameParams(params.w, params.h, params.diff)

def decode_params(params: GameParams, string: str):
    m = re.match(r'(\d+)(?:x(\d+))?(d[ent])?', string)
    if m:
        params.w = int(m.group(1))
        params.h = int(m.group(2)) if m.group(2) else params.w
        diff_char = m.group(3)[1] if m.group(3) else 'n'
        diff_map = {'e': DIFF_EASY, 'n': DIFF_NORMAL, 't': DIFF_TRICKY}
        params.diff = diff_map.get(diff_char, DIFF_NORMAL)

def encode_params(params: GameParams, full: bool = False) -> str:
    s = f"{params.w}x{params.h}"
    if full:
        s += f"d{undead_diffchars[params.diff]}"
    return s

def game_configure(params: GameParams) -> List[Dict[str, Any]]:
    cfg = [
        {"name": "Width", "type": "string", "sval": str(params.w)},
        {"name": "Height", "type": "string", "sval": str(params.h)},
        {"name": "Difficulty", "type": "choices", "sval": ":Easy:Normal:Tricky", "ival": params.diff}
    ]
    return cfg

def custom_params(cfg: List[Dict[str, Any]]) -> GameParams:
    return GameParams(int(cfg[0]["sval"]), int(cfg[1]["sval"]), cfg[2]["ival"])

def validate_params(params: GameParams, full: bool = False) -> Optional[str]:
    if params.w * params.h > 54:
        return "Grid is too big"
    if params.w < 3:
        return "Width must be at least 3"
    if params.h < 3:
        return "Height must be at least 3"
    if params.diff >= DIFFCOUNT:
        return "Unknown difficulty rating"
    return None

class Path:
    # Constructor name fixed: __init__
    def __init__(self):
        self.length = 0
        self.p = []  # list of int
        self.grid_start = -1
        self.grid_end = -1
        self.num_monsters = 0
        self.mapping = []  # list of int
        self.sightings_start = 0
        self.sightings_end = 0
        self.xy = []  # list of int

class GameCommon:
    # Constructor name fixed: __init__
    def __init__(self, params: GameParams):
        self.refcount = 1
        self.params = params
        self.wh = (params.w + 2) * (params.h + 2)
        self.num_ghosts = 0
        self.num_vampires = 0
        self.num_zombies = 0
        self.num_total = 0
        self.num_paths = params.w + params.h
        self.paths = [Path() for _ in range(self.num_paths)]
        self.grid = [0] * self.wh
        self.xinfo = [0] * self.wh
        self.fixed = None
        self.solved = False

class GameState:
    # Constructor name fixed: __init__
    def __init__(self, common: GameCommon):
        self.common = common
        self.guess = None # Set to None, size determined later in new_game/new_game_desc
        self.pencils = None # Set to None, size determined later
        self.cell_errors = [False] * common.wh
        self.hint_errors = [False] * (2 * common.num_paths)
        self.hints_done = [False] * (2 * common.num_paths)
        self.count_errors = [False, False, False]
        self.solved = False
        self.cheated = False

def new_state(params: GameParams) -> GameState:
    common = GameCommon(params)
    state = GameState(common)
    state.common.num_total = 0 # Initialized to 0, correctly sized in new_game
    
    # Path lists are sized based on max grid dimensions, which is safe
    for i in range(common.num_paths):
        path = state.common.paths[i]
        path.length = 0
        path.grid_start = -1
        path.grid_end = -1
        path.num_monsters = 0
        path.sightings_start = 0
        path.sightings_end = 0
        path.p = [0] * common.wh
        path.xy = [0] * common.wh
        path.mapping = [0] * common.wh
        
    return state

def dup_game(state: GameState) -> GameState:
    ret = GameState(state.common)
    ret.common.refcount += 1
    ret.guess = list(state.guess) if state.guess is not None else None
    ret.pencils = list(state.pencils) if state.pencils is not None else None
    ret.cell_errors = list(state.cell_errors)
    ret.hint_errors = list(state.hint_errors)
    ret.hints_done = list(state.hints_done)
    ret.count_errors = list(state.count_errors)
    ret.solved = state.solved
    ret.cheated = state.cheated
    return ret

def free_game(state: GameState):
    state.common.refcount -= 1
    if state.common.refcount == 0:
        for path in state.common.paths:
            del path.mapping[:]
            del path.xy[:]
            del path.p[:]
        del state.common.paths[:]
        del state.common.xinfo[:]
        del state.common.grid[:]
        if state.common.fixed is not None:
            del state.common.fixed[:]
        # common freed by GC

def range2grid(rangeno: int, width: int, height: int) -> Tuple[int, int, int]:
    if rangeno < 0:
        return 0, 0, DIRECTION_NONE
    if rangeno < width:
        return rangeno + 1, 0, DIRECTION_DOWN
    rangeno -= width
    if rangeno < height:
        return width + 1, rangeno + 1, DIRECTION_LEFT
    rangeno -= height
    if rangeno < width:
        return width - rangeno, height + 1, DIRECTION_UP
    rangeno -= width
    if rangeno < height:
        return 0, height - rangeno, DIRECTION_RIGHT
    return 0, 0, DIRECTION_NONE

def grid2range(x: int, y: int, w: int, h: int) -> int:
    if 0 < x < w + 1 and 0 < y < h + 1:
        return -1
    if x < 0 or x > w + 1 or y < 0 or y > h + 1:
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

def make_paths(state: GameState):
    count = 0
    for i in range(2 * (state.common.params.w + state.common.params.h)):
        found = False
        for j in range(count):
            if i == state.common.paths[j].grid_end:
                found = True
                break
        if found:
            continue
        path = state.common.paths[count]
        path.grid_start = i
        x, y, dir = range2grid(i, state.common.params.w, state.common.params.h)
        # Use -2 marker as grid is not yet filled with sights here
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
            path.xy[path.length] = x + y * (state.common.params.w + 2)
            if c == CELL_MIRROR_L:
                path.p[path.length] = -1
                if dir == DIRECTION_DOWN:
                    dir = DIRECTION_RIGHT
                elif dir == DIRECTION_LEFT:
                    dir = DIRECTION_UP
                elif dir == DIRECTION_UP:
                    dir = DIRECTION_LEFT
                elif dir == DIRECTION_RIGHT:
                    dir = DIRECTION_DOWN
            elif c == CELL_MIRROR_R:
                path.p[path.length] = -1
                if dir == DIRECTION_DOWN:
                    dir = DIRECTION_LEFT
                elif dir == DIRECTION_LEFT:
                    dir = DIRECTION_DOWN
                elif dir == DIRECTION_UP:
                    dir = DIRECTION_RIGHT
                elif dir == DIRECTION_RIGHT:
                    dir = DIRECTION_UP
            else:
                path.p[path.length] = state.common.xinfo[x + y * (state.common.params.w + 2)]
            path.length += 1
            
        # Count unique monster entries & Generate mapping
        unique_monsters = set()
        for k in range(path.length):
             if path.p[k] != -1:
                unique_monsters.add(path.p[k])
        path.num_monsters = len(unique_monsters)
        path.mapping = sorted(list(unique_monsters)) # Use sorted for determinism
        count += 1

class Guess:
    # Constructor name fixed: __init__
    def __init__(self, length: int):
        self.length = length
        self.guess = [0] * length
        self.possible = [0] * length

def next_list(g: Guess, pos: int) -> bool:
    if pos < 0:
        return False
        
    current_guess = g.guess[pos]
    possible_mask = g.possible[pos]

    next_val = 0
    
    if current_guess == 1:
        if (possible_mask & 2):
            next_val = 2
        elif (possible_mask & 4):
            next_val = 4
    elif current_guess == 2:
        if (possible_mask & 4):
            next_val = 4
            
    if next_val > 0:
        g.guess[pos] = next_val
        return True
    else:
        # Reset current position to the lowest possible value
        if (possible_mask & 1):
            g.guess[pos] = 1
        elif (possible_mask & 2):
            g.guess[pos] = 2
        elif (possible_mask & 4):
            g.guess[pos] = 4
        else:
            return False 
            
        # Recurse to the previous position
        return next_list(g, pos - 1)

    return False

def get_unique(state: GameState, counter: int, rs: random.Random):
    """
    Minimal implementation for puzzle generation: forces one undefined cell 
    in the path to a random monster type (1, 2, or 4) to narrow down the solution space.
    """
    path = state.common.paths[counter]
    
    for i in range(path.num_monsters):
        map_index = path.mapping[i]
        
        # Safety check for index:
        if map_index >= state.common.num_total:
             continue
             
        if state.guess[map_index] == 7: # If still completely undefined
            r = rs.randint(0, 2)
            monster_type = 1 if r == 0 else 2 if r == 1 else 4
            state.guess[map_index] = monster_type
            break 

def count_monsters(state: GameState, cGhost: List[int], cVampire: List[int], cZombie: List[int]):
    cNone = 0
    cGhost[0] = cVampire[0] = cZombie[0] = 0
    # Must check if state.guess is initialized before iterating
    if state.guess is not None:
        for i in range(state.common.num_total):
            guess_val = state.guess[i]
            if guess_val == 1:
                cGhost[0] += 1
            elif guess_val == 2:
                cVampire[0] += 1
            elif guess_val == 4:
                cZombie[0] += 1
            elif guess_val == 7:
                cNone += 1
    return cNone

def check_numbers(state: GameState, guess: List[int]) -> bool:
    count_ghosts = sum(1 for g in guess if g == 1)
    count_vampires = sum(1 for g in guess if g == 2)
    count_zombies = sum(1 for g in guess if g == 4)
    valid = True
    if count_ghosts > state.common.num_ghosts:
        valid = False
    if count_vampires > state.common.num_vampires:
        valid = False
    if count_zombies > state.common.num_zombies:
        valid = False
    return valid

def check_solution(g: List[int], path: Path) -> bool:
    # Check start
    count = 0
    mirror = False
    for i in range(path.length):
        p_idx = path.p[i]
        if p_idx == -1:
            mirror = True
        else:
            monster = g[p_idx]
            if monster == 1 and mirror:
                count += 1
            elif monster == 2 and not mirror:
                count += 1
            elif monster == 4:
                count += 1
    if count != path.sightings_start:
        return False
        
    # Check end
    count = 0
    mirror = False
    for i in range(path.length - 1, -1, -1):
        p_idx = path.p[i]
        if p_idx == -1:
            mirror = True
        else:
            monster = g[p_idx]
            if monster == 1 and mirror:
                count += 1
            elif monster == 2 and not mirror:
                count += 1
            elif monster == 4:
                count += 1
    if count != path.sightings_end:
        return False
        
    return True

def solve_iterative(state: GameState, paths: List[Path]) -> bool:
    solved = True
    # Initialize new_possible array based on state.guess size
    new_possible = list(state.guess)
    
    for p in range(state.common.num_paths):
        path = paths[p]
        if path.num_monsters == 0:
            continue
            
        path_guess = Guess(path.num_monsters)
        path_possible_mask = [state.guess[path.mapping[i]] for i in range(path.num_monsters)]
        
        for i in range(path.num_monsters):
            mask = path_possible_mask[i]
            path_guess.possible[i] = mask
            
            # Initialize guess to the lowest possible monster type
            if mask & 1:
                path_guess.guess[i] = 1
            elif mask & 2:
                path_guess.guess[i] = 2
            elif mask & 4:
                path_guess.guess[i] = 4
            else:
                return False # Inconsistency check

        path_monster_possible = [0] * path.num_monsters
        
        while True:
            # Construct the full temporary solution 
            temp_solution = list(state.guess)
            for i in range(path.num_monsters):
                temp_solution[path.mapping[i]] = path_guess.guess[i]
                
            # Check global constraints (monster counts) and path constraints
            if check_numbers(state, temp_solution) and check_solution(temp_solution, path):
                # Update possibilities for path monsters
                for j in range(path.num_monsters):
                    path_monster_possible[j] |= path_guess.guess[j]

            # Move to the next combination for the path
            if not next_list(path_guess, path_guess.length - 1):
                break
                
        # Intersect the new possibilities with existing guesses for this path's monsters
        for i in range(path.num_monsters):
            monster_index = path.mapping[i]
            # Use new_possible to collect all constraints 
            new_possible[monster_index] &= path_monster_possible[i]

    # Apply all gathered constraints back to state.guess
    for i in range(state.common.num_total):
        if state.guess[i] != new_possible[i]:
            state.guess[i] = new_possible[i]
            solved = False
            
        if state.guess[i] == 0:
            return False # Found an inconsistency
            
        if state.guess[i] in [3, 5, 6, 7]:
            solved = False
            
    return solved

def solve_bruteforce(state: GameState, paths: List[Path]) -> bool:
    loop = Guess(state.common.num_total)
    for i in range(state.common.num_total):
        loop.possible[i] = state.guess[i]
        val = state.guess[i]
        
        # Initialize guess to the lowest possible monster type
        if val & 1:
            loop.guess[i] = 1
        elif val & 2:
            loop.guess[i] = 2
        elif val & 4:
            loop.guess[i] = 4
        else:
            return False # State is already inconsistent (val=0)

    number_solutions = 0
    unique_solution_guess = None

    while True:
        current_guess = list(loop.guess)
        
        # 1. Check global monster counts
        correct = check_numbers(state, current_guess)
        
        # 2. Check path solutions
        if correct:
            for p in range(state.common.num_paths):
                if not check_solution(current_guess, paths[p]):
                    correct = False
                    break
        
        # 3. Process solution
        if correct:
            number_solutions += 1
            if number_solutions == 1:
                unique_solution_guess = current_guess
            elif number_solutions > 1:
                # Found a second solution, puzzle is ambiguous
                return False
        
        # 4. Iterate to the next guess
        if not next_list(loop, state.common.num_total - 1):
            break

    if number_solutions == 1:
        state.guess = unique_solution_guess
        return True
        
    return False

def path_cmp(a: Path, b: Path) -> int:
    return a.num_monsters - b.num_monsters

def new_game_desc(params: GameParams, rs: random.Random, interactive: bool = False) -> str:
    i = 0
    while True:
        state = new_state(params)
        abort = False
        
        # --- Grid Layout Generation ---
        count = 0
        for h in range(1, params.h + 1):
            for w in range(1, params.w + 1):
                c = rs.randint(0, 4)
                xy = w + h * (params.w + 2)
                if c >= 2:
                    state.common.grid[xy] = CELL_EMPTY
                    state.common.xinfo[xy] = count
                    count += 1
                elif c == 0:
                    state.common.grid[xy] = CELL_MIRROR_L
                    state.common.xinfo[xy] = -1
                else:
                    state.common.grid[xy] = CELL_MIRROR_R
                    state.common.xinfo[xy] = -1
        state.common.num_total = count
        
        if state.common.num_total <= 4:
            free_game(state)
            continue
        ratio = state.common.num_total / (params.w * params.h)
        if ratio < 0.48 or ratio > 0.78:
            free_game(state)
            continue
            
        # Initialize fixed/guess arrays to the correct size now that num_total is known
        state.guess = [7] * state.common.num_total
        state.common.fixed = [False] * state.common.num_total
        
        # Assign clue identifiers on border
        for r in range(2 * (params.w + params.h)):
            x, y, _ = range2grid(r, params.w, params.h)
            xy = x + y * (params.w + 2)
            state.common.grid[xy] = -2 
            state.common.xinfo[xy] = -2
            
        # Corners to 0 (ignored cells)
        state.common.grid[0] = 0
        state.common.xinfo[0] = -2
        state.common.grid[params.w + 1] = 0
        state.common.xinfo[params.w + 1] = -2
        state.common.grid[params.w + 1 + (params.h + 1) * (params.w + 2)] = 0
        state.common.xinfo[params.w + 1 + (params.h + 1) * (params.w + 2)] = -2
        state.common.grid[(params.h + 1) * (params.w + 2)] = 0
        state.common.xinfo[(params.h + 1) * (params.w + 2)] = -2
        
        make_paths(state)
        
        max_length = min(params.w, params.h) + 1 if params.diff == DIFF_EASY else \
                     (max(params.w, params.h) * 3) // 2 if params.diff == DIFF_NORMAL else 9
        for p in state.common.paths:
            if p.num_monsters > max_length:
                abort = True
        if abort:
            free_game(state)
            continue
            
        state.common.paths.sort(key=lambda p: p.num_monsters)
        
        # --- Puzzle Solution Generation (Sets initial state.guess) ---
        filling = 2 if params.diff == DIFF_EASY else min((params.w + params.h), state.common.num_total // 2) if params.diff == DIFF_NORMAL else max((params.w + params.h), state.common.num_total // 2)
        count_ghosts, count_vampires, count_zombies = [0], [0], [0]
        count = 0
        while count_monsters(state, count_ghosts, count_vampires, count_zombies) > filling and count < len(state.common.paths):
            if state.common.paths[count].num_monsters > 0:
                get_unique(state, count, rs)
            count += 1
            
        # Fill remaining undefined cells
        for g in range(state.common.num_total):
            if state.guess[g] == 7:
                r = rs.randint(0, 2)
                state.guess[g] = 1 if r == 0 else 2 if r == 1 else 4
                
        count_monsters(state, count_ghosts, count_vampires, count_zombies)
        state.common.num_ghosts = count_ghosts[0]
        state.common.num_vampires = count_vampires[0]
        state.common.num_zombies = count_zombies[0]
        
        # Check for minimum diversity
        if (state.common.num_ghosts == 0 and state.common.num_vampires == 0) or \
           (state.common.num_ghosts == 0 and state.common.num_zombies == 0) or \
           (state.common.num_vampires == 0 and state.common.num_zombies == 0):
            free_game(state)
            continue
        if params.diff == DIFF_TRICKY and (state.common.num_ghosts <= 1 or state.common.num_vampires <= 1 or state.common.num_zombies <= 1):
            free_game(state)
            continue
            
        # Set monster types on the grid based on the solution in state.guess
        solution_guess = list(state.guess) # Save the solution
        for w in range(1, params.w + 1):
            for h in range(1, params.h + 1):
                xy = w + h * (params.w + 2)
                c = state.common.xinfo[xy]
                if c >= 0:
                    monster_type = state.guess[c]
                    if monster_type == 1:
                        state.common.grid[xy] = CELL_GHOST
                    elif monster_type == 2:
                        state.common.grid[xy] = CELL_VAMPIRE
                    elif monster_type == 4:
                        state.common.grid[xy] = CELL_ZOMBIE
                        
        # --- Calculate and Set Sightings/Clues ---
        for p_idx in range(len(state.common.paths)):
            path = state.common.paths[p_idx]
            
            # Start sight
            mirror = False
            path.sightings_start = 0
            for g in range(path.length):
                p_idx_monster = path.p[g]
                if p_idx_monster == -1:
                    mirror = True
                else:
                    monster = state.guess[p_idx_monster]
                    if monster == 1 and mirror: path.sightings_start += 1
                    elif monster == 2 and not mirror: path.sightings_start += 1
                    elif monster == 4: path.sightings_start += 1
                        
            # End sight
            mirror = False
            path.sightings_end = 0
            for g in range(path.length - 1, -1, -1):
                p_idx_monster = path.p[g]
                if p_idx_monster == -1:
                    mirror = True
                else:
                    monster = state.guess[p_idx_monster]
                    if monster == 1 and mirror: path.sightings_end += 1
                    elif monster == 2 and not mirror: path.sightings_end += 1
                    elif monster == 4: path.sightings_end += 1
                        
            x_start, y_start, _ = range2grid(path.grid_start, params.w, params.h)
            state.common.grid[x_start + y_start * (params.w + 2)] = path.sightings_start
            x_end, y_end, _ = range2grid(path.grid_end, params.w, params.h)
            state.common.grid[x_end + y_end * (params.w + 2)] = path.sightings_end
            
        # Reset state.guess to all 7s (undefined) for the actual puzzle
        state.guess = [7] * state.common.num_total
        
        # --- Solvability Check (using the saved solution) ---
        temp_solve_state = new_state(params) # Use a clean state for solving
        temp_solve_state.common.num_total = state.common.num_total
        temp_solve_state.common.num_ghosts = state.common.num_ghosts
        temp_solve_state.common.num_vampires = state.common.num_vampires
        temp_solve_state.common.num_zombies = state.common.num_zombies
        temp_solve_state.common.grid = list(state.common.grid)
        temp_solve_state.common.xinfo = list(state.common.xinfo)
        temp_solve_state.guess = [7] * temp_solve_state.common.num_total
        temp_solve_state.common.fixed = [False] * temp_solve_state.common.num_total
        make_paths(temp_solve_state)
        
        old_guess = list(temp_solve_state.guess)
        iterative_depth = 0
        solved_iterative = False
        contains_inconsistency = False
        
        while True:
            no_change = True
            try:
                solved_iterative = solve_iterative(temp_solve_state, temp_solve_state.common.paths)
            except Exception:
                contains_inconsistency = True
            
            iterative_depth += 1
            
            for p in range(temp_solve_state.common.num_total):
                if temp_solve_state.guess[p] != old_guess[p]:
                    no_change = False
                old_guess[p] = temp_solve_state.guess[p]
                if temp_solve_state.guess[p] == 0:
                    contains_inconsistency = True
                    break
            
            if contains_inconsistency or solved_iterative or no_change:
                break
        
        solved_bruteforce = False
        count_ambiguous = 0
        if not solved_iterative and not contains_inconsistency:
            count_ambiguous = sum(1 for g in temp_solve_state.guess if g not in [1, 2, 4])
            temp_solve_state_bf = dup_game(temp_solve_state)
            solved_bruteforce = solve_bruteforce(temp_solve_state_bf, temp_solve_state_bf.common.paths)
            free_game(temp_solve_state_bf)
            
        free_game(temp_solve_state)
        
        # Difficulty Check
        if params.diff == DIFF_EASY and solved_iterative and iterative_depth <= 3 and not contains_inconsistency:
            state.guess = solution_guess # Restore solution for encoding
            break
        if params.diff == DIFF_NORMAL and ((solved_iterative and iterative_depth > 3) or (solved_bruteforce and count_ambiguous < 4)) and not contains_inconsistency:
            state.guess = solution_guess # Restore solution for encoding
            break
        if params.diff == DIFF_TRICKY and solved_bruteforce and iterative_depth > 0 and count_ambiguous >= 4 and not contains_inconsistency:
            state.guess = solution_guess # Restore solution for encoding
            break
            
        free_game(state)
        i += 1

    # --- Encode Description ---
    desc = f"{state.common.num_ghosts},{state.common.num_vampires},{state.common.num_zombies},"
    
    # Grid Encoding
    count = 0
    grid_encoding = ""
    for y in range(1, params.h + 1):
        for x in range(1, params.w + 1):
            xy = x + y * (params.w + 2)
            c = state.common.grid[xy]
            
            # The encoding logic here ensures that the monster/empty counts are correct
            if c == CELL_MIRROR_L:
                if count > 0:
                    grid_encoding += chr(count - 1 + ord('a'))
                grid_encoding += 'L'
                count = 0
            elif c == CELL_MIRROR_R:
                if count > 0:
                    grid_encoding += chr(count - 1 + ord('a'))
                grid_encoding += 'R'
                count = 0
            elif c in [CELL_GHOST, CELL_VAMPIRE, CELL_ZOMBIE]:
                monster_idx = state.common.xinfo[xy]
                
                # If this monster cell was forced (fixed) in the final puzzle
                if state.common.fixed[monster_idx]: 
                    if count > 0:
                        grid_encoding += chr(count - 1 + ord('a'))
                    
                    if c == CELL_GHOST: grid_encoding += 'G'
                    elif c == CELL_VAMPIRE: grid_encoding += 'V'
                    elif c == CELL_ZOMBIE: grid_encoding += 'Z'
                    count = 0
                else:
                    # Non-fixed monster cell (encoded as part of the 'a'-'z' run, representing an empty cell for the player)
                    count += 1
                
    if count > 0:
        grid_encoding += chr(count - 1 + ord('a'))
    
    desc += grid_encoding
    
    # Hint Encoding
    for p in range(2 * (params.w + params.h)):
        x, y, _ = range2grid(p, params.w, params.h)
        desc += f",{state.common.grid[x + y * (params.w + 2)]}"
        
    free_game(state)
    return desc

def num2grid(num: int, width: int, height: int) -> Tuple[int, int]:
    x = 1 + (num % width)
    y = 1 + (num // width)
    return x, y

def new_game(params: GameParams, desc: str) -> GameState:
    # 1. Initialize State (num_total=0)
    state = new_state(params)
    
    # 2. Parse Monster Counts (sets correct num_total)
    parts = desc.split(',')
    
    try:
        state.common.num_ghosts = int(parts[0])
        state.common.num_vampires = int(parts[1])
        state.common.num_zombies = int(parts[2])
    except (ValueError, IndexError):
        raise ValueError("Invalid monster count header in description.")
        
    state.common.num_total = state.common.num_ghosts + state.common.num_vampires + state.common.num_zombies
    
    # 3. Resize Guess/Pencils/Fixed arrays 
    # This must happen immediately after parsing num_total!
    state.guess = [7] * state.common.num_total
    state.pencils = [0] * state.common.num_total
    state.common.fixed = [False] * state.common.num_total
    
    # 4. Parse Grid (layout and fixed monsters)
    grid_str = parts[3]
    n = 0 # Grid cell index (0 to W*H - 1)
    i = 0 # Monster index (0 to num_total - 1)
    
    for ch in grid_str:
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
        elif ch == 'G':
            x, y = num2grid(n, params.w, params.h)
            xy = x + y * (params.w + 2)
            
            # CRITICAL INDEX CHECK (Prevents your IndexError)
            if i >= state.common.num_total:
                raise IndexError(f"Grid string is inconsistent: found too many monster cell definitions (G/V/Z/a-z) for declared total {state.common.num_total}.")
                
            state.common.grid[xy] = CELL_GHOST
            state.common.xinfo[xy] = i
            state.guess[i] = 1
            state.common.fixed[i] = True
            i += 1
            n += 1
        elif ch == 'V':
            x, y = num2grid(n, params.w, params.h)
            xy = x + y * (params.w + 2)
            if i >= state.common.num_total:
                raise IndexError(f"Grid string is inconsistent: found too many monster cell definitions (G/V/Z/a-z) for declared total {state.common.num_total}.")

            state.common.grid[xy] = CELL_VAMPIRE
            state.common.xinfo[xy] = i
            state.guess[i] = 2
            state.common.fixed[i] = True
            i += 1
            n += 1
        elif ch == 'Z':
            x, y = num2grid(n, params.w, params.h)
            xy = x + y * (params.w + 2)
            if i >= state.common.num_total:
                raise IndexError(f"Grid string is inconsistent: found too many monster cell definitions (G/V/Z/a-z) for declared total {state.common.num_total}.")
                
            state.common.grid[xy] = CELL_ZOMBIE
            state.common.xinfo[xy] = i
            state.guess[i] = 4
            state.common.fixed[i] = True
            i += 1
            n += 1
        else: # 'a' through 'z' (empty non-fixed cells)
            count_empty = ord(ch) - ord('a') + 1
            for _ in range(count_empty):
                x, y = num2grid(n, params.w, params.h)
                xy = x + y * (params.w + 2)
                
                # CRITICAL INDEX CHECK (Your original error location)
                if i >= state.common.num_total:
                    # The loop must break if it tries to define more monster cells than allocated
                    raise IndexError(f"Grid string is inconsistent: found too many monster cell definitions (G/V/Z/a-z) for declared total {state.common.num_total}.")

                state.common.grid[xy] = CELL_EMPTY
                state.common.xinfo[xy] = i
                state.guess[i] = 7 # Undefined
                state.common.fixed[i] = False
                i += 1
                n += 1

    # 5. Parse Hints (Clues)
    for h_idx in range(2 * (params.w + params.h)):
        try:
            sights = int(parts[4 + h_idx])
        except (ValueError, IndexError):
             raise ValueError("Invalid hint count in description.")
             
        x, y, _ = range2grid(h_idx, params.w, params.h)
        xy = x + y * (params.w + 2)
        state.common.grid[xy] = sights
        state.common.xinfo[xy] = -2 # Clue marker
        
    # Corner markers
    state.common.grid[0] = 0
    state.common.xinfo[0] = -2
    state.common.grid[params.w + 1] = 0
    state.common.xinfo[params.w + 1] = -2
    state.common.grid[params.w + 1 + (params.h + 1) * (params.w + 2)] = 0
    state.common.xinfo[params.w + 1 + (params.h + 1) * (params.w + 2)] = -2
    state.common.grid[(params.h + 1) * (params.w + 2)] = 0
    state.common.xinfo[(params.h + 1) * (params.w + 2)] = -2
    
    make_paths(state)
    state.common.paths.sort(key=lambda p: p.num_monsters)
    return state
    
def validate_desc(params: GameParams, desc: str) -> Optional[str]:
    parts = desc.split(',')
    if len(parts) < 4:
        return "Faulty game description"
        
    try:
        monster_count = sum(int(p) for p in parts[:3])
    except ValueError:
        return "Monster counts must be integers"
        
    # Parse grid
    grid_str = parts[3]
    area = 0
    monsters_in_grid = 0
    
    for ch in grid_str:
        if 'a' <= ch <= 'z':
            count = ord(ch) - ord('a') + 1
            area += count
            monsters_in_grid += count
        elif ch in 'LR':
            area += 1
        elif ch in 'GVZ':
            area += 1
            monsters_in_grid += 1
        else:
            return "Invalid character in grid specification"
            
    if area != params.w * params.h:
        return "Grid size mismatch"
    if monsters_in_grid != monster_count:
        return "Monster numbers do not match grid spaces"
    
    if len(parts) != 4 + 2 * (params.w + params.h):
        return "Incorrect number of hints"
            
    return None

def solve_game(state_start: GameState, currstate: GameState, aux: str) -> Tuple[Optional[str], Optional[str]]:
    error = None
    solve_state = dup_game(currstate)
    
    for p in range(solve_state.common.num_total):
        if solve_state.common.fixed[p]:
            solve_state.guess[p] = state_start.guess[p]
        else:
            solve_state.guess[p] = 7

    old_guess = list(solve_state.guess)
    iterative_depth = 0
    solved_iterative = False
    contains_inconsistency = False
    
    while True:
        no_change = True
        
        try:
            solved_iterative = solve_iterative(solve_state, solve_state.common.paths)
        except Exception:
             contains_inconsistency = True
             
        iterative_depth += 1
        
        for p in range(solve_state.common.num_total):
            if solve_state.guess[p] != old_guess[p]:
                no_change = False
            old_guess[p] = solve_state.guess[p]
            if solve_state.guess[p] == 0:
                contains_inconsistency = True
                break
        
        if solved_iterative or no_change or contains_inconsistency:
            break
            
    if contains_inconsistency:
        error = "Puzzle is inconsistent"
        free_game(solve_state)
        return None, error
        
    solved_bruteforce = False
    if not solved_iterative:
        count_ambiguous = sum(1 for g in solve_state.guess if g not in [1, 2, 4])
        bf_state = dup_game(solve_state)
        solved_bruteforce = solve_bruteforce(bf_state, bf_state.common.paths)
        
        if solved_bruteforce:
            solve_state.guess = list(bf_state.guess)
        
        free_game(bf_state)
        
    if not solved_iterative and not solved_bruteforce:
        error = "Puzzle is unsolvable"
        free_game(solve_state)
        return None, error
        
    move = "S"
    for i in range(solve_state.common.num_total):
        if solve_state.guess[i] == 1:
            move += f";G{i}"
        elif solve_state.guess[i] == 2:
            move += f";V{i}"
        elif solve_state.guess[i] == 4:
            move += f";Z{i}"
            
    free_game(solve_state)
    return move, None

def game_text_format(state: GameState) -> str:
    ret = f"G: {state.common.num_ghosts} V: {state.common.num_vampires} Z: {state.common.num_zombies}\n\n"
    
    def get_cell_char(x, y, w, h, grid, xinfo, guess):
        xy = x + y * (w + 2)
        c = grid[xy]
        xi = xinfo[xy]
        
        r = grid2range(x, y, w, h)
        if r != -1:
            return f"{c:2d}" 
        elif c == CELL_MIRROR_L:
            return " \\"
        elif c == CELL_MIRROR_R:
            return " /"
        elif xi >= 0 and guess is not None and xi < len(guess):
            g = guess[xi]
            if g == 1: return " G"
            elif g == 2: return " V"
            elif g == 4: return " Z"
            elif g == 7: return " ."
            else: return " ?"
        else:
            return "  "
            
    w, h = state.common.params.w, state.common.params.h
    grid, xinfo, guess = state.common.grid, state.common.xinfo, state.guess
    
    for row in range(h + 2):
        line = ""
        for col in range(w + 2):
            line += get_cell_char(col, row, w, h, grid, xinfo, guess)
        ret += line + "\n"
        
    return ret

class GameUI:
    def __init__(self):
        self.hx = 0
        self.hy = 0
        self.hshow = 0
        self.hpencil = 0
        self.hcursor = 0
        self.ascii = False

def new_ui(state: GameState) -> GameUI:
    return GameUI()

def free_ui(ui: GameUI):
    pass

def game_changed_state(ui: GameUI, oldstate: GameState, newstate: GameState):
    if ui.hshow and ui.hpencil and not ui.hcursor:
        xi = newstate.common.xinfo[ui.hx + ui.hy * (newstate.common.params.w + 2)]
        if xi >= 0 and newstate.guess is not None and xi < len(newstate.guess):
            g = newstate.guess[xi]
            if g in [1, 2, 4]:
                ui.hshow = 0

def interpret_move(state: GameState, ui: GameUI, ds, x: int, y: int, button: int) -> Optional[str]:
    return None

def check_numbers_draw(state: GameState, guess: List[int]) -> bool:
    count_ghosts = sum(1 for g in guess if g == 1)
    count_vampires = sum(1 for g in guess if g == 2)
    count_zombies = sum(1 for g in guess if g == 4)
    
    state.count_errors = [False] * 3
    
    valid = True
    filled = (len(guess) == state.common.num_total) and all(g in [1, 2, 4] for g in guess)
    
    if count_ghosts > state.common.num_ghosts or (filled and count_ghosts != state.common.num_ghosts):
        valid = False
        state.count_errors[0] = True
    
    if count_vampires > state.common.num_vampires or (filled and count_vampires != state.common.num_vampires):
        valid = False
        state.count_errors[1] = True
    
    if count_zombies > state.common.num_zombies or (filled and count_zombies != state.common.num_zombies):
        valid = False
        state.count_errors[2] = True
        
    return valid

def check_path_solution(state: GameState, p: int) -> bool:
    path = state.common.paths[p]
    
    state.hint_errors[path.grid_start] = False
    state.hint_errors[path.grid_end] = False
    
    # Check start
    count = 0
    mirror = False
    unfilled = 0
    correct = True
    for i in range(path.length):
        p_idx = path.p[i]
        if p_idx == -1:
            mirror = True
        else:
            g = state.guess[p_idx]
            if g == 1 and mirror: count += 1
            elif g == 2 and not mirror: count += 1
            elif g == 4: count += 1
            elif g not in [1, 2, 4]: unfilled += 1
                
    if count > path.sightings_start or count + unfilled < path.sightings_start:
        correct = False
        state.hint_errors[path.grid_start] = True
        
    # Check end
    count = 0
    mirror = False
    unfilled = 0
    for i in range(path.length - 1, -1, -1):
        p_idx = path.p[i]
        if p_idx == -1:
            mirror = True
        else:
            g = state.guess[p_idx]
            if g == 1 and mirror: count += 1
            elif g == 2 and not mirror: count += 1
            elif g == 4: count += 1
            elif g not in [1, 2, 4]: unfilled += 1
                
    if count > path.sightings_end or count + unfilled < path.sightings_end:
        correct = False
        state.hint_errors[path.grid_end] = True
        
    if not correct:
        for i in range(path.length):
            if path.xy[i] < len(state.cell_errors):
                 state.cell_errors[path.xy[i]] = True
                 
    return correct

def execute_move(state: GameState, move: str) -> GameState:
    ret = dup_game(state)
    solver = False
    
    if move.startswith(';'): move = move[1:]
        
    for chunk in move.split(';'):
        if not chunk: continue
        
        c = chunk[0]
        if c == 'S':
            solver = True
            continue
            
        try: val = int(chunk[1:])
        except ValueError: continue
            
        if c in 'GVZEgvz':
            if 0 <= val < ret.common.num_total:
                if c == 'G': ret.guess[val] = 1; ret.pencils[val] = 0
                elif c == 'V': ret.guess[val] = 2; ret.pencils[val] = 0
                elif c == 'Z': ret.guess[val] = 4; ret.pencils[val] = 0
                elif c == 'E': ret.guess[val] = 7; ret.pencils[val] = 0
                elif c == 'g': ret.pencils[val] ^= 1
                elif c == 'v': ret.pencils[val] ^= 2
                elif c == 'z': ret.pencils[val] ^= 4
        elif c == 'M':
            for j in range(ret.common.num_total):
                if ret.guess[j] == 7: ret.pencils[j] = 7

    correct = True
    ret.cell_errors = [False] * ret.common.wh
    ret.hint_errors = [False] * (2 * ret.common.num_paths)
    
    if not check_numbers_draw(ret, ret.guess): correct = False
        
    for p in range(ret.common.num_paths):
        if not check_path_solution(ret, p): correct = False
            
    all_filled = all(g in [1, 2, 4] for g in ret.guess)
    if not all_filled: correct = False
        
    if correct and not solver: ret.solved = True
    if solver: ret.cheated = True
        
    return ret

def is_clue(state: GameState, x: int, y: int) -> bool:
    w, h = state.common.params.w, state.common.params.h
    if ((x == 0 or x == w + 1) and 0 < y <= h) or ((y == 0 or y == h + 1) and 0 < x <= w): return True
    return False

def clue_index(state: GameState, x: int, y: int) -> int:
    w, h = state.common.params.w, state.common.params.h
    if y == 0: return x - 1
    if x == w + 1: return w + y - 1
    if y == h + 1: return 2 * w + h - x
    if x == 0: return 2 * (w + h) - y
    return -1

# The game object (simplified)
thegame = {
    "name": "Undead",
    "id": "undead",
    "default_params": default_params,
    "new_game_desc": new_game_desc,
    "new_game": new_game,
    "validate_desc": validate_desc,
    "solve_game": solve_game,
    "game_text_format": game_text_format,
    "dup_params": dup_params,
    "free_params": free_params,
    "decode_params": decode_params,
    "encode_params": encode_params,
    "game_configure": game_configure,
    "custom_params": custom_params,
    "validate_params": validate_params,
    "new_ui": new_ui,
    "free_ui": free_ui,
    "interpret_move": interpret_move,
    "execute_move": execute_move
}

# To run a sample and demonstrate the fix
if __name__ == "__main__":
    print("--- Undead Puzzle Game Simulation ---")
    rs = random.Random(1234)
    params = default_params()
    
    try:
        desc = new_game_desc(params, rs)
        state = new_game(params, desc)
        
        print(f"Generated Description: {desc}")
        print("\n--- Initial Game State (Awaiting Player Input) ---")
        print(game_text_format(state))
        
        move, err = solve_game(state, state, "")
        if move:
            solved_state = execute_move(state, move)
            print("--- Solved Game State ---")
            print(game_text_format(solved_state))
        
    except IndexError as e:
        print(f"\nFATAL ERROR: {e}")
        print("This means the puzzle generation logic (new_game_desc) created an inconsistent description string that cannot be parsed by new_game.")
    except Exception as e:
        print(f"\nAn unexpected error occurred: {e}")
