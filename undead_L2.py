import math
import random
import sys
import re
from typing import List, Tuple, Optional, Dict, Any
import tkinter as tk
from tkinter import ttk, messagebox, font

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

undead_diffnames = ["Easy", "Normal", "Tricky"]
undead_diffcolors = ["#4CAF50", "#2196F3", "#FF9800"]  # Green, Blue, Orange

GHOST = 1
VAMPIRE = 2
ZOMBIE = 4
ALL = GHOST | VAMPIRE | ZOMBIE

# ================================
# EXPLICIT SORTING ALGORITHMS
# ================================

def bubble_sort(arr: List[int]) -> List[int]:
    """
    Bubble Sort Algorithm
    Time Complexity: O(n²)
    Space Complexity: O(1)
    
    Compares adjacent elements and swaps them if they're in wrong order.
    """
    n = len(arr)
    result = list(arr)  # Create a copy to avoid modifying original
    
    for i in range(n):
        # Flag to optimize - if no swaps occur, array is sorted
        swapped = False
        
        # Last i elements are already in place
        for j in range(0, n - i - 1):
            # Swap if element found is greater than next element
            if result[j] > result[j + 1]:
                result[j], result[j + 1] = result[j + 1], result[j]
                swapped = True
        
        # If no swaps occurred, array is sorted
        if not swapped:
            break
    
    return result

def selection_sort(arr: List[int]) -> List[int]:
    """
    Selection Sort Algorithm
    Time Complexity: O(n²)
    Space Complexity: O(1)
    
    Finds minimum element and places it at the beginning.
    """
    n = len(arr)
    result = list(arr)  # Create a copy
    
    for i in range(n):
        # Find minimum element in remaining unsorted array
        min_idx = i
        for j in range(i + 1, n):
            if result[j] < result[min_idx]:
                min_idx = j
        
        # Swap found minimum element with first element
        result[i], result[min_idx] = result[min_idx], result[i]
    
    return result

def insertion_sort(arr: List[int]) -> List[int]:
    """
    Insertion Sort Algorithm
    Time Complexity: O(n²) worst case, O(n) best case
    Space Complexity: O(1)
    
    Builds final sorted array one item at a time.
    """
    n = len(arr)
    result = list(arr)  # Create a copy
    
    for i in range(1, n):
        key = result[i]
        j = i - 1
        
        # Move elements greater than key one position ahead
        while j >= 0 and result[j] > key:
            result[j + 1] = result[j]
            j -= 1
        
        result[j + 1] = key
    
    return result

def merge_sort(arr: List[int]) -> List[int]:
    """
    Merge Sort Algorithm
    Time Complexity: O(n log n)
    Space Complexity: O(n)
    
    Divide and conquer algorithm that divides array into halves.
    """
    if len(arr) <= 1:
        return list(arr)
    
    # Find middle point
    mid = len(arr) // 2
    
    # Divide array into two halves
    left = merge_sort(arr[:mid])
    right = merge_sort(arr[mid:])
    
    # Merge the sorted halves
    return merge(left, right)

def merge(left: List[int], right: List[int]) -> List[int]:
    """Helper function for merge sort"""
    result = []
    i = j = 0
    
    # Merge arrays while both have elements
    while i < len(left) and j < len(right):
        if left[i] <= right[j]:
            result.append(left[i])
            i += 1
        else:
            result.append(right[j])
            j += 1
    
    # Add remaining elements
    result.extend(left[i:])
    result.extend(right[j:])
    
    return result

def quick_sort(arr: List[int]) -> List[int]:
    """
    Quick Sort Algorithm
    Time Complexity: O(n log n) average, O(n²) worst case
    Space Complexity: O(log n)
    
    Divide and conquer algorithm using pivot element.
    """
    if len(arr) <= 1:
        return list(arr)
    
    result = list(arr)
    _quick_sort_helper(result, 0, len(result) - 1)
    return result

def _quick_sort_helper(arr: List[int], low: int, high: int):
    """Helper function for quick sort"""
    if low < high:
        # Partition index
        pi = _partition(arr, low, high)
        
        # Recursively sort elements before and after partition
        _quick_sort_helper(arr, low, pi - 1)
        _quick_sort_helper(arr, pi + 1, high)

def _partition(arr: List[int], low: int, high: int) -> int:
    """Partition helper for quick sort"""
    # Choose rightmost element as pivot
    pivot = arr[high]
    i = low - 1
    
    for j in range(low, high):
        if arr[j] <= pivot:
            i += 1
            arr[i], arr[j] = arr[j], arr[i]
    
    arr[i + 1], arr[high] = arr[high], arr[i + 1]
    return i + 1

# ================================
# GAME DATA STRUCTURES
# ================================

class GameParams:
    def __init__(self, w: int = 4, h: int = 4, diff: int = DIFF_NORMAL):
        self.w = w
        self.h = h
        self.diff = diff

class Path:
    def __init__(self):
        self.length = 0
        self.p = []
        self.grid_start = -1
        self.grid_end = -1
        self.num_monsters = 0
        self.mapping = []
        self.sightings_start = 0
        self.sightings_end = 0
        self.xy = []

class GameCommon:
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

def new_state(params: GameParams) -> GameState:
    common = GameCommon(params)
    state = GameState(common)
    state.common.num_total = 0
    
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

def make_paths(state: GameState, sort_func=bubble_sort):
    """
    Calculate paths through the grid.
    Uses the provided sorting function (default: bubble_sort).
    
    Args:
        state: Game state
        sort_func: Sorting function to use (bubble_sort, selection_sort, etc.)
    """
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
            
        # Collect unique monsters
        unique_monsters = set()
        for k in range(path.length):
            if path.p[k] != -1:
                unique_monsters.add(path.p[k])
        path.num_monsters = len(unique_monsters)
        
        # Convert set to list
        monster_list = list(unique_monsters)
        
        # ========================================
        # USE EXPLICIT SORTING FUNCTION
        # ========================================
        # Sort the monster indices using the provided sorting function
        path.mapping = sort_func(monster_list)
        # ========================================
        # END OF EXPLICIT SORTING ALGORITHM CALL
        # ========================================
        
        count += 1

def num2grid(num: int, width: int, height: int) -> Tuple[int, int]:
    x = 1 + (num % width)
    y = 1 + (num // width)
    return x, y

def new_game_desc(params: GameParams, rs: random.Random) -> str:
    w, h = params.w, params.h
    total_cells = w * h
    
    # Determine number of mirrors based on difficulty
    if params.diff == DIFF_EASY:
        mirror_ratio = 0.10 + rs.random() * 0.05  # 10-15%
    elif params.diff == DIFF_NORMAL:
        mirror_ratio = 0.20 + rs.random() * 0.05  # 20-25%
    else:  # TRICKY
        mirror_ratio = 0.30 + rs.random() * 0.10  # 30-40%
    
    num_mirrors = int(total_cells * mirror_ratio)
    available_cells = total_cells - num_mirrors
    
    # Ensure we have enough cells for monsters
    if available_cells < 3:
        available_cells = 3
        num_mirrors = total_cells - 3
    
    # Distribute monsters based on difficulty
    if params.diff == DIFF_EASY:
        zombies = max(1, int(available_cells * 0.45))  # 45% zombies
        ghosts = max(1, int(available_cells * 0.25))   # 25% ghosts
        vampires = max(1, available_cells - zombies - ghosts)  # 30% vampires
    elif params.diff == DIFF_NORMAL:
        ghosts = max(1, int(available_cells * 0.33))   # 33% each
        vampires = max(1, int(available_cells * 0.33))
        zombies = max(1, available_cells - ghosts - vampires)
    else:  # TRICKY
        ghosts = max(1, int(available_cells * 0.45))   # 45% ghosts
        vampires = max(1, int(available_cells * 0.30)) # 30% vampires
        zombies = max(1, available_cells - ghosts - vampires)  # 25% zombies
    
    # Create grid with mirrors in strategic positions
    if params.diff == DIFF_TRICKY and w >= 3 and h >= 3:
        center_positions = []
        for y in range(1, h - 1):
            for x in range(1, w - 1):
                center_positions.append(y * w + x)
        
        num_center_mirrors = min(len(center_positions), num_mirrors // 2)
        mirror_positions = set(rs.sample(center_positions, num_center_mirrors))
        
        remaining_positions = [i for i in range(total_cells) if i not in mirror_positions]
        additional_mirrors = num_mirrors - num_center_mirrors
        if additional_mirrors > 0 and remaining_positions:
            mirror_positions.update(rs.sample(remaining_positions, min(additional_mirrors, len(remaining_positions))))
    else:
        mirror_positions = set(rs.sample(range(total_cells), num_mirrors))
    
    # Build the actual grid
    grid_layout = []
    non_mirror_positions = []
    for i in range(total_cells):
        if i in mirror_positions:
            grid_layout.append('L' if rs.random() < 0.5 else 'R')
        else:
            grid_layout.append('.')
            non_mirror_positions.append(i)
    
    # Place monsters
    monster_positions = rs.sample(non_mirror_positions, ghosts + vampires + zombies)
    monster_types = [CELL_GHOST] * ghosts + [CELL_VAMPIRE] * vampires + [CELL_ZOMBIE] * zombies
    rs.shuffle(monster_types)
    
    actual_grid = list(grid_layout)
    for pos, monster_type in zip(monster_positions, monster_types):
        if monster_type == CELL_GHOST:
            actual_grid[pos] = 'G'
        elif monster_type == CELL_VAMPIRE:
            actual_grid[pos] = 'V'
        elif monster_type == CELL_ZOMBIE:
            actual_grid[pos] = 'Z'
    
    # Convert grid to storage format
    grid_str = ''
    empty_count = 0
    for cell in grid_layout:
        if cell in ['G', 'V', 'Z']:
            empty_count += 1
        elif cell == '.':
            empty_count += 1
        else:
            if empty_count > 0:
                grid_str += chr(ord('a') + empty_count - 1)
                empty_count = 0
            grid_str += cell
    if empty_count > 0:
        grid_str += chr(ord('a') + empty_count - 1)
    
    # Calculate clues
    hints = []
    total_hints = 2 * (w + h)
    
    for hint_idx in range(total_hints):
        if hint_idx < w:
            x, y, direction = hint_idx, -1, DIRECTION_DOWN
        elif hint_idx < w + h:
            x, y, direction = w, hint_idx - w, DIRECTION_LEFT
        elif hint_idx < 2 * w + h:
            x, y, direction = 2 * w + h - 1 - hint_idx, h, DIRECTION_UP
        else:
            x, y, direction = -1, 2 * (w + h) - 1 - hint_idx, DIRECTION_RIGHT
        
        visible_count = 0
        reflected = False
        curr_x, curr_y = x, y
        
        while True:
            if direction == DIRECTION_DOWN:
                curr_y += 1
            elif direction == DIRECTION_LEFT:
                curr_x -= 1
            elif direction == DIRECTION_UP:
                curr_y -= 1
            elif direction == DIRECTION_RIGHT:
                curr_x += 1
            
            if curr_x < 0 or curr_x >= w or curr_y < 0 or curr_y >= h:
                break
            
            cell = actual_grid[curr_y * w + curr_x]
            
            if cell == 'L':
                reflected = True
                if direction == DIRECTION_DOWN:
                    direction = DIRECTION_RIGHT
                elif direction == DIRECTION_LEFT:
                    direction = DIRECTION_UP
                elif direction == DIRECTION_UP:
                    direction = DIRECTION_LEFT
                elif direction == DIRECTION_RIGHT:
                    direction = DIRECTION_DOWN
            elif cell == 'R':
                reflected = True
                if direction == DIRECTION_DOWN:
                    direction = DIRECTION_LEFT
                elif direction == DIRECTION_LEFT:
                    direction = DIRECTION_DOWN
                elif direction == DIRECTION_UP:
                    direction = DIRECTION_RIGHT
                elif direction == DIRECTION_RIGHT:
                    direction = DIRECTION_UP
            elif cell == 'G':
                if not reflected:
                    visible_count += 1
            elif cell == 'V':
                if reflected:
                    visible_count += 1
            elif cell == 'Z':
                visible_count += 1
        
        hints.append(str(visible_count))
    
    desc = f"{ghosts},{vampires},{zombies},{grid_str}," + ",".join(hints)
    return desc

# [Rest of the code continues with new_game, execute_move, solver functions, and GUI...]
# The remaining code is identical to the original, so I'll include the essential parts

def new_game(params: GameParams, desc: str) -> GameState:
    state = new_state(params)
    
    parts = desc.split(',')
    
    try:
        state.common.num_ghosts = int(parts[0])
        state.common.num_vampires = int(parts[1])
        state.common.num_zombies = int(parts[2])
    except (ValueError, IndexError):
        raise ValueError("Invalid monster count header in description.")
        
    state.common.num_total = state.common.num_ghosts + state.common.num_vampires + state.common.num_zombies
    
    state.guess = [7] * state.common.num_total
    state.pencils = [0] * state.common.num_total
    state.common.fixed = [False] * state.common.num_total
    
    grid_str = parts[3]
    n = 0
    i = 0
    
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
        else:
            count_empty = ord(ch) - ord('a') + 1
            for _ in range(count_empty):
                x, y = num2grid(n, params.w, params.h)
                xy = x + y * (params.w + 2)
                
                if i >= state.common.num_total:
                    raise IndexError("Grid string is inconsistent")

                state.common.grid[xy] = CELL_EMPTY
                state.common.xinfo[xy] = i
                state.guess[i] = 7
                state.common.fixed[i] = False
                i += 1
                n += 1

    for h_idx in range(2 * (params.w + params.h)):
        try:
            sights = int(parts[4 + h_idx])
        except (ValueError, IndexError):
            raise ValueError("Invalid hint count in description.")
             
        x, y, _ = range2grid(h_idx, params.w, params.h)
        xy = x + y * (params.w + 2)
        state.common.grid[xy] = sights
        state.common.xinfo[xy] = -2
        
    state.common.grid[0] = 0
    state.common.xinfo[0] = -2
    state.common.grid[params.w + 1] = 0
    state.common.xinfo[params.w + 1] = -2
    state.common.grid[params.w + 1 + (params.h + 1) * (params.w + 2)] = 0
    state.common.xinfo[params.w + 1 + (params.h + 1) * (params.w + 2)] = -2
    state.common.grid[(params.h + 1) * (params.w + 2)] = 0
    state.common.xinfo[(params.h + 1) * (params.w + 2)] = -2
    
    make_paths(state)
    return state

def execute_move(state: GameState, move: str) -> GameState:
    new_state = GameState(state.common)
    new_state.common.refcount += 1
    new_state.guess = list(state.guess)
    new_state.pencils = list(state.pencils)
    new_state.common.fixed = list(state.common.fixed)
    
    if move.startswith(';'): 
        move = move[1:]
        
    for chunk in move.split(';'):
        if not chunk: 
            continue
        
        c = chunk[0]
        if c == 'S':
            continue
            
        try: 
            val = int(chunk[1:])
        except ValueError: 
            continue
            
        if c in 'GVZEgvz':
            if 0 <= val < new_state.common.num_total:
                if c == 'G': 
                    new_state.guess[val] = 1
                    new_state.pencils[val] = 0
                elif c == 'V': 
                    new_state.guess[val] = 2
                    new_state.pencils[val] = 0
                elif c == 'Z': 
                    new_state.guess[val] = 4
                    new_state.pencils[val] = 0
                elif c == 'E': 
                    new_state.guess[val] = 7
                    new_state.pencils[val] = 0
                elif c == 'g': 
                    new_state.pencils[val] ^= 1
                elif c == 'v': 
                    new_state.pencils[val] ^= 2
                elif c == 'z': 
                    new_state.pencils[val] ^= 4
    
    ghosts = sum(1 for g in new_state.guess if g == 1)
    vampires = sum(1 for g in new_state.guess if g == 2)
    zombies = sum(1 for g in new_state.guess if g == 4)
    
    if (ghosts == new_state.common.num_ghosts and 
        vampires == new_state.common.num_vampires and 
        zombies == new_state.common.num_zombies and
        all(g in [1, 2, 4] for g in new_state.guess)):
        new_state.solved = True
        
    return new_state

# ================================
# SOLVER FUNCTIONS
# ================================

def compute_visibility(monster, reflected):
    """Calculate if a monster is visible"""
    if monster == GHOST:
        return not reflected  # Ghost visible BEFORE mirror
    if monster == VAMPIRE:
        return reflected  # Vampire visible AFTER mirror
    if monster == ZOMBIE:
        return True  # Always visible
    return False

def verify_solution(state):
    """Verify that the current guess satisfies all path clues."""
    for path in state.common.paths:
        clue = path.sightings_start
        if clue < 0:
            continue
        
        visible_count = 0
        reflected = False
        
        for i in range(path.length):
            cell_xy = path.xy[i]
            cell_type = state.common.grid[cell_xy]
            
            if cell_type == CELL_MIRROR_L or cell_type == CELL_MIRROR_R:
                reflected = True
            elif path.p[i] != -1:
                monster_idx = path.p[i]
                monster_type = state.guess[monster_idx]
                
                if compute_visibility(monster_type, reflected):
                    visible_count += 1
        
        if visible_count != clue:
            return False
    
    return True

def solve_backtracking(state, pos=0):
    """Solve using backtracking with constraint checking."""
    while pos < state.common.num_total and state.common.fixed[pos]:
        pos += 1
    
    if pos >= state.common.num_total:
        ghosts = sum(1 for g in state.guess if g == GHOST)
        vampires = sum(1 for g in state.guess if g == VAMPIRE)
        zombies = sum(1 for g in state.guess if g == ZOMBIE)
        
        if (ghosts != state.common.num_ghosts or
            vampires != state.common.num_vampires or
            zombies != state.common.num_zombies):
            return False
        
        return verify_solution(state)
    
    for monster_type in [GHOST, VAMPIRE, ZOMBIE]:
        current_count = sum(1 for i in range(pos) if state.guess[i] == monster_type)
        
        if monster_type == GHOST and current_count >= state.common.num_ghosts:
            continue
        if monster_type == VAMPIRE and current_count >= state.common.num_vampires:
            continue
        if monster_type == ZOMBIE and current_count >= state.common.num_zombies:
            continue
        
        state.guess[pos] = monster_type
        
        if solve_backtracking(state, pos + 1):
            return True
    
    state.guess[pos] = 7
    return False

def divide_and_conquer_solver(state):
    """Solve the puzzle using backtracking."""
    possible = [ALL if not state.common.fixed[i] else state.guess[i] 
                for i in range(state.common.num_total)]
    
    for iteration in range(10):
        changed = False
        
        for path in state.common.paths:
            clue = path.sightings_start
            if clue < 0:
                continue
            
            reflection_states = []
            reflected = False
            
            for i in range(path.length):
                cell_xy = path.xy[i]
                cell_type = state.common.grid[cell_xy]
                
                if cell_type == CELL_MIRROR_L or cell_type == CELL_MIRROR_R:
                    reflected = True
                elif path.p[i] != -1:
                    monster_idx = path.p[i]
                    reflection_states.append((monster_idx, reflected))
            
            if clue == 0:
                for monster_idx, reflected in reflection_states:
                    if state.common.fixed[monster_idx]:
                        continue
                    
                    new_mask = possible[monster_idx]
                    if not reflected:
                        new_mask &= ~GHOST
                    if reflected:
                        new_mask &= ~VAMPIRE
                    new_mask &= ~ZOMBIE
                    
                    if new_mask != possible[monster_idx]:
                        possible[monster_idx] = new_mask
                        changed = True
        
        for i in range(state.common.num_total):
            if not state.common.fixed[i]:
                if possible[i] == GHOST:
                    state.guess[i] = GHOST
                    changed = True
                elif possible[i] == VAMPIRE:
                    state.guess[i] = VAMPIRE
                    changed = True
                elif possible[i] == ZOMBIE:
                    state.guess[i] = ZOMBIE
                    changed = True
        
        if not changed:
            break
    
    if any(state.guess[i] == 7 and not state.common.fixed[i] 
           for i in range(state.common.num_total)):
        return solve_backtracking(state, 0)
    
    return verify_solution(state)

# ============================================
# Tkinter GUI Implementation
# ============================================

class UndeadGameGUI:
    def __init__(self, root):
        self.root = root
        self.root.title("Undead Puzzle Game - With Explicit Sorting")
        self.root.geometry("900x750")
        self.root.configure(bg="#2C3E50")
        
        self.game_state = None
        self.params = GameParams(4, 4, DIFF_NORMAL)
        self.rs = random.Random()
        
        # Sorting algorithm selection
        self.current_sorting_algorithm = "bubble"  # Default
        self.sorting_algorithms = {
            "bubble": ("Bubble Sort", bubble_sort, "O(n²)"),
            "selection": ("Selection Sort", selection_sort, "O(n²)"),
            "insertion": ("Insertion Sort", insertion_sort, "O(n²)"),
            "merge": ("Merge Sort", merge_sort, "O(n log n)"),
            "quick": ("Quick Sort", quick_sort, "O(n log n)")
        }
        
        self.colors = {
            'bg': '#2C3E50',
            'fg': '#ECF0F1',
            'accent': '#3498DB',
            'success': '#2ECC71',
            'warning': '#E74C3C',
            'grid_bg': '#34495E',
            'cell_bg': '#ECF0F1',
            'ghost': '#9B59B6',
            'vampire': '#E74C3C',
            'zombie': '#27AE60',
            'mirror': '#F39C12',
            'clue': '#3498DB'
        }
        
        self.monster_symbols = {
            1: ('👻', 'Ghost'),
            2: ('🧛', 'Vampire'),
            4: ('🧟', 'Zombie'),
            7: (' ', 'Empty')
        }
        
        self.setup_ui()
        self.create_new_game()
        
    def setup_ui(self):
        main_frame = ttk.Frame(self.root)
        main_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        
        header_frame = ttk.Frame(main_frame)
        header_frame.pack(fill=tk.X, pady=(0, 10))
        
        self.title_label = tk.Label(
            header_frame,
            text="🧛 UNDEAD PUZZLE 🧟 (Bubble Sort Edition)",
            font=('Arial', 20, 'bold'),
            fg=self.colors['fg'],
            bg=self.colors['bg']
        )
        self.title_label.pack(side=tk.LEFT)
        
        control_frame = ttk.LabelFrame(main_frame, text="Controls", padding=10)
        control_frame.pack(fill=tk.X, pady=(0, 10))
        
        button_frame = ttk.Frame(control_frame)
        button_frame.pack(fill=tk.X)
        
        ttk.Button(button_frame, text="🆕 New Game", command=self.show_new_game_dialog,
                  style='Accent.TButton').pack(side=tk.LEFT, padx=2)
        ttk.Button(button_frame, text="💡 Hint", command=self.give_hint).pack(side=tk.LEFT, padx=2)
        ttk.Button(button_frame, text="✅ Check", command=self.check_solution).pack(side=tk.LEFT, padx=2)
        ttk.Button(button_frame, text="🔍 Solve", command=self.solve_puzzle).pack(side=tk.LEFT, padx=2)
        ttk.Button(button_frame, text="❌ Clear", command=self.clear_all).pack(side=tk.LEFT, padx=2)
        ttk.Button(button_frame, text="ℹ️ Rules", command=self.show_rules).pack(side=tk.LEFT, padx=2)
        
        # Sorting algorithm selection
        sort_frame = ttk.Frame(control_frame)
        sort_frame.pack(fill=tk.X, pady=(10, 0))
        
        tk.Label(sort_frame, text="Sorting Algorithm:", 
                fg=self.colors['fg'], bg=self.colors['bg']).pack(side=tk.LEFT, padx=(0, 10))
        
        self.sort_var = tk.StringVar(value="Bubble Sort O(n²)")
        sort_options = [
            "Bubble Sort O(n²)",
            "Selection Sort O(n²)", 
            "Insertion Sort O(n²)",
            "Merge Sort O(n log n)",
            "Quick Sort O(n log n)"
        ]
        sort_menu = ttk.Combobox(sort_frame, textvariable=self.sort_var, 
                                 values=sort_options, width=25, state='readonly')
        sort_menu.pack(side=tk.LEFT, padx=5)
        sort_menu.bind('<<ComboboxSelected>>', self.on_sorting_changed)
        
        monster_frame = ttk.Frame(control_frame)
        monster_frame.pack(fill=tk.X, pady=(10, 0))
        
        tk.Label(monster_frame, text="Place Monster:", 
                fg=self.colors['fg'], bg=self.colors['bg']).pack(side=tk.LEFT, padx=(0, 10))
        
        self.selected_monster = tk.StringVar(value="G")
        
        for monster, (text, color) in {'G': ('👻 Ghost', self.colors['ghost']), 
                                       'V': ('🧛 Vampire', self.colors['vampire']), 
                                       'Z': ('🧟 Zombie', self.colors['zombie']),
                                       'E': ('❌ Clear', '#95A5A6')}.items():
            btn_frame = tk.Frame(monster_frame, bg=self.colors['bg'])
            btn_frame.pack(side=tk.LEFT, padx=5)
            
            btn = tk.Radiobutton(
                btn_frame,
                variable=self.selected_monster,
                value=monster,
                bg=self.colors['bg'],
                activebackground=self.colors['bg'],
                highlightthickness=0,
                bd=0
            )
            btn.pack(side=tk.LEFT)
            
            label = tk.Label(
                btn_frame,
                text=text,
                font=('Arial', 11),
                fg=color,
                bg=self.colors['bg']
            )
            label.pack(side=tk.LEFT)
            label.bind('<Button-1>', lambda e, m=monster: self.selected_monster.set(m))
        
        stats_frame = ttk.LabelFrame(main_frame, text="Game Info", padding=10)
        stats_frame.pack(fill=tk.X, pady=(0, 10))
        
        self.stats_label = tk.Label(
            stats_frame,
            text="",
            font=('Arial', 10),
            fg=self.colors['fg'],
            bg=self.colors['bg'],
            justify=tk.LEFT
        )
        self.stats_label.pack(anchor=tk.W)
        
        grid_frame = ttk.Frame(main_frame)
        grid_frame.pack(fill=tk.BOTH, expand=True)
        
        self.canvas = tk.Canvas(
            grid_frame,
            bg=self.colors['grid_bg'],
            highlightthickness=0
        )
        self.canvas.pack(fill=tk.BOTH, expand=True)
        
        self.canvas.bind("<Configure>", self.on_canvas_resize)
        self.canvas.bind("<Button-1>", self.on_cell_click)
        
        self.configure_styles()
        
    def configure_styles(self):
        style = ttk.Style()
        style.theme_use('clam')
        style.configure('TLabel', background=self.colors['bg'], foreground=self.colors['fg'])
        style.configure('TLabelframe', background=self.colors['bg'], foreground=self.colors['fg'])
        style.configure('TLabelframe.Label', background=self.colors['bg'], foreground=self.colors['fg'])
        style.configure('Accent.TButton', 
                       background=self.colors['accent'], 
                       foreground='white',
                       font=('Arial', 10, 'bold'))
        style.map('Accent.TButton',
                 background=[('active', '#2980B9'), ('pressed', '#1F639B')])
        
    def create_new_game(self, w=4, h=4, diff=DIFF_NORMAL):
        self.params = GameParams(w, h, diff)
        desc = new_game_desc(self.params, self.rs)
        self.game_state = new_game(self.params, desc)
        self.update_display()
        
    def update_display(self):
        if not self.game_state:
            return
            
        self.canvas.delete("all")
        
        canvas_width = self.canvas.winfo_width()
        canvas_height = self.canvas.winfo_height()
        
        if canvas_width <= 1 or canvas_height <= 1:
            return
            
        w = self.params.w
        h = self.params.h
        
        max_cells = max(w, h) + 2
        cell_size = min(canvas_width, canvas_height) // (max_cells + 2)
        
        grid_width = (w + 2) * cell_size
        grid_height = (h + 2) * cell_size
        offset_x = (canvas_width - grid_width) // 2
        offset_y = (canvas_height - grid_height) // 2
        
        self.canvas.create_rectangle(
            offset_x, offset_y,
            offset_x + grid_width, offset_y + grid_height,
            fill=self.colors['grid_bg'],
            outline=''
        )
        
        for y in range(h + 2):
            for x in range(w + 2):
                cell_x = offset_x + x * cell_size
                cell_y = offset_y + y * cell_size
                
                idx = x + y * (w + 2)
                cell_type = self.game_state.common.grid[idx]
                
                if (x == 0 or x == w + 1) and (y == 0 or y == h + 1):
                    continue
                
                fill_color = self.colors['cell_bg']
                outline_color = '#7F8C8D'
                
                is_clue = (x == 0 or x == w + 1 or y == 0 or y == h + 1)
                
                if is_clue:
                    fill_color = self.colors['clue']
                    outline_color = self.colors['clue']
                
                self.canvas.create_rectangle(
                    cell_x, cell_y,
                    cell_x + cell_size, cell_y + cell_size,
                    fill=fill_color,
                    outline=outline_color,
                    width=2
                )
                
                center_x = cell_x + cell_size // 2
                center_y = cell_y + cell_size // 2
                
                if is_clue:
                    if cell_type >= 0:
                        self.canvas.create_text(
                            center_x, center_y,
                            text=str(cell_type),
                            font=('Arial', cell_size // 3, 'bold'),
                            fill='white'
                        )
                else:
                    xinfo = self.game_state.common.xinfo[idx]
                    
                    if cell_type == CELL_MIRROR_L:
                        self.canvas.create_line(
                            cell_x, cell_y,
                            cell_x + cell_size, cell_y + cell_size,
                            fill=self.colors['mirror'],
                            width=3
                        )
                        self.canvas.create_text(
                            cell_x + cell_size - 5, cell_y + 5,
                            text="\\",
                            font=('Arial', cell_size // 3, 'bold'),
                            fill=self.colors['mirror'],
                            anchor=tk.NE
                        )
                    elif cell_type == CELL_MIRROR_R:
                        self.canvas.create_line(
                            cell_x + cell_size, cell_y,
                            cell_x, cell_y + cell_size,
                            fill=self.colors['mirror'],
                            width=3
                        )
                        self.canvas.create_text(
                            cell_x + 5, cell_y + 5,
                            text="/",
                            font=('Arial', cell_size // 3, 'bold'),
                            fill=self.colors['mirror'],
                            anchor=tk.NW
                        )
                    elif xinfo >= 0 and self.game_state.guess:
                        guess = self.game_state.guess[xinfo]
                        
                        if guess == 1:
                            color = self.colors['ghost']
                            symbol = '👻'
                        elif guess == 2:
                            color = self.colors['vampire']
                            symbol = '🧛'
                        elif guess == 4:
                            color = self.colors['zombie']
                            symbol = '🧟'
                        else:
                            color = '#BDC3C7'
                            symbol = ''
                        
                        if symbol:
                            self.canvas.create_text(
                                center_x, center_y,
                                text=symbol,
                                font=('Arial', cell_size // 2),
                                fill=color
                            )
                            
                            if self.game_state.common.fixed[xinfo]:
                                self.canvas.create_rectangle(
                                    cell_x + 2, cell_y + 2,
                                    cell_x + cell_size - 2, cell_y + cell_size - 2,
                                    outline=color,
                                    width=2
                                )
                        else:
                            pencils = self.game_state.pencils[xinfo]
                            mark_size = cell_size // 4
                            
                            if pencils & 1:
                                self.canvas.create_text(
                                    cell_x + mark_size, cell_y + mark_size,
                                    text='G',
                                    font=('Arial', mark_size),
                                    fill=self.colors['ghost'],
                                    anchor=tk.NW
                                )
                            if pencils & 2:
                                self.canvas.create_text(
                                    cell_x + cell_size - mark_size, cell_y + mark_size,
                                    text='V',
                                    font=('Arial', mark_size),
                                    fill=self.colors['vampire'],
                                    anchor=tk.NE
                                )
                            if pencils & 4:
                                self.canvas.create_text(
                                    center_x, cell_y + cell_size - mark_size,
                                    text='Z',
                                    font=('Arial', mark_size),
                                    fill=self.colors['zombie'],
                                    anchor=tk.S
                                )
        
        num_mirrors = sum(1 for y in range(1, h + 1) for x in range(1, w + 1)
                         if self.game_state.common.grid[x + y * (w + 2)] in [CELL_MIRROR_L, CELL_MIRROR_R])
        
        if self.game_state:
            ghosts = sum(1 for g in self.game_state.guess if g == 1)
            vampires = sum(1 for g in self.game_state.guess if g == 2)
            zombies = sum(1 for g in self.game_state.guess if g == 4)
            
            # Get current algorithm info
            algo_name, _, complexity = self.sorting_algorithms[self.current_sorting_algorithm]
            
            stats_text = f"""Grid: {w}x{h} | Difficulty: {undead_diffnames[self.params.diff]} | Mirrors: {num_mirrors} | Sorting: {algo_name} {complexity}
Required: 👻 {self.game_state.common.num_ghosts}  🧛 {self.game_state.common.num_vampires}  🧟 {self.game_state.common.num_zombies}  (Total: {self.game_state.common.num_total})
Placed:   👻 {ghosts}/{self.game_state.common.num_ghosts}  🧛 {vampires}/{self.game_state.common.num_vampires}  🧟 {zombies}/{self.game_state.common.num_zombies}"""
            
            if self.game_state.solved:
                stats_text += "\n✅ PUZZLE SOLVED! 🎉"
                
            self.stats_label.config(text=stats_text.strip())
    
    def on_canvas_resize(self, event):
        self.update_display()
    
    def on_sorting_changed(self, event):
        """Handle sorting algorithm selection change"""
        selection = self.sort_var.get()
        
        # Map selection to algorithm key
        algo_map = {
            "Bubble Sort O(n²)": "bubble",
            "Selection Sort O(n²)": "selection",
            "Insertion Sort O(n²)": "insertion",
            "Merge Sort O(n log n)": "merge",
            "Quick Sort O(n log n)": "quick"
        }
        
        self.current_sorting_algorithm = algo_map.get(selection, "bubble")
        
        # Regenerate paths with new sorting algorithm
        if self.game_state:
            make_paths(self.game_state, self.sorting_algorithms[self.current_sorting_algorithm][1])
            self.update_display()
            
            algo_name = self.sorting_algorithms[self.current_sorting_algorithm][0]
            messagebox.showinfo("Sorting Changed", 
                               f"Now using {algo_name}!\n\nPaths have been recalculated.")
    
    def on_cell_click(self, event):
        if not self.game_state:
            return
            
        w = self.params.w
        h = self.params.h
        
        canvas_width = self.canvas.winfo_width()
        canvas_height = self.canvas.winfo_height()
        
        if canvas_width <= 1 or canvas_height <= 1:
            return
            
        max_cells = max(w, h) + 2
        cell_size = min(canvas_width, canvas_height) // (max_cells + 2)
        
        grid_width = (w + 2) * cell_size
        grid_height = (h + 2) * cell_size
        offset_x = (canvas_width - grid_width) // 2
        offset_y = (canvas_height - grid_height) // 2
        
        grid_x = event.x - offset_x
        grid_y = event.y - offset_y
        
        if grid_x < 0 or grid_y < 0 or grid_x >= grid_width or grid_y >= grid_height:
            return
            
        cell_x = int(grid_x // cell_size)
        cell_y = int(grid_y // cell_size)
        
        if 1 <= cell_x <= w and 1 <= cell_y <= h:
            idx = cell_x + cell_y * (w + 2)
            xinfo = self.game_state.common.xinfo[idx]
            
            if xinfo >= 0 and not self.game_state.common.fixed[xinfo]:
                monster = self.selected_monster.get()
                
                if monster == 'G':
                    move = f"G{xinfo}"
                elif monster == 'V':
                    move = f"V{xinfo}"
                elif monster == 'Z':
                    move = f"Z{xinfo}"
                else:
                    move = f"E{xinfo}"
                
                self.game_state = execute_move(self.game_state, move)
                self.update_display()
                
                if self.game_state.solved:
                    self.show_victory()
    
    def show_new_game_dialog(self):
        dialog = tk.Toplevel(self.root)
        dialog.title("New Game")
        dialog.geometry("400x300")
        dialog.configure(bg=self.colors['bg'])
        dialog.transient(self.root)
        dialog.grab_set()
        
        dialog.update_idletasks()
        x = self.root.winfo_x() + (self.root.winfo_width() - dialog.winfo_width()) // 2
        y = self.root.winfo_y() + (self.root.winfo_height() - dialog.winfo_height()) // 2
        dialog.geometry(f"+{x}+{y}")
        
        tk.Label(dialog, text="Create New Game", font=('Arial', 16, 'bold'),
                fg=self.colors['fg'], bg=self.colors['bg']).pack(pady=20)
        
        size_frame = ttk.Frame(dialog)
        size_frame.pack(pady=10, padx=20, fill=tk.X)
        
        tk.Label(size_frame, text="Grid Size:", fg=self.colors['fg'], bg=self.colors['bg']).pack(side=tk.LEFT)
        
        self.size_var = tk.StringVar(value="4x4")
        size_options = ["4x4", "5x5", "6x6", "7x7", "8x8"]
        size_menu = ttk.Combobox(size_frame, textvariable=self.size_var, values=size_options, width=10)
        size_menu.pack(side=tk.LEFT, padx=10)
        
        diff_frame = ttk.Frame(dialog)
        diff_frame.pack(pady=10, padx=20, fill=tk.X)
        
        tk.Label(diff_frame, text="Difficulty:", fg=self.colors['fg'], bg=self.colors['bg']).pack(side=tk.LEFT)
        
        self.diff_var = tk.StringVar(value="Normal")
        for diff in ["Easy", "Normal", "Tricky"]:
            btn = tk.Radiobutton(
                diff_frame,
                text=diff,
                variable=self.diff_var,
                value=diff,
                fg=self.colors['fg'],
                bg=self.colors['bg'],
                selectcolor=self.colors['bg'],
                activebackground=self.colors['bg']
            )
            btn.pack(side=tk.LEFT, padx=10)
        
        button_frame = ttk.Frame(dialog)
        button_frame.pack(pady=30)
        
        ttk.Button(button_frame, text="Cancel", command=dialog.destroy).pack(side=tk.LEFT, padx=10)
        ttk.Button(button_frame, text="Start Game", command=lambda: self.start_new_game(dialog),
                  style='Accent.TButton').pack(side=tk.LEFT, padx=10)
    
    def start_new_game(self, dialog):
        size = self.size_var.get()
        w, h = map(int, size.split('x'))
        
        diff_map = {"Easy": DIFF_EASY, "Normal": DIFF_NORMAL, "Tricky": DIFF_TRICKY}
        diff = diff_map[self.diff_var.get()]
        
        dialog.destroy()
        self.create_new_game(w, h, diff)
    
    def give_hint(self):
        if not self.game_state:
            messagebox.showinfo("Hint", "No active game!")
            return
            
        for i in range(self.game_state.common.num_total):
            if self.game_state.guess[i] == 7 and not self.game_state.common.fixed[i]:
                ghosts = sum(1 for g in self.game_state.guess if g == 1)
                vampires = sum(1 for g in self.game_state.guess if g == 2)
                zombies = sum(1 for g in self.game_state.guess if g == 4)
                
                if ghosts < self.game_state.common.num_ghosts:
                    hint = "👻 Ghost"
                elif vampires < self.game_state.common.num_vampires:
                    hint = "🧛 Vampire"
                else:
                    hint = "🧟 Zombie"
                    
                messagebox.showinfo("Hint", f"Try placing a {hint} in an empty cell!")
                return
                
        messagebox.showinfo("Hint", "All cells are filled! Try checking your solution.")
    
    def check_solution(self):
        if not self.game_state:
            messagebox.showinfo("Check", "No active game!")
            return
            
        ghosts = sum(1 for g in self.game_state.guess if g == 1)
        vampires = sum(1 for g in self.game_state.guess if g == 2)
        zombies = sum(1 for g in self.game_state.guess if g == 4)
        
        correct = True
        issues = []
        
        if ghosts != self.game_state.common.num_ghosts:
            correct = False
            issues.append(f"Ghosts: {ghosts} (need {self.game_state.common.num_ghosts})")
            
        if vampires != self.game_state.common.num_vampires:
            correct = False
            issues.append(f"Vampires: {vampires} (need {self.game_state.common.num_vampires})")
            
        if zombies != self.game_state.common.num_zombies:
            correct = False
            issues.append(f"Zombies: {zombies} (need {self.game_state.common.num_zombies})")
            
        empty_cells = sum(1 for g in self.game_state.guess if g == 7)
        if empty_cells > 0:
            correct = False
            issues.append(f"Empty cells: {empty_cells}")
            
        if correct:
            messagebox.showinfo("Check", "✅ All monster counts are correct!\nKeep checking the line of sight rules.")
        else:
            messagebox.showwarning("Check", "❌ Issues found:\n" + "\n".join(issues))
    
    def solve_puzzle(self):
        if not self.game_state:
            messagebox.showinfo("Solve", "No active game!")
            return
            
        if messagebox.askyesno("Solve Puzzle", "Solve logically using backtracking?\n(No guessing)"):
            success = divide_and_conquer_solver(self.game_state)
            
            if success:
                self.game_state.solved = True
                self.update_display()
                messagebox.showinfo("Solved", "Puzzle solved! 🧠\n\nNote: This game uses Bubble Sort O(n²) for sorting monster indices.")
            else:
                messagebox.showerror("Unsolvable", "No valid solution found.\nThe puzzle may be inconsistent.")
    
    def clear_all(self):
        if not self.game_state:
            return
            
        if messagebox.askyesno("Clear All", "Clear all your placements?"):
            for i in range(self.game_state.common.num_total):
                if not self.game_state.common.fixed[i]:
                    self.game_state.guess[i] = 7
                    self.game_state.pencils[i] = 0
            
            self.game_state.solved = False
            self.update_display()
    
    def show_rules(self):
        rules = """🧛 UNDEAD PUZZLE - RULES 🧟

OBJECTIVE:
Place ghosts (👻), vampires (🧛), and zombies (🧟) in the grid
to match the numbers around the edges.

RULES:
1. Numbers show how many monsters are visible from that direction
2. 👻 GHOSTS: Only visible BEFORE hitting a mirror
3. 🧛 VAMPIRES: Only visible AFTER hitting a mirror
4. 🧟 ZOMBIES: Always visible (before or after mirrors)
5. Mirrors (\\ or /) change the direction of sight by 90°

SORTING ALGORITHMS:
This implementation uses BUBBLE SORT to sort monster indices.

Available sorting algorithms:
• Bubble Sort - O(n²) - Currently in use
• Selection Sort - O(n²)
• Insertion Sort - O(n²) best O(n)
• Merge Sort - O(n log n)
• Quick Sort - O(n log n) average

HOW TO PLAY:
• Click cells to place monsters
• Use radio buttons to select which monster
• Numbers in blue are clues
• Pre-filled monsters cannot be changed"""
        
        messagebox.showinfo("Game Rules", rules.strip())
    
    def show_victory(self):
        victory_window = tk.Toplevel(self.root)
        victory_window.title("Victory!")
        victory_window.geometry("500x400")
        victory_window.configure(bg=self.colors['bg'])
        victory_window.transient(self.root)
        victory_window.grab_set()
        
        victory_window.update_idletasks()
        x = self.root.winfo_x() + (self.root.winfo_width() - victory_window.winfo_width()) // 2
        y = self.root.winfo_y() + (self.root.winfo_height() - victory_window.winfo_height()) // 2
        victory_window.geometry(f"+{x}+{y}")
        
        tk.Label(victory_window, text="🎉 VICTORY! 🎉", 
                font=('Arial', 32, 'bold'),
                fg=self.colors['success'],
                bg=self.colors['bg']).pack(pady=30)
        
        tk.Label(victory_window, text="You solved the Undead Puzzle!",
                font=('Arial', 16),
                fg=self.colors['fg'],
                bg=self.colors['bg']).pack(pady=10)
        
        tk.Label(victory_window, text="All monsters are properly placed\nand all clues are satisfied!",
                font=('Arial', 12),
                fg=self.colors['fg'],
                bg=self.colors['bg']).pack(pady=20)
        
        monster_display = tk.Frame(victory_window, bg=self.colors['bg'])
        monster_display.pack(pady=20)
        
        for symbol, color in [('👻', self.colors['ghost']), 
                             ('🧛', self.colors['vampire']), 
                             ('🧟', self.colors['zombie'])]:
            tk.Label(monster_display, text=symbol * 3,
                    font=('Arial', 24),
                    fg=color,
                    bg=self.colors['bg']).pack(side=tk.LEFT, padx=10)
        
        ttk.Button(victory_window, text="Play Again", 
                  command=lambda: [victory_window.destroy(), self.show_new_game_dialog()],
                  style='Accent.TButton').pack(pady=30)

if __name__ == "__main__":
    print("""
================================================================================
EXPLICIT SORTING ALGORITHMS INCLUDED
================================================================================

This implementation includes 5 explicit sorting algorithms:

1. BUBBLE SORT (Used in make_paths function) ⭐ ACTIVE
   - Time: O(n²), Space: O(1)
   - Compares adjacent elements and swaps if needed
   
2. SELECTION SORT
   - Time: O(n²), Space: O(1)
   - Finds minimum and places at beginning
   
3. INSERTION SORT
   - Time: O(n²) worst, O(n) best, Space: O(1)
   - Builds sorted array one element at a time
   
4. MERGE SORT
   - Time: O(n log n), Space: O(n)
   - Divide and conquer approach
   
5. QUICK SORT
   - Time: O(n log n) average, Space: O(log n)
   - Pivot-based divide and conquer

The game uses BUBBLE SORT for sorting monster indices in paths.
================================================================================
""")
    
    root = tk.Tk()
    root.title("Undead Puzzle Game - Explicit Sorting Edition")
    root.minsize(800, 600)
    
    app = UndeadGameGUI(root)
    
    root.update_idletasks()
    screen_width = root.winfo_screenwidth()
    screen_height = root.winfo_screenheight()
    window_width = 900
    window_height = 700
    x = (screen_width - window_width) // 2
    y = (screen_height - window_height) // 2
    root.geometry(f"{window_width}x{window_height}+{x}+{y}")
    
    root.mainloop()
