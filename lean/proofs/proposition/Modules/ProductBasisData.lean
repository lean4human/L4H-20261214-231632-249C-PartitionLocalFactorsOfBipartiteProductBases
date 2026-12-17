import Mathlib

open scoped BigOperators

abbrev CounterexampleRay := Fin 18
abbrev CounterexampleLabel := CounterexampleRay × Fin 2

def cabelloVector : CounterexampleRay → Fin 4 → ℤ :=
  ![![0, 0, 0, 1],
  ![0, 0, 1, 0],
  ![1, 1, 0, 0],
  ![1, -1, 0, 0],
  ![0, 1, 0, 0],
  ![1, 0, 1, 0],
  ![1, 0, -1, 0],
  ![1, -1, 1, -1],
  ![1, -1, -1, 1],
  ![0, 0, 1, 1],
  ![1, 1, 1, 1],
  ![0, 1, 0, -1],
  ![1, 0, 0, 1],
  ![1, 0, 0, -1],
  ![0, 1, -1, 0],
  ![1, 1, -1, 1],
  ![1, 1, 1, -1],
  ![-1, 1, 1, 1]]

def cabelloEndpoints : CounterexampleRay → Fin 9 × Fin 9 :=
  ![(0, 1),
  (0, 4),
  (0, 2),
  (0, 6),
  (1, 4),
  (1, 7),
  (1, 3),
  (2, 3),
  (2, 5),
  (2, 6),
  (3, 5),
  (3, 7),
  (4, 8),
  (4, 5),
  (5, 8),
  (6, 7),
  (6, 8),
  (7, 8)]

def cabelloSupport (ray : CounterexampleRay) : Finset (Fin 9) :=
  {(cabelloEndpoints ray).1, (cabelloEndpoints ray).2}

def contextVector (v : CounterexampleLabel) (j : Fin 9) : ℤ :=
  if j = (cabelloEndpoints v.1).1 then 1
  else if j = (cabelloEndpoints v.1).2 then (if v.2 = 0 then 1 else -1)
  else 0

def integerDot {n : ℕ} (left right : Fin n → ℤ) : ℤ :=
  ∑ j, left j * right j

theorem cabelloNormPositive (v : CounterexampleRay) :
    0 < integerDot (cabelloVector v) (cabelloVector v) := by
  fin_cases v <;> decide

theorem contextNormPositive (v : CounterexampleLabel) :
    0 < integerDot (contextVector v) (contextVector v) := by
  obtain ⟨ray,sign⟩ := v
  fin_cases ray <;> fin_cases sign <;> decide

theorem cabelloSupport_card (v : CounterexampleRay) : (cabelloSupport v).card = 2 := by
  fin_cases v <;> decide

theorem productBasis_integer_orthogonal (u v : CounterexampleLabel) (hne : u ≠ v) :
    integerDot (cabelloVector u.1) (cabelloVector v.1) = 0 ∨
      integerDot (contextVector u) (contextVector v) = 0 := by
  revert u v
  decide +kernel

theorem context_orthogonal_disjoint (u v : CounterexampleLabel) (hne : u.1 ≠ v.1)
    (orthogonal : integerDot (contextVector u) (contextVector v) = 0) :
    Disjoint (cabelloSupport u.1) (cabelloSupport v.1) := by
  revert u v
  decide +kernel
