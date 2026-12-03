module

public import SmoothDimensionDrop.Defs
public import Mathlib

@[expose] public section

/-! The bump profile `ψ` and the data of a bump `x ↦ a ψ((x - q) / r)`. -/

namespace SmoothDimensionDrop

open Filter Topology Set
open scoped ENNReal NNReal ContDiff

/-- The bump profile `ψ(t) = exp (1 - 1 / (1 - t²))` for `|t| < 1` and `ψ(t) = 0`
otherwise. -/
noncomputable def psi (t : ℝ) : ℝ := Real.exp 1 * expNegInvGlue (1 - t ^ 2)

/-- Data of a bump `x ↦ a ψ((x - q) / r)`: amplitude `a ≥ 0`, centre `q`, radius `r > 0`. -/
structure Bump where
  /-- The amplitude. -/
  a : ℝ
  /-- The centre. -/
  q : ℝ
  /-- The radius. -/
  r : ℝ
  a_nonneg : 0 ≤ a
  r_pos : 0 < r

namespace Bump

/-- The bump function `b(x) = a ψ((x - q) / r)`. -/
noncomputable def fn (β : Bump) (x : ℝ) : ℝ := β.a * psi ((x - β.q) / β.r)

/-- The closed support `U = [q - r, q + r]`, empty for a zero bump. -/
def supp (β : Bump) : Set ℝ := {x | 0 < β.a ∧ |x - β.q| ≤ β.r}

end Bump

end SmoothDimensionDrop
