module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.minus_locus_of_weights_extreme
public import Aesop.BuiltinRules
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.CoeSort
public import Mathlib.Data.Subtype
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Tactic.ToAdditive

@[expose] public section

namespace HodgeAtoms

/-- The order argument for the minus locus, obtained from the plus locus by negating all weights
and ranks and exchanging the two ends. If a point is semistable exactly when the odd number `A - 1`
lies between twice two of its occurring weights, then the semistable points are the points of the
cut at the even rank `A` with no limit at zero inside the cut. -/
@[blueprint "minus_locus_of_weights"]
theorem minusLocus_iff_of_weights {P Zt Comp : Type*} (Fixed : Set P) (mk : Fixed → Comp)
    (χ : Comp → ℤ) (e : Zt → Comp) (w : Zt → ℤ) (occ : P → Set ℤ) (Lim : Bool → P → P → Prop)
    (InU SS : P → Prop) (A k : ℤ) (hk : A = 2 * k)
    (crit : ∀ x, SS x ↔ ∃ b ∈ occ x, ∃ b' ∈ occ x, 2 * b ≤ A - 1 ∧ A - 1 ≤ 2 * b')
    (hχ : ∀ z, χ (e z) = 2 * w z)
    (hfixedWt : ∀ y (hy : y ∈ Fixed), ∃ z, e z = mk ⟨y, hy⟩ ∧ occ y = {w z})
    (horbit : ∀ x, x ∉ Fixed → ∃ b₀ bInf : ℤ, IsLeast (occ x) b₀ ∧ IsGreatest (occ x) bInf ∧
      b₀ < bInf ∧
      (∀ y, Lim false x y → ∃ hy : y ∈ Fixed, ∃ z, e z = mk ⟨y, hy⟩ ∧ w z = b₀) ∧
      (∀ y, Lim true x y → ∃ hy : y ∈ Fixed, ∃ z, e z = mk ⟨y, hy⟩ ∧ w z = bInf))
    (hbound : ∀ x, x ∉ Fixed → ∀ b₀ bInf : ℤ, IsLeast (occ x) b₀ → IsGreatest (occ x) bInf →
      ∀ z, ((¬∃ y, Lim false x y) → b₀ ≤ w z) ∧ ((¬∃ y, Lim true x y) → w z ≤ bInf))
    (hself : ∀ b y, y ∈ Fixed → Lim b y y)
    (huniq : ∀ b x y z, Lim b x y → Lim b x z → y = z)
    (memU : ∀ x, InU x ↔
      (∀ F, χ F < A → ¬∃ y : Fixed, mk y = F ∧ Lim true x y.val) ∧
      (∀ F, A < χ F → ¬∃ y : Fixed, mk y = F ∧ Lim false x y.val))
    (z₀ z₁ : Zt) (hz₀ : 2 * w z₀ = A) (hz₁ : 2 * w z₁ < A) :
    ∀ x, SS x ↔ InU x ∧ ¬∃ y, InU y ∧ Lim false x y :=
  minusLocus_iff_of_weights_extreme Fixed mk χ e w occ Lim InU SS A k hk
    crit hχ hfixedWt horbit hbound hself huniq memU z₀ hz₀
    (fun x hx hnolim b₀ bInf hl hg => by
      have hle : b₀ ≤ w z₁ := (hbound x hx b₀ bInf hl hg z₁).1 hnolim
      omega)

end HodgeAtoms
