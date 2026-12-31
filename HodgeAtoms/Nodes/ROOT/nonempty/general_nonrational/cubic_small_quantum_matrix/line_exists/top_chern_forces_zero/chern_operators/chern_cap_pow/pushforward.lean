module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.pushforward
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.iso

/-! Iterated first Chern cap operators commute with pushforward along a closed immersion. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped Classical

universe u

namespace HodgeAtoms.ChernOperators

/-- For a closed immersion `i : Z ⟶ X` of schemes over `F` and an isomorphism `i^* M ≅ M'`, the iterated Chern cap `c₁(M)^r ∩ -` commutes with `i_*`: `c₁(M)^r ∩ i_* β = i_*(c₁(M')^r ∩ β)`. -/
@[blueprint "chern_cap_pow.pushforward"]
lemma chernCapPow_pushforward (F : Type u) [Field F] {Z X : Scheme.{u}} [IsLocallyNoetherian Z] [IsLocallyNoetherian X]
    [Z.Over (Spec (CommRingCat.of F))] [X.Over (Spec (CommRingCat.of F))]
    [LocallyOfFiniteType (Z ↘ Spec (CommRingCat.of F))]
    [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of F))]
    (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (CommRingCat.of F))]
    (M : InvertibleSheaf X) (M' : InvertibleSheaf Z)
    (eM : (InvertibleSheaf.pullback i).obj M ≅ M') (r : ℕ) (k : ℤ)
    (β : ChowGroup Z (k + r)) :
    haveI := M.property; haveI := M'.property
    ChernOperators.chernCapPow F M.obj r k (ChowGroup.pushforward i β) =
      ChowGroup.pushforward i (ChernOperators.chernCapPow F M'.obj r k β) := by
  classical
  have hMpPush (u v : ℤ) (h : u = v) (x : ChowGroup Z u) :
      Eq.mp (congrArg (ChowGroup X) h) (ChowGroup.pushforward i x) =
        ChowGroup.pushforward i (Eq.mp (congrArg (ChowGroup Z) h) x) := by
    subst v
    rfl
  revert k
  induction r with
  | zero =>
    intro k β
    simp only [chernCapPow_zero_apply]
    exact hMpPush (k + (0 : ℕ)) k (by simp) β
  | succ r ihr =>
    intro k β
    haveI := M.property; haveI := M'.property
    haveI := ((InvertibleSheaf.pullback i).obj M).property
    simp only [chernCapPow_succ_apply]
    rw [hMpPush _ _ (by push_cast; ring), HodgeAtoms.Chow.ChowGroup.chernCap_pushforward F i M.obj,
      HodgeAtoms.Chow.ChowGroup.chernCap_iso F ((Scheme.Modules.pullback i).obj M.obj) M'.obj
        ((SheafOfModules.isInvertible Z).ι.mapIso eM), ihr k]

end HodgeAtoms.ChernOperators
