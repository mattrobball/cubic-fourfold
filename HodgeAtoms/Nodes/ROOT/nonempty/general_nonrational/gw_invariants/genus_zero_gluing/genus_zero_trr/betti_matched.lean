module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.betti_linear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.betti_square

public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.WeilCohomology
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open BettiWeil Chow.StacksHomotopyBridge

set_option backward.isDefEq.respectTransparency false

open TauCeti.AlgebraicGeometry.Chow (ChowGroup)


/-- A Chow intersection of two pullbacks pairs with an arbitrary total test
class by placing the second normalized cycle class on the right. -/
@[blueprint "HodgeAtoms.trrBetti_matched"]
theorem trrBetti_matched {L R W : (SmoothProjectiveScheme ℂ).FullSubcategory}
    [AlgebraicGeometry.IsIntegral W.obj.left] [IsLocallyNoetherian W.obj.left]
    [IsProjective W.obj.hom] [LocallyOfFiniteType (W.obj.left ↘ Spec (.of ℂ))]
    (m : ℕ) [SmoothOfRelativeDimension m W.obj.hom] [Smooth W.obj.hom]
    (l : W ⟶ L) (r : W ⟶ R) (c d i j k : ℤ) (h : c + d + k = m)
    (x : ChowGroup L.obj.left i) (y : ChowGroup R.obj.left j)
    (z : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation ℂ) W.obj.hom k)
    (hz : chowGroupToCodimension W.obj.hom k (c + d) z =
      Stacks.Chow.codimensionIntersectionProduct ℂ W.obj.hom c d
        (Stacks.Chow.codimensionGysin W.obj.hom L.obj.hom (Over.w l.hom) c
          (chowGroupToCodimension L.obj.hom i c (tauCeti_chowEquiv L.obj.hom i x)))
        (Stacks.Chow.codimensionGysin W.obj.hom R.obj.hom (Over.w r.hom) d
          (chowGroupToCodimension R.obj.hom j d (tauCeti_chowEquiv R.obj.hom j y))))
    (A : OrdinaryCohomologyRing (ComplexPoint W.obj) ℚ) :
    let O := fun X => OrdinaryCohomologyRing (ComplexPoint X) ℚ
    let pull := fun {X X' : Over (Spec (.of ℂ))} (p : X ⟶ X') =>
      show O X' →ₐ[ℚ] O X from ordinaryCohomologyPullback ℚ (complexAnalytification.map p).hom
    totalMixedKroneckerPairing ℚ (bettiSpace W) A
        (projectiveCycleClassTotal W.obj k (1 ⊗ₜ[ℤ] (tauCeti_chowEquiv W.obj.hom k).symm z)) =
      ((bettiSpace W).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ (2 * m)
        ((pull l.hom (trrBetti_linear L c i (1 ⊗ₜ[ℤ] x)) * A *
          pull r.hom (trrBetti_linear R d j (1 ⊗ₜ[ℤ] y))) (2 * m))).hom
          (rationalFundamentalClass m W.obj) := by
  intro O pull
  have he := trrBetti_class_int W m (c + d) k h z A
  dsimp only at he
  rw [hz, trrBetti_class_mul, mul_assoc, trrBetti_class_comm W d _ A, ← mul_assoc,
    trrBetti_class_pull l, trrBetti_class_pull r, trrBetti_pull l, trrBetti_pull r] at he
  rw [trrBetti_linear_tmul, trrBetti_linear_tmul]
  exact he

end HodgeAtoms
