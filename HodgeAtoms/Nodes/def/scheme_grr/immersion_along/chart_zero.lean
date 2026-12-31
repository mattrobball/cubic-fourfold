module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.LocalizedModificationComparison
import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.BabyCaseTensor
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.AlongAnIsomorphism

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- **Recovering the fibre at zero from the affine chart**: let `f : X ⟶ S`,
`b : W ⟶ 𝐏¹_X` be an isomorphism over the affine chart, `Q` on `W` and `E` on `X`.
If the derived pullback of `Q` along the chart `W ×_{𝐏¹_X} 𝐀¹_X ⟶ W` is isomorphic to
the derived pullback of `E` along the chart followed by the structure morphism
`W ⟶ X`, then the derived pullback of `Q` along the section at zero `X ⟶ W` is
isomorphic to `E`. The section at zero, viewed in the chart, pulls the given
isomorphism back to `X`; on the left it becomes the section at zero, and on the
right the identity of `X`. -/
theorem sectionZeroChartIso {S X W : Scheme.{u}} (f : X ⟶ S)
    (b : W ⟶ projectiveLineProduct f)
    (hA : IsIso (pullback.snd b (projectiveLineAffineChart f)))
    (Q : DerivedCategory W.Modules) (E : DerivedCategory X.Modules)
    (h : Nonempty ((derivedPullback
        (pullback.fst b (projectiveLineAffineChart f)).toLRSHom.toShHom).obj Q ≅
      (derivedPullback
        (pullback.fst b (projectiveLineAffineChart f) ≫
          modificationProjection f b).toLRSHom.toShHom).obj E)) :
    Nonempty ((derivedPullback (modificationSectionAtZero f b
      (isIso_modificationFibreAtZeroProjection f b hA)).toLRSHom.toShHom).obj Q ≅ E) := by
  let t : X ⟶ Limits.pullback b (projectiveLineAffineChart f) :=
    pullback.lift
      (modificationSectionAtZero f b (isIso_modificationFibreAtZeroProjection f b hA))
      (affineLineZeroSection X) (by
        rw [modificationSectionAtZero_comp f b hA,
          affineLineZeroSection_comp_projectiveLineAffineChart])
  have ht_fst : t ≫ pullback.fst b (projectiveLineAffineChart f) =
      modificationSectionAtZero f b (isIso_modificationFibreAtZeroProjection f b hA) :=
    pullback.lift_fst _ _ _
  have ht_proj : t ≫ (pullback.fst b (projectiveLineAffineChart f) ≫
      modificationProjection f b) = 𝟙 X := by
    rw [← Category.assoc, ht_fst, modificationSectionAtZero_comp_projection f b hA]
  obtain ⟨e⟩ := h
  have e' := (derivedPullback t.toLRSHom.toShHom).mapIso e
  have hleft := derivedPullbackCompIsoOfScheme t
    (pullback.fst b (projectiveLineAffineChart f)) Q
  rw [ht_fst] at hleft
  have hright := derivedPullbackCompIsoOfScheme t
    (pullback.fst b (projectiveLineAffineChart f) ≫ modificationProjection f b) E
  rw [ht_proj] at hright
  exact ⟨hleft.symm ≪≫ e' ≪≫ hright ≪≫
    (Stacks.Cohomology.DerivedPullbackAlongIso.derivedPullbackIdIso X.toRingedSpace).app E⟩

end HodgeAtoms.SchemeGRR
