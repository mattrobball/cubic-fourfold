module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.PicardUFD.ProjectiveSpaceSpecialization
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniStalks
public import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

/-- Local descent for the projective-line Picard calculation: for an integral scheme
`X` smooth over a field `K`, a Stacks Picard class on `projectiveSpaceOver 1 X` that is
trivial on the generic fibre (over the stalk at the generic point, the function field)
is trivial over the local ring at any point `x` and hence over the residue field
`κ(x)`. This is the local-descent piece of
`degeneration_blowup_picard_product_step`. -/
@[blueprint "degeneration_blowup_picard_product_local_descent"]
theorem degenerationBlowupPicardProductLocalDescent
    {K : Type u} [Field K] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [Smooth q]
    (L : (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X).Modules)
    (hL : Stacks.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X).presheaf
      (Stacks.AlgebraicGeometry.Scheme.ringCatIsSheaf (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X)) L)
    (hgen : Stacks.SheafOfModules.pullbackPicardHom
      (Stacks.AlgebraicGeometry.projectiveSpaceOverMap 1 (X.fromSpecStalk (genericPoint ↥X)))
      ((Stacks.AlgebraicGeometry.Scheme.picardClass (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X)) L hL) = 0)
    (x : X) :
    Stacks.SheafOfModules.pullbackPicardHom (Stacks.PicardUFD.projectiveSpaceStalkMap 1 x)
        ((Stacks.AlgebraicGeometry.Scheme.picardClass (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X)) L hL) = 0 ∧
      Stacks.SheafOfModules.pullbackPicardHom
        (Stacks.AlgebraicGeometry.projectiveSpaceOverMap 1 (X.fromSpecResidueField x))
        ((Stacks.AlgebraicGeometry.Scheme.picardClass (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X)) L hL) = 0 := by
  have hspec : genericPoint ↥X ⤳ x :=
    (genericPoint_spec ↥X).specializes (Set.mem_univ x)
  have : IsRegularLocalRing ↑(X.presheaf.stalk x) :=
    Stacks.Chow.isRegularLocalRing_stalk_of_smooth q x
  have : IsRegularLocalRing ↑(X.presheaf.stalk (genericPoint ↥X)) :=
    Stacks.Chow.isRegularLocalRing_stalk_of_smooth q _
  have : UniqueFactorizationMonoid ↑(X.presheaf.stalk x) :=
    Stacks.IsRegularLocalRing.uniqueFactorizationMonoid _
  have : UniqueFactorizationMonoid ↑(X.presheaf.stalk (genericPoint ↥X)) :=
    Stacks.IsRegularLocalRing.uniqueFactorizationMonoid _
  have hinj := Stacks.PicardUFD.injective_pullbackPicardHom_projectiveSpaceOverMap_spec 1
    (Spec.map (X.presheaf.stalkSpecializes hspec))
  have key : Stacks.SheafOfModules.pullbackPicardHom
        (Stacks.AlgebraicGeometry.projectiveSpaceOverMap 1 (Spec.map (X.presheaf.stalkSpecializes hspec)))
        (Stacks.SheafOfModules.pullbackPicardHom (Stacks.PicardUFD.projectiveSpaceStalkMap 1 x)
          ((Stacks.AlgebraicGeometry.Scheme.picardClass (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X)) L hL)) = 0 := by
    rw [Stacks.PicardUFD.projectiveSpaceStalkMap,
      ← Stacks.SheafOfModules.pullbackPicardHom_comp_apply, Stacks.AlgebraicGeometry.projectiveSpaceOverMap_comp,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact hgen
  have hx0 : Stacks.SheafOfModules.pullbackPicardHom
        (Stacks.PicardUFD.projectiveSpaceStalkMap 1 x)
        ((Stacks.AlgebraicGeometry.Scheme.picardClass (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X)) L hL) = 0 :=
    hinj (key.trans (map_zero _).symm)
  refine ⟨hx0, ?_⟩
  rw [Stacks.PicardUFD.pullbackPicardHom_projectiveSpaceOverMap_eq_comp_stalk 1
    (X.fromSpecResidueField x) ((Stacks.AlgebraicGeometry.Scheme.picardClass (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X)) L hL)]
  have hpt : X.fromSpecResidueField x (IsLocalRing.closedPoint ↑(X.residueField x)) = x :=
    Scheme.fromSpecResidueField_apply x _
  have hx0' : Stacks.SheafOfModules.pullbackPicardHom
        (Stacks.PicardUFD.projectiveSpaceStalkMap 1
          (X.fromSpecResidueField x (IsLocalRing.closedPoint ↑(X.residueField x))))
        ((Stacks.AlgebraicGeometry.Scheme.picardClass (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X)) L hL) = 0 := by
    rw [hpt]
    exact hx0
  rw [hx0', map_zero]

end HodgeAtoms.BlowupCoefficientRings
