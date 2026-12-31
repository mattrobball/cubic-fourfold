module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainRestriction

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Inverse image of the constant-sheaf augmentation commutes with the counit mate of
HC's singular-cochain restriction map. The right side uses uniqueness of left adjoints
for the canonical identification of the inverse image of a constant sheaf. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.augmentation_pullback_square"]
theorem HodgeAtoms.SheafSingular.augmentation_pullback_square
    (R : Type u) [CommRing R] (X Y : TopCat.{u}) (g : X ⟶ Y) (n : ℕ) :
    (TopCat.Sheaf.pullback AddCommGrpCat.{u} g).map
        ((constantsToSingularCochainSheafComplex R Y ≫
          singularRestrictionSheafComplex R g).f n) ≫
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g).counit.app
        ((singularCochainSheafComplex R X).X n) =
    ((HomologicalComplex.singleMapHomologicalComplex
        (TopCat.Sheaf.pullback AddCommGrpCat.{u} g) (ComplexShape.up ℕ) 0).hom.app
        (TopCat.Sheaf.const Y (AddCommGrpCat.of R))).f n ≫
      ((CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat.{u} X)).map
        ((Adjunction.leftAdjointUniq
          (((constantSheafAdj (Opens.grothendieckTopology Y) AddCommGrpCat.{u}
              isTerminalTop).comp
            (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g)).ofNatIsoRight (Iso.refl _))
          (constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
            isTerminalTop)).hom.app (AddCommGrpCat.of R))).f n ≫
      (constantsToSingularCochainSheafComplex R X).f n := by
  cases n with
  | zero =>
    dsimp [HomologicalComplex.singleMapHomologicalComplex, HomologicalComplex.single,
      CochainComplex.single₀, constantsToSingularCochainSheafComplex,
      CochainComplex.fromSingle₀Equiv]
    simp only [Category.id_comp, Category.comp_id]
    let aY := constantSheafAdj (Opens.grothendieckTopology Y) AddCommGrpCat.{u} isTerminalTop
    let aX := constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u} isTerminalTop
    let a := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g
    let b := (aY.comp a).ofNatIsoRight (Iso.refl _)
    change (TopCat.Sheaf.pullback AddCommGrpCat.{u} g).map
        (constantsToSingularCochainZeroSheaf R Y ≫ singularRestrictionSheaf R g 0) ≫
        a.counit.app (singularCochainSheaf R X 0) =
      (Adjunction.leftAdjointUniq b aX).hom.app (AddCommGrpCat.of R) ≫
        constantsToSingularCochainZeroSheaf R X
    apply (b.homEquiv (AddCommGrpCat.of R) (singularCochainSheaf R X 0)).injective
    conv_rhs =>
      rw [b.homEquiv_naturality_right]
    rw [Adjunction.homEquiv_leftAdjointUniq_hom_app b aX]
    change aY.homEquiv _ _ (a.homEquiv _ _
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} g).map
        (constantsToSingularCochainZeroSheaf R Y ≫ singularRestrictionSheaf R g 0) ≫
        a.counit.app (singularCochainSheaf R X 0))) = _
    have hmate := (a.homEquiv (TopCat.Sheaf.const Y (AddCommGrpCat.of R))
      (singularCochainSheaf R X 0)).apply_symm_apply
        (constantsToSingularCochainZeroSheaf R Y ≫ singularRestrictionSheaf R g 0)
    change a.homEquiv _ _ ((TopCat.Sheaf.pullback AddCommGrpCat.{u} g).map
        (constantsToSingularCochainZeroSheaf R Y ≫ singularRestrictionSheaf R g 0) ≫
        a.counit.app (singularCochainSheaf R X 0)) = _ at hmate
    rw [hmate]
    change (aY.homEquiv _ _ (constantsToSingularCochainZeroSheaf R Y ≫
      singularRestrictionSheaf R g 0)) =
      aX.homEquiv _ _ (constantsToSingularCochainZeroSheaf R X)
    change ((toSheafify (Opens.grothendieckTopology Y)
        (TopCat.Presheaf.const Y (AddCommGrpCat.of R)) ≫
      (constantsToSingularCochainZeroSheaf R Y).hom ≫
      (singularRestrictionSheaf R g 0).hom).app (Opposite.op ⊤)) =
      ((toSheafify (Opens.grothendieckTopology X)
        (TopCat.Presheaf.const X (AddCommGrpCat.of R)) ≫
      (constantsToSingularCochainZeroSheaf R X).hom).app (Opposite.op ⊤))
    rw [← Category.assoc]
    change (((toSheafify (Opens.grothendieckTopology Y) _ ≫
      sheafifyMap (Opens.grothendieckTopology Y) (constantsToSingularCochainZero R Y)) ≫
      (singularRestrictionSheaf R g 0).hom).app (Opposite.op ⊤)) = _
    rw [← toSheafify_naturality, Category.assoc,
      toSheafify_comp_singularRestrictionSheaf]
    change ((constantsToSingularCochainZero R Y ≫
        singularRestrictionPresheaf R g 0).app (Opposite.op ⊤)) =
      ((toSheafify (Opens.grothendieckTopology X) _ ≫
        sheafifyMap (Opens.grothendieckTopology X)
          (constantsToSingularCochainZero R X)).app (Opposite.op ⊤))
    rw [← toSheafify_naturality]
    change (constantsToSingularCochainZero R Y).app (Opposite.op ⊤) ≫
        (singularRestrictionToRawPushforward R g 0).app (Opposite.op ⊤) ≫
        (toSheafify (Opens.grothendieckTopology X)
          (singularCochainPresheaf R X 0)).app (Opposite.op ⊤) =
      (constantsToSingularCochainZero R X).app (Opposite.op ⊤) ≫
        (toSheafify (Opens.grothendieckTopology X)
          (singularCochainPresheaf R X 0)).app (Opposite.op ⊤)
    rw [← Category.assoc]
    congr 1
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro r
    change R at r
    apply LinearMap.ext
    intro c
    change r * (openZeroAugmentation R Y (Opposite.op ⊤)).hom
        (((preimageOpenChainMap R g ⊤).f 0).hom c) =
      r * (openZeroAugmentation R X (Opposite.op ⊤)).hom c
    have haug : (preimageOpenChainMap R g ⊤).f 0 ≫
        openZeroAugmentation R Y (Opposite.op ⊤) =
      openZeroAugmentation R X (Opposite.op ⊤) :=
      simplicialZeroAugmentation_naturality R (TopCat.toSSet.map (preimageOpenToOpen g ⊤))
    exact congrArg (r * ·) (ConcreteCategory.congr_hom haug c)
  | succ n =>
    apply (Functor.map_isZero (TopCat.Sheaf.pullback AddCommGrpCat.{u} g)
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0
        (TopCat.Sheaf.const Y (AddCommGrpCat.of R)) (n + 1) (Nat.succ_ne_zero n))).eq_of_src
