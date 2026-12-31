module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_cochain_pullback_map
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_augmentation_square_nat
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_cochain_pullback_map.api.singularCochainSheafPullbackMap_eq
@[expose] public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff
open HodgeAtoms.SheafSingular
namespace HodgeAtoms.SheafSingular

/-- Augmentation pullback square: the canonical augmentation `εY` equals the pullback `φA`
followed by `F εZ` followed by the cochain pullback map `p`. -/
@[blueprint "ext_pullback_augmentation_square"]
theorem ext_pullback_augmentation_square {Y' Z' : TopCat.{0}} (g : Y' ⟶ Z')
    [(Opens.map g).IsContinuous (Opens.grothendieckTopology Z') (Opens.grothendieckTopology Y')]
    [RepresentablyFlat (Opens.map g)]
    [PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{0} g)]
    [PreservesFiniteColimits (TopCat.Sheaf.pullback AddCommGrpCat.{0} g)]
    [(TopCat.Sheaf.pullback AddCommGrpCat.{0} g).Additive] :
    let F := TopCat.Sheaf.pullback AddCommGrpCat.{0} g
    let CY := TopCat.Sheaf AddCommGrpCat.{0} Y'
    let CZ := TopCat.Sheaf AddCommGrpCat.{0} Z'
    let SY := (singularCochainSheafComplex ℤ Y').extend ComplexShape.embeddingUpNat
    let SZ := (singularCochainSheafComplex ℤ Z').extend ComplexShape.embeddingUpNat
    let AY := (CochainComplex.singleFunctor CY 0).obj (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ))
    let AZ := (CochainComplex.singleFunctor CZ 0).obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))
    let εY : AY ⟶ SY :=
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
        (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ)) 0 0 rfl).inv ≫
        HomologicalComplex.extendMap (constantsToSingularCochainSheafComplex ℤ Y')
          ComplexShape.embeddingUpNat
    let εZ : AZ ⟶ SZ :=
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
        (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) 0 0 rfl).inv ≫
        HomologicalComplex.extendMap (constantsToSingularCochainSheafComplex ℤ Z')
          ComplexShape.embeddingUpNat
    let e := Adjunction.leftAdjointUniq
      (((constantSheafAdj (Opens.grothendieckTopology Z') AddCommGrpCat.{0} isTerminalTop).comp
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} g)).ofNatIsoRight (Iso.refl _))
      (constantSheafAdj (Opens.grothendieckTopology Y') AddCommGrpCat.{0} isTerminalTop)
    let φA : AY ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ :=
      (CochainComplex.singleFunctor CY 0).map (e.inv.app (AddCommGrpCat.of ℤ)) ≫
        (F.mapCochainComplexSingleFunctor 0).inv.app (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))
    φA ≫ (F.mapHomologicalComplex (ComplexShape.up ℤ)).map εZ ≫
        singularCochainSheafPullbackMap ℤ g = εY := by
  intro F CY CZ SY SZ AY AZ εY εZ e φA
  rw [singularCochainSheafPullbackMap_eq ℤ g]
  rw [← cancel_epi (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
    (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ)) 0 0 rfl).hom]
  dsimp only [εY, εZ]
  dsimp only [φA]
  rw [Functor.map_comp]
  simp only [Category.assoc]
  rw [HomologicalComplex.mapExtendCanonicalIso_naturality_assoc F _ ComplexShape.embeddingUpNat _]
  rw [← HomologicalComplex.extendMap_comp]
  have hTail :
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app
          (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) ≫
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) 0 0 rfl).inv ≫
        (HomologicalComplex.mapExtendCanonicalIso F
            ((CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat Z')).obj
              (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))) ComplexShape.embeddingUpNat).hom ≫
        HomologicalComplex.extendMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
              (constantsToSingularCochainSheafComplex ℤ Z') ≫
            singularCochainRestrictionMate ℤ g) ComplexShape.embeddingUpNat =
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
        (((constantSheaf (Opens.grothendieckTopology Z') AddCommGrpCat) ⋙
          (TopCat.Sheaf.pullback AddCommGrpCat g)).obj (AddCommGrpCat.of ℤ)) 0 0 rfl).inv ≫
        HomologicalComplex.extendMap
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).inv.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))) ComplexShape.embeddingUpNat ≫
        HomologicalComplex.extendMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
              (constantsToSingularCochainSheafComplex ℤ Z') ≫
            singularCochainRestrictionMate ℤ g) ComplexShape.embeddingUpNat := by
    refine HomologicalComplex.from_single_hom_ext (c := ComplexShape.up ℤ) (j := 0) ?_
    dsimp only [F]
    simp only [HomologicalComplex.comp_f]
    simp [HomologicalComplex.extendSingleIso_inv_f, HomologicalComplex.mapExtendCanonicalIso_hom_f,
      HomologicalComplex.extendMap_f, Functor.comp_obj, CochainComplex.single₀,
      TopCat.Sheaf.const, TopCat.Sheaf.constantFunctor]
  have hnat :
      (HomologicalComplex.single CY (ComplexShape.up ℕ) 0).map (e.inv.app (AddCommGrpCat.of ℤ)) ≫
        (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).inv.app
          (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) ≫
        (F.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (constantsToSingularCochainSheafComplex ℤ Z') ≫
        singularCochainRestrictionMate ℤ g =
      constantsToSingularCochainSheafComplex ℤ Y' := by
    exact ext_pullback_augmentation_square_nat ℤ g
  rw [← HomologicalComplex.extendSingleIso_hom_naturality_assoc ComplexShape.embeddingUpNat
    (e.inv.app (AddCommGrpCat.of ℤ)) 0 0 rfl]
  rw [show (F.mapCochainComplexSingleFunctor 0) =
    HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0 from rfl]
  rw [hTail]
  simp only [Iso.hom_inv_id_assoc]
  rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp]
  rw [hnat]

end HodgeAtoms.SheafSingular
