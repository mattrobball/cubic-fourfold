module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.third_unique

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf AlgebraicTopology
open TauCeti.SheafOfModules (ringCatSheaf)
universe w
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
/-- A comparison on cochains for one pair of chosen projections yields
the derived comparison for every pair of third projections. -/
theorem bigJFixed_third_derived
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A P R : Sheaf J CommRingCat.{w}} {B Q S : Sheaf K CommRingCat.{w}}
    (u : A ⟶ P) (v : P ⟶ R) (u' : B ⟶ Q) (v' : Q ⟶ S)
    (g : RingedToposMorphism R S)
    (b : (ringedInverseImage g.geometric).obj P ⟶ Q)
    (hb : (ringedInverseImage g.geometric).map v ≫ g.structureMap = b ≫ v')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(modulePullback R S g).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    {r z : (cotangentTowerRow u v).X₃ ⟶ cotangentCochainComplexOfSheafMap v}
    {r' z' : (cotangentTowerRow u' v').X₃ ⟶ cotangentCochainComplexOfSheafMap v'}
    (hr : IsCotangentTowerComparison u v r) (hr' : IsCotangentTowerComparison u' v' r')
    (hz : IsCotangentTowerComparison u v z) (hz' : IsCotangentTowerComparison u' v' z') :
    let F := modulePullback R S g
    let T := ringedToposTotalLeftPullback R S g
    let N := ringedToposPullbackCochainComparison R S g
    let k := (ringedToposCotangentSimplicialMap_exists v v' g b hb).choose
    let X := cotangentSimplicialModuleOfSheafMap v
    let Y := cotangentSimplicialModuleOfSheafMap v'
    let adj := (modulePullbackDirectImageAdjunction R S g).whiskerRight SimplexCategoryᵒᵖ
    let L := (alternatingFaceMapComplex _).obj X
    let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
      (ComplexShape.embeddingDownNat.extendFunctor _).map
        ((alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X ≫
          (alternatingFaceMapComplex _).map ((adj.homEquiv X Y).symm k))
    ∀ t : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cotangentTowerRow u v).X₃ ⟶
        (cotangentTowerRow u' v').X₃,
      t ≫ r' = (F.mapHomologicalComplex (ComplexShape.up ℤ)).map r ≫ n →
      N.app (cotangentTowerRow u v).X₃ ≫ DerivedCategory.Q.map t ≫ DerivedCategory.Q.map z' =
        T.map (DerivedCategory.Q.map z) ≫ ringedToposCotangentMap v v' g b hb := by
  intro F T N k X Y adj L n t h
  have hn := N.naturality r
  dsimp only [Functor.comp_map] at hn
  have e : ringedToposCotangentMap v v' g b hb =
      N.app (cotangentCochainComplexOfSheafMap v) ≫ DerivedCategory.Q.map n :=
    ringedToposCotangentMap_eq_transferMap v v' g b hb
  rw [bigJFixed_third_unique u v hz hr, bigJFixed_third_unique u' v' hz' hr',
    ← DerivedCategory.Q.map_comp, h, DerivedCategory.Q.map_comp, e,
    ← Category.assoc, ← hn, Category.assoc]

end HodgeAtoms.Stack
