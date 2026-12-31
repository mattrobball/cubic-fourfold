module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.transferComposition.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map
public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B C : Sheaf J CommRingCat.{w}}
  (α : A ⟶ B) (β : B ⟶ C)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))]

set_option backward.isDefEq.respectTransparency false in
/-- The map for a composite of sheaf maps is the transfer over its second map. -/
theorem ringedCotangentCompositionChainMap_transfer :
    let i := ringedToposMorphismOfRingMap β
    let u := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A
    ∀ (h : (ringedInverseImage i.geometric).map α ≫ i.structureMap = u ≫ (α ≫ β)),
    ringedCotangentCompositionChainMap α β = cotangentTransferComplexMap α (α ≫ β) i u h := by
  intro i u h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- For a square of two composable ring maps, the transfers over the two
sides commute with the composition maps on cochains. -/
theorem ringedCotangentCompositionChainMap_square
    {D' : Type w} [SmallCategory D'] {J' : GrothendieckTopology D'}
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A' B' C' : Sheaf J' CommRingCat.{w}} (α' : A' ⟶ B') (β' : B' ⟶ C')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C'))]
    (f : RingedToposMorphism B B') (g : RingedToposMorphism C C') (p : RingedToposMorphism B C')
    (a : (ringedInverseImage f.geometric).obj A ⟶ A')
    (b : (ringedInverseImage g.geometric).obj A ⟶ A')
    (c : (ringedInverseImage p.geometric).obj A ⟶ A')
    (ha : (ringedInverseImage f.geometric).map α ≫ f.structureMap = a ≫ α')
    (hb : (ringedInverseImage g.geometric).map (α ≫ β) ≫ g.structureMap = b ≫ (α' ≫ β'))
    (hc : (ringedInverseImage p.geometric).map α ≫ p.structureMap = c ≫ (α' ≫ β')) :
    let i := ringedToposMorphismOfRingMap β
    let j := ringedToposMorphismOfRingMap β'
    let u := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A
    let v := (RingedToposMorphism.inverseImageIdentityComparison J').hom.app A'
    ∀ (_hi : (ringedInverseImage i.geometric).map α ≫ i.structureMap = u ≫ (α ≫ β))
      (_hj : (ringedInverseImage j.geometric).map α' ≫ j.structureMap = v ≫ (α' ≫ β'))
      (σ : RingedToposMorphism.Iso p (i.comp g)) (τ : RingedToposMorphism.Iso p (f.comp j)),
    c = (RingedToposMorphism.inverseImageTwoMorphismComparison σ.toGeometricIso).hom.app A ≫
      (RingedToposMorphism.inverseImageCompositionComparison i.geometric g.geometric).hom.app A ≫
      (ringedInverseImage g.geometric).map u ≫ b →
    c = (RingedToposMorphism.inverseImageTwoMorphismComparison τ.toGeometricIso).hom.app A ≫
      (RingedToposMorphism.inverseImageCompositionComparison f.geometric j.geometric).hom.app A ≫
      (ringedInverseImage j.geometric).map a ≫ v →
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C i).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B' C' j).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B B' f).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso C C' g).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C' p).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C' (i.comp g)).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C' (f.comp j)).choose
    let L := cotangentCochainComplexOfSheafMap α
    let r := Functor.mapHomologicalComplexCompIso
      ((modulePullbackTwoIso σ).trans (modulePullbackCompIso i g)).symm (ComplexShape.up ℤ)
    let t := Functor.mapHomologicalComplexCompIso
      ((modulePullbackTwoIso τ).trans (modulePullbackCompIso f j)).symm (ComplexShape.up ℤ)
    ((modulePullback C C' g).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (ringedCotangentCompositionChainMap α β) ≫ cotangentTransferComplexMap _ _ g b hb =
      (r.hom.app L ≫ t.inv.app L ≫
        ((modulePullback B' C' j).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (cotangentTransferComplexMap _ _ f a ha)) ≫ ringedCotangentCompositionChainMap α' β' := by
  intro i j u v hi hj σ τ hσ hτ
  let := (modulePullback_preserves_kflat_and_quasi_iso B C i).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso B' C' j).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso B B' f).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso C C' g).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso B C' p).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso B C' (i.comp g)).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso B C' (f.comp j)).choose
  intro L r t
  rw [ringedCotangentCompositionChainMap_transfer α β hi,
    ringedCotangentCompositionChainMap_transfer α' β' hj, Category.assoc, Category.assoc,
    cotangentTransferComplexMap_comp hσ hi hb hc, cotangentTransferComplexMap_comp hτ ha hj hc,
    Iso.inv_hom_id_app_assoc]
end HodgeAtoms.Stack
