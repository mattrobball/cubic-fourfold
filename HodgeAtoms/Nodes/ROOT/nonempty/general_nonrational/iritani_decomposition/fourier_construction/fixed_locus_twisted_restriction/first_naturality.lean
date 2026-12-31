module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.first_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp.api
public section
namespace HodgeAtoms.Stack
open CategoryTheory Opposite CategoryTheory.Sheaf AlgebraicTopology
open TauCeti.SheafOfModules (ringCatSheaf)
variable {C D E : Type 1} [SmallCategory C] [SmallCategory D] [SmallCategory E]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [H.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasWeakSheafify H AddCommGrpCat.{1}] [H.WEqualsLocallyBijective AddCommGrpCat.{1}]
  {B : Sheaf J CommRingCat.{1}} {R : Sheaf K CommRingCat.{1}} {R' : Sheaf H CommRingCat.{1}}
open RingedToposMorphism

/-- Naturality of the first cotangent map for a change of chart.
The pullback comparison uses the prescribed isomorphism of the triangle. -/
theorem bigJFixed_first_naturality_explicit {V : Type 1} [SmallCategory V]
    {I : GrothendieckTopology V} {A : Sheaf I CommRingCat.{1}}
    (t : RingedToposMorphism A B) (d : RingedToposMorphism B R)
    (p : RingedToposMorphism R R') (f : RingedToposMorphism B R')
    (e : RingedToposMorphism.Iso f (d.comp p))
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf B))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R'))] :
    let c := inverseImageCompositionComparison t.geometric d.geometric
    let c' := inverseImageCompositionComparison t.geometric f.geometric
    let κ := ringedToposCotangentMap t.structureMap (t.comp d).structureMap d (c.inv.app A)
      (by exact (CategoryTheory.Iso.inv_hom_id_app_assoc c A _).symm)
    let κ' := ringedToposCotangentMap t.structureMap (t.comp f).structureMap f (c'.inv.app A)
      (by exact (CategoryTheory.Iso.inv_hom_id_app_assoc c' A _).symm)
    let T := ringedToposTotalLeftPullback R R' p
    let j := ringedToposPastedPullbackComp d p f e
    let δ := (RingedToposMorphism.associator t d p).trans
      (ringedToposIsoSymm ((RingedToposMorphism.leftUnitor (t.comp f)).trans
        (ringedToposCompWhiskerSecondIso t e)))
    T.map κ ≫ ringedToposCotangentBaseChange (t.comp d) (t.comp f) (RingedToposMorphism.id A) p δ =
        j.hom.app (ringedToposCotangentComplex t) ≫ κ' := by
  intro c c' κ κ' T j δ
  have hδ := bigJFixed_first_square_explicit t d p f e
  have hd : (ringedInverseImage d.geometric).map t.structureMap ≫ d.structureMap =
      c.inv.app A ≫ (t.comp d).structureMap := by exact (CategoryTheory.Iso.inv_hom_id_app_assoc c A _).symm
  have hf : (ringedInverseImage f.geometric).map t.structureMap ≫ f.structureMap =
      c'.inv.app A ≫ (t.comp f).structureMap := by exact (CategoryTheory.Iso.inv_hom_id_app_assoc c' A _).symm
  have hp := (squareBaseRingMap (t.comp d) (t.comp f) (RingedToposMorphism.id A) p δ).2
  have h := ringedToposCotangentMap_paste (σP := e) (ψ := t.structureMap)
    (ψm := (t.comp d).structureMap) (ψ' := (t.comp f).structureMap) hδ hd hp hf
  rw [ringedToposCotangentBaseChange_def]
  exact ((j.app (ringedToposCotangentComplex t)).eq_inv_comp.mp h).symm

/-- Naturality of the first cotangent map for a change of chart.
The pullback comparison uses the prescribed isomorphism of the triangle. -/
theorem bigJFixed_first_naturality {V : Type 1} [SmallCategory V]
    {I : GrothendieckTopology V} {A : Sheaf I CommRingCat.{1}}
    (t : RingedToposMorphism A B) (d : RingedToposMorphism B R)
    (p : RingedToposMorphism R R') (f : RingedToposMorphism B R')
    (e : RingedToposMorphism.Iso f (d.comp p))
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf B))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R'))] :
    let c := inverseImageCompositionComparison t.geometric d.geometric
    let c' := inverseImageCompositionComparison t.geometric f.geometric
    let κ := ringedToposCotangentMap t.structureMap (t.comp d).structureMap d (c.inv.app A)
      (by exact (CategoryTheory.Iso.inv_hom_id_app_assoc c A _).symm)
    let κ' := ringedToposCotangentMap t.structureMap (t.comp f).structureMap f (c'.inv.app A)
      (by exact (CategoryTheory.Iso.inv_hom_id_app_assoc c' A _).symm)
    let T := ringedToposTotalLeftPullback R R' p
    let j := ringedToposPastedPullbackComp d p f e
    ∃ δ : RingedToposMorphism.Iso ((t.comp d).comp p) ((RingedToposMorphism.id A).comp (t.comp f)),
      T.map κ ≫ ringedToposCotangentBaseChange (t.comp d) (t.comp f) (RingedToposMorphism.id A) p δ =
        j.hom.app (ringedToposCotangentComplex t) ≫ κ' := by
  intro c c' κ κ' T j
  exact ⟨_, bigJFixed_first_naturality_explicit t d p f e⟩

end HodgeAtoms.Stack
