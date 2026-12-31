module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.kflat_flat_terms_left_derivability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.derived_lift_presentations

public section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Functor
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- The derived module pullback represents comparisons specified on
cochain complexes, even after postcomposition by another functor. -/
@[blueprint "HodgeAtoms.Stack.ringedToposCochainLift"]
theorem ringedToposCochainLift
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {E : Type*} [Category* E]
    (U : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S)) ⥤ E)
    (A : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R)) ⥤ E) :
    letI : (modulePullback R S φ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    ∀ β : DerivedCategory.Q ⋙ A ⟶
        ((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙ U,
      ∃ θ : A ⟶ ringedToposTotalLeftPullback R S φ ⋙ U, ∀ X,
        θ.app (DerivedCategory.Q.obj X) ≫
          U.map ((ringedToposPullbackCochainComparison R S φ).app X) = β.app X := by
  let M := SheafOfModules.{w} (ringCatSheaf R)
  let N := SheafOfModules.{w} (ringCatSheaf S)
  let c := ComplexShape.up ℤ
  let F := modulePullback R S φ
  let : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  intro β
  let P : ObjectProperty (HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    fun X => CochainComplex.IsKFlat X.as ∧ ∀ k, _root_.Flat.{w} R (X.as.X k)
  let W := HomotopyCategory.quasiIso M c
  let Φ := LocalizerMorphism.ofEq (W₁ := W.inverseImage P.ι) (W₂ := W) (F := P.ι) rfl
  haveI : Φ.IsLeftDerivabilityStructure := kflatFlatTerms_isLeftDerivabilityStructure R
  let H := F.mapHomotopyCategory c ⋙ DerivedCategory.Qh (C := N)
  haveI : H.HasLeftDerivedFunctor W :=
    (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose_spec.2
  have hH : Φ.Derives H := by
    intro X Y f hf
    have hq : QuasiIso f.hom.out :=
      (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1 (by
        rw [HomotopyCategory.quotient_map_out]
        exact hf)
    have hp := ((modulePullback_preserves_kflat_and_quasi_iso R S φ).choose_spec.1
      _ _ X.property.2 Y.property.2 X.property.1 Y.property.1).2 f.hom.out hq
    dsimp only [Φ, H]
    rw [LocalizerMorphism.ofEq_functor, Functor.comp_map, Functor.comp_map,
      ObjectProperty.ι_map, ← HomotopyCategory.quotient_map_out f.hom]
    exact Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso N c)
      ((HomotopyCategory.quotient N c).map ((F.mapHomologicalComplex c).map f.hom.out))
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hp)
  let q := HomotopyCategory.quotient M c
  haveI : ((whiskeringLeft _ _ E).obj q).Full :=
    CategoryTheory.Quotient.full_whiskeringLeft_functor _ _
  let j : q ⋙ H ≅ F.mapHomologicalComplex c ⋙ DerivedCategory.Q :=
    (associator _ _ _).symm ≪≫
      isoWhiskerRight (F.mapHomotopyCategoryFactors c) DerivedCategory.Qh ≪≫
      associator _ _ _ ≪≫ isoWhiskerLeft _ (DerivedCategory.quotientCompQhIso N)
  obtain ⟨θ, hθ⟩ := leftDerivedLift_on_presentations hH
    (H.totalLeftDerivedCounit DerivedCategory.Qh W) q
    (DerivedCategory.quotientCompQhIso M) j U A β
  refine ⟨θ, fun X => ?_⟩
  rw [ringedToposPullbackCochainComparison_app]
  have h := hθ X
  simp only [j, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, isoWhiskerRight_hom,
    isoWhiskerLeft_hom, whiskerRight_app, whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp] at h
  erw [Category.id_comp] at h
  exact h

end HodgeAtoms.Stack
