module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.normal_chart_etale_module_preserves_monomorphisms
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.zariski_etale_module_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false

/-- Transport of a finite locally free resolution from the Zariski site of a scheme
to the small étale site of its scheme stack. -/
@[blueprint "etale_resolution_transport"]
theorem normalChartEtaleModule_transportResolution {X : Scheme.{0}} {V A B : X.Modules}
    {f : V ⟶ A} {g : A ⟶ B} (w : f ≫ g = 0)
    (hse : (ShortComplex.mk f g w).ShortExact)
    (hV : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf V)
    (hA : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf A)
    (hB : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf B)
    (genA : A.GeneratingSections) (hgenA : genA.IsFiniteType)
    (genB : B.GeneratingSections) (hgenB : genB.IsFiniteType) :
    ∃ S : ShortComplex (DifferentialStackModules (schemeStack X)),
      S.X₁ = (normalChartEtaleModule X).obj V ∧
      S.X₂ = (normalChartEtaleModule X).obj A ∧
      S.X₃ = (normalChartEtaleModule X).obj B ∧ S.ShortExact ∧
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)) S.X₁ ∧
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)) S.X₂ ∧
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)) S.X₃ ∧
      ∃ (genA' : S.X₂.GeneratingSections) (genB' : S.X₃.GeneratingSections),
        genA'.IsFiniteType ∧ genB'.IsFiniteType := by
  let FEt := normalChartEtaleModule X
  have : (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift X).Additive :=
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_exact X).1
  have : Limits.PreservesFiniteLimits (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift X) :=
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_exact X).2.1
  have : Limits.PreservesFiniteColimits (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift X) :=
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_exact X).2.2
  have : Limits.PreservesFiniteColimits
      (Sheaf.modulePullback.{1} _ _
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)) := by
    have := Adjunction.leftAdjoint_preservesColimits
      (modulePullbackDirectImageAdjunction _ _
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X))
    infer_instance
  have : (Sheaf.modulePullback.{1} _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)).Additive := by
    have : (Sheaf.modulePullback.{1} _ _
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)).PreservesZeroMorphisms :=
      Functor.preservesZeroMorphisms_of_preserves_initial_object
    have := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts
      (Sheaf.modulePullback.{1} _ _
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X))
    exact Functor.additive_of_preservesBinaryBiproducts _
  have : FEt.Additive :=
    inferInstanceAs ((normalChartEtaleModule X).Additive)
  have : Limits.PreservesFiniteColimits FEt :=
    inferInstanceAs (Limits.PreservesFiniteColimits (normalChartEtaleModule X))
  let Sres : ShortComplex (DifferentialStackModules (schemeStack X)) :=
    ShortComplex.mk (FEt.map f) (FEt.map g)
      (by simp [← CategoryTheory.Functor.map_comp, w])
  have hSres : Sres.ShortExact := by
    have : FEt.PreservesMonomorphisms := normalChartEtaleModule_preservesMonomorphisms X
    have : FEt.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels FEt
    have : Limits.PreservesFiniteLimits FEt :=
      Functor.preservesFiniteLimits_of_preservesHomology FEt
    exact hse.map_of_exact FEt
  have hVres : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)) Sres.X₁ :=
    HodgeAtoms.SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree X
      ⟨V, hV⟩
  have hAres : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)) Sres.X₂ :=
    HodgeAtoms.SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree X
      ⟨A, hA⟩
  have hBres : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)) Sres.X₃ :=
    HodgeAtoms.SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree X
      ⟨B, hB⟩
  have : (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift X).Monoidal :=
    (HodgeAtoms.nativeZariskiModuleLift_monoidal_exists X).choose
  have : (Sheaf.modulePullback.{1} _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)).Monoidal :=
    Sheaf.modulePullbackMonoidal _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)
  have hunit : SheafOfModules.unit
        (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)) ≅
      FEt.obj (SheafOfModules.unit X.ringCatSheaf) :=
    CategoryTheory.Functor.Monoidal.εIso FEt
  have : Finite genA.I := hgenA.finite
  have : Finite genB.I := hgenB.finite
  let eFreeA : (SheafOfModules.free
        (R := ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))
        (ULift genA.I)) ≅
      FEt.obj (SheafOfModules.free (R := X.ringCatSheaf) genA.I) :=
    Limits.Sigma.mapIso (fun _ => hunit) ≪≫
      (Limits.PreservesCoproduct.iso FEt
        (fun _ => SheafOfModules.unit X.ringCatSheaf)).symm ≪≫
      FEt.mapIso (Limits.Sigma.whiskerEquiv Equiv.ulift
        (fun _ => Iso.refl (SheafOfModules.unit X.ringCatSheaf)))
  let sA : ULift genA.I → Sres.X₂.sections := fun i =>
    (SheafOfModules.unitHomEquiv _)
      (hunit.hom ≫ FEt.map ((SheafOfModules.unitHomEquiv _).symm (genA.s i.down)))
  have hπA : Sres.X₂.freeHomEquiv.symm sA = eFreeA.hom ≫ FEt.map genA.π := by
    apply Equiv.injective Sres.X₂.freeHomEquiv
    funext i
    apply Equiv.injective (SheafOfModules.unitHomEquiv Sres.X₂).symm
    simp only [sA, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    rw [SheafOfModules.freeHomEquiv_comp_apply, SheafOfModules.freeHomEquiv_apply eFreeA.hom i,
      ← SheafOfModules.sectionsMap_comp, ← SheafOfModules.unitHomEquiv_symm_comp,
      SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply, CategoryTheory.Category.comp_id]
    simp only [SheafOfModules.ιFree, eFreeA, CategoryTheory.Category.assoc,
      CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom]
    rw [Limits.Sigma.ι_mapIso_hom_assoc, Limits.PreservesCoproduct.iso_inv,
      Limits.ι_comp_sigmaComparison_assoc, CategoryTheory.Functor.mapIso_hom,
      Limits.Sigma.whiskerEquiv_hom]
    simp only [← CategoryTheory.Functor.map_comp, CategoryTheory.Category.assoc,
      Limits.Sigma.ι_comp_map'_assoc, Equiv.ulift_apply, CategoryTheory.Iso.refl_hom,
      CategoryTheory.Iso.refl_inv,
      CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
    rw [show Limits.Sigma.ι (fun _ : genA.I => SheafOfModules.unit X.ringCatSheaf)
        i.down ≫ genA.π =
        (SheafOfModules.unitHomEquiv _).symm (genA.s i.down) from by
      have h := (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply genA.π i.down).symm
      simpa only [SheafOfModules.ιFree, SheafOfModules.GeneratingSections.π, Equiv.apply_symm_apply] using h]
  obtain ⟨genA, hgenA⟩ : ∃ G : Sres.X₂.GeneratingSections, G.IsFiniteType :=
    ⟨⟨ULift genA.I, sA, by
      have : Epi (FEt.map genA.π) := by
        have := genA.epi
        infer_instance
      rw [hπA]; infer_instance⟩, by
      refine ⟨?_⟩
      exact Finite.of_equiv _ Equiv.ulift.symm⟩
  let eFreeB : (SheafOfModules.free
        (R := ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))
        (ULift genB.I)) ≅
      FEt.obj (SheafOfModules.free (R := X.ringCatSheaf) genB.I) :=
    Limits.Sigma.mapIso (fun _ => hunit) ≪≫
      (Limits.PreservesCoproduct.iso FEt
        (fun _ => SheafOfModules.unit X.ringCatSheaf)).symm ≪≫
      FEt.mapIso (Limits.Sigma.whiskerEquiv Equiv.ulift
        (fun _ => Iso.refl (SheafOfModules.unit X.ringCatSheaf)))
  let sB : ULift genB.I → Sres.X₃.sections := fun i =>
    (SheafOfModules.unitHomEquiv _)
      (hunit.hom ≫ FEt.map ((SheafOfModules.unitHomEquiv _).symm (genB.s i.down)))
  have hπB : Sres.X₃.freeHomEquiv.symm sB = eFreeB.hom ≫ FEt.map genB.π := by
    apply Equiv.injective Sres.X₃.freeHomEquiv
    funext i
    apply Equiv.injective (SheafOfModules.unitHomEquiv Sres.X₃).symm
    simp only [sB, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    rw [SheafOfModules.freeHomEquiv_comp_apply, SheafOfModules.freeHomEquiv_apply eFreeB.hom i,
      ← SheafOfModules.sectionsMap_comp, ← SheafOfModules.unitHomEquiv_symm_comp,
      SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply, CategoryTheory.Category.comp_id]
    simp only [SheafOfModules.ιFree, eFreeB, CategoryTheory.Category.assoc,
      CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom]
    rw [Limits.Sigma.ι_mapIso_hom_assoc, Limits.PreservesCoproduct.iso_inv,
      Limits.ι_comp_sigmaComparison_assoc, CategoryTheory.Functor.mapIso_hom,
      Limits.Sigma.whiskerEquiv_hom]
    simp only [← CategoryTheory.Functor.map_comp, CategoryTheory.Category.assoc,
      Limits.Sigma.ι_comp_map'_assoc, Equiv.ulift_apply, CategoryTheory.Iso.refl_hom,
      CategoryTheory.Iso.refl_inv,
      CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
    rw [show Limits.Sigma.ι (fun _ : genB.I => SheafOfModules.unit X.ringCatSheaf)
        i.down ≫ genB.π =
        (SheafOfModules.unitHomEquiv _).symm (genB.s i.down) from by
      have h := (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply genB.π i.down).symm
      simpa only [SheafOfModules.ιFree, SheafOfModules.GeneratingSections.π, Equiv.apply_symm_apply] using h]
  obtain ⟨genB, hgenB⟩ : ∃ G : Sres.X₃.GeneratingSections, G.IsFiniteType :=
    ⟨⟨ULift genB.I, sB, by
      have : Epi (FEt.map genB.π) := by
        have := genB.epi
        infer_instance
      rw [hπB]; infer_instance⟩, by
      refine ⟨?_⟩
      exact Finite.of_equiv _ Equiv.ulift.symm⟩
  exact ⟨Sres, rfl, rfl, rfl, hSres, hVres, hAres, hBres, genA, genB, hgenA, hgenB⟩

end HodgeAtoms.Stack
