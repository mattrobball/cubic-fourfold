module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.scheme_realization_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory


/-- On opens of the identity chart the additive identifications are the pullbacks
of individual sections. This determines their values on ordinary differentials. -/
theorem identityChart_openSections_equiv_spec (W : Scheme.{u}) (M : W.Modules) (hM : M.IsQuasicoherent) :
    let src := (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))
    let T : W.Opens → InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object) :=
      fun U => (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk U.ι)
    let eSrc : src.object.V ≅ AlgSpace.ofScheme.obj W := src.chart
    ∀ F : SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf src.object.V⟩,
    ∀ h : etaleModuleRealization src.object.V W eSrc.hom M hM = F,
    ∃ φ : ∀ U : W.Opens,
        Γ(M, U) ≃+ F.val.obj (op (T U)),
      (∀ U (s : Γ(M, U)), φ U s = (eqToHom h).val.app (op (T U)) (ULift.up
        ((schemeChartToBase (T U) (HodgeAtoms.Stack.ofPresheafHom eSrc.hom.hom)).pullbackSectionsLE
          M U ⊤ (by rw [identityChart_schemeChartToBase_eq W U]; exact fun x _ => x.2) s))) ∧
      (∀ {U V : W.Opens} (i : U ⟶ V) (fT : T U ⟶ T V) (s : Γ(M, V)),
        F.val.map fT.op (φ V s) =
          φ U (M.presheaf.map i.op s)) ∧
      (∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(M, U)),
        let a : (chartRealizationStructureRingPresheaf
            (ofAlgSpace src.object.V).toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat).obj (op (T U)) :=
          (representedGlobalSectionsEvaluation U.toScheme).symm
            (W.restrictFunctorΓ.inv.app (op U) r)
        φ U (r • s) = a • φ U s) := by
  intro src T eSrc F h
  subst F
  obtain ⟨openEquiv, hopenEquiv_apply, hopenEquiv_add⟩ := identityChart_openEquiv_exists W M
  let φ (U : W.Opens) :
      Γ(M, U) ≃+ (etaleModuleRealization src.object.V W eSrc.hom M hM).val.obj (op (T U)) :=
    { toFun := fun s => ULift.up (openEquiv U s)
      invFun := fun z => (openEquiv U).symm z.down
      left_inv := fun s => (openEquiv U).symm_apply_apply s
      right_inv := fun z => ULift.ext ((openEquiv U).apply_symm_apply z.down)
      map_add' := fun s₁ s₂ => ULift.ext (hopenEquiv_add U s₁ s₂) }
  have hφ (U : W.Opens) (s : Γ(M, U)) : φ U s = ULift.up (openEquiv U s) := rfl
  clear_value φ
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro U s
    rw [hφ, hopenEquiv_apply]
    rfl
  · exact identityChart_openEquiv_natural W M hM src.object.V eSrc.hom T
      (fun U => by rw [identityChart_schemeChartToBase_eq W U]; exact fun x _ => x.2)
      openEquiv hopenEquiv_apply φ hφ
  · intro U r s a
    as_aux_lemma =>
    rw [hφ, hφ]
    have htopU : (⊤ : (T U).U.Opens) ≤
        (schemeChartToBase (T U) (HodgeAtoms.Stack.ofPresheafHom eSrc.hom.hom)) ⁻¹ᵁ U := by
      rw [identityChart_schemeChartToBase_eq W U]; exact fun x _ => x.2
    have ha_eval : representedGlobalSectionsEvaluation (T U).U
        (globalFunctionsMap (T U).chart.inv.hom a) =
        (eqToHom (schemeEtaleComparisonFunctor_obj_U W (Scheme.Etale.mk U.ι))).appTop.hom
          (W.restrictFunctorΓ.inv.app (op U) r) := by
      have hid : globalFunctionsMap (T U).chart.inv.hom a = a :=
        HodgeAtoms.Stack.globalFunctionsMap_id_apply a
      rw [hid]
      exact (representedGlobalSectionsEvaluation U.toScheme).apply_symm_apply _
    exact identityChart_openEquiv_smul W M hM src.object.V eSrc.hom U (T U)
      (schemeEtaleComparisonFunctor_obj_U W (Scheme.Etale.mk U.ι))
      ((identityChart_schemeChartToBase_eq W U).trans (Category.id_comp _).symm)
      r s a ha_eval htopU (openEquiv U (r • s)) (openEquiv U s)
      (hopenEquiv_apply U (r • s)) (hopenEquiv_apply U s)

end HodgeAtoms.Stack
