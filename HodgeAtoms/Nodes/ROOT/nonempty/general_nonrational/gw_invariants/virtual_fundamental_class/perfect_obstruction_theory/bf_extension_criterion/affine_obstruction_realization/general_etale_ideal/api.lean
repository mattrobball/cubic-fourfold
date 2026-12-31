module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_sections_base_change
public import Mathlib.Algebra.Category.ModuleCat.Ulift
import all HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.etale_affine_reduction

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For `U ≅ Spec R`, lifting an `R`-module by one universe, restricting scalars to the ring of
sections over the identity chart and taking the associated sheaf is naturally isomorphic to the
étale associated module functor. -/
theorem etaleAssociatedModule_terminal_iso_uliftFunctor
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) :
    let φ := ((Scheme.ΓSpecIso R).symm ≪≫ Scheme.Γ.mapIso eU.op).commRingCatIsoToRingEquiv |>.trans
      (schemeEtaleRingEquiv U (𝟙 U)) |>.trans
      (((sheafToPresheaf _ _).mapIso (structureSheafComparison_gen
        (schemeStack U).toSchPseudofunctor)).app
          (op (schemeEtaleObj U (𝟙 U)))).ringCatIsoToRingEquiv
    Nonempty (ModuleCat.uliftFunctor.{u + 1, u} R ⋙ ModuleCat.restrictScalars.{u + 1} φ.symm.toRingHom ⋙
      associatedSheafFunctor (structureSheaf (schemeStack U).toSchPseudofunctor)
        (schemeEtaleObjIdentityIsTerminal U) ≅
      etaleAssociatedModuleFunctor.{u, u} R U eU) := by
  intro φ
  obtain ⟨cmp⟩ := HodgeAtoms.etaleAssociatedModule_terminal_iso R U eU
    (schemeEtaleObjIdentityIsTerminal U)
  have res : Nonempty (ModuleCat.uliftFunctor.{u + 1, u} R ⋙
      etaleAssociatedModuleFunctor.{u, u + 1} R U eU ≅
        etaleAssociatedModuleFunctor.{u, u} R U eU) := by
    have hsm : ∀ J : ModuleCat.{u} R, Small.{u + 1, u} J := fun J => small_max.{u + 1} J
    have hsm' : ∀ J : ModuleCat.{u} R, Small.{u + 1, u + 1} (ULift.{u + 1} J) :=
      fun J => small_self _
    let s : ∀ J : ModuleCat.{u} R, Shrink.{u + 1, u} J ≃ₗ[R] J := fun J =>
      have := hsm J
      Shrink.linearEquiv R J
    let t : ∀ J : ModuleCat.{u} R,
        Shrink.{u + 1, u + 1} (ULift.{u + 1} J) ≃ₗ[R] ULift.{u + 1} J := fun J =>
      have := hsm' J
      Shrink.linearEquiv R (ULift.{u + 1} J)
    let k : ∀ J : ModuleCat.{u} R,
        Shrink.{u + 1} (ULift.{u + 1} J) ≃ₗ[R] Shrink.{u + 1} J := fun J =>
      (t J).trans (ULift.moduleEquiv.trans (s J).symm)
    refine ⟨NatIso.ofComponents (fun J => ?_) (fun {J K} f => ?_)⟩
    · dsimp only [etaleAssociatedModuleFunctor, Functor.comp_obj]
      refine Functor.mapIso _ (Functor.mapIso _ (Functor.mapIso _ (Functor.mapIso _ ?_)))
      exact (k J).toModuleIso
    · dsimp only [etaleAssociatedModuleFunctor, Functor.comp_obj, Functor.comp_map,
        id, Functor.mapIso_hom]
      simp only [← Functor.map_comp]
      refine congrArg _ (congrArg _ (congrArg _ ?_))
      refine ((ModuleCat.extendScalars _).map_comp _ _).symm.trans
        (Eq.trans (congrArg _ ?_) ((ModuleCat.extendScalars _).map_comp _ _))
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      change (s K).symm ((t K) ((t K).symm (ULift.up (f.hom ((t J) x).down)))).down =
        (s K).symm (f.hom ((s J) ((s J).symm ((t J) x).down)))
      simp only [LinearEquiv.apply_symm_apply]
  obtain ⟨res⟩ := res
  exact ⟨Functor.isoWhiskerLeft (ModuleCat.uliftFunctor.{u + 1, u} R) cmp ≪≫ res⟩

end HodgeAtoms.Stack
