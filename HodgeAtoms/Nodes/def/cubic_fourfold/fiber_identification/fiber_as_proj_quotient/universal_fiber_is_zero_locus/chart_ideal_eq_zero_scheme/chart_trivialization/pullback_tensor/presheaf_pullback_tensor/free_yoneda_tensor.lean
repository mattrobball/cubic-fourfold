module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Topology.Sets.Opens

public section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace

universe u

/-- For a presheaf of commutative rings `R` on the opens of `T` and opens `U`, `V`, the tensor
product of the free presheaves of `R`-modules on the Yoneda presheaves of `U` and `V` is
isomorphic to the free presheaf on the Yoneda presheaf of `U ⊓ V`, by an isomorphism sending
`[W ≤ U] ⊗ [W ≤ V]` to `[W ≤ U ⊓ V]` for every open `W ≤ U ⊓ V`. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.free_yoneda_tensor"]
theorem «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.free_yoneda_tensor»
    (T : Type u) [TopologicalSpace T] (R : (Opens T)ᵒᵖ ⥤ CommRingCat.{u}) (U V : Opens T) :
    ∃ e : (PresheafOfModules.free (R ⋙ forget₂ _ RingCat)).obj (yoneda.obj U) ⊗
        (PresheafOfModules.free (R ⋙ forget₂ _ RingCat)).obj (yoneda.obj V) ≅
        (PresheafOfModules.free (R ⋙ forget₂ _ RingCat)).obj (yoneda.obj (U ⊓ V)),
      ∀ (W : Opens T) (h : W ≤ U ⊓ V),
        e.hom.app (op W) (ModuleCat.freeMk (homOfLE (h.trans inf_le_left)) ⊗ₜ
          ModuleCat.freeMk (homOfLE (h.trans inf_le_right))) =
          ModuleCat.freeMk (homOfLE h) := by
  let E : ∀ X : (Opens T)ᵒᵖ, ((X.unop ⟶ U) × (X.unop ⟶ V)) ≃ (X.unop ⟶ U ⊓ V) := fun X =>
    { toFun := fun p => homOfLE (le_inf (leOfHom p.1) (leOfHom p.2))
      invFun := fun f => (homOfLE ((leOfHom f).trans inf_le_left),
        homOfLE ((leOfHom f).trans inf_le_right))
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  refine ⟨PresheafOfModules.isoMk (fun X =>
    ModuleCat.FreeMonoidal.μIso (R.obj X) ((yoneda.obj U).obj X) ((yoneda.obj V).obj X) ≪≫
      (ModuleCat.free _).mapIso (E X).toIso) ?_, ?_⟩
  · intro X Y f
    refine (Iso.cancel_iso_hom_left (Y :=
      ((PresheafOfModules.free (R ⋙ forget₂ _ RingCat)).obj (yoneda.obj U) ⊗
        (PresheafOfModules.free (R ⋙ forget₂ _ RingCat)).obj (yoneda.obj V)).obj X)
      (ModuleCat.FreeMonoidal.μIso (R.obj X) ((yoneda.obj U).obj X) ((yoneda.obj V).obj X)).symm
      _ _).1 ?_
    ext ⟨a, b⟩
    erw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.FreeMonoidal.μIso_inv_freeMk]
    erw [PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul]
    have hm : ∀ (F : (Opens T)ᵒᵖ ⥤ Type u) (x : F.obj X),
        ((PresheafOfModules.free (R ⋙ forget₂ _ RingCat)).obj F).map f (ModuleCat.freeMk x) =
          ModuleCat.freeMk (F.map f x) := fun F x => ModuleCat.freeDesc_apply _ _
    erw [hm, hm, ModuleCat.comp_apply, Iso.trans_hom, ModuleCat.comp_apply,
      ModuleCat.FreeMonoidal.μIso_hom_freeMk_tmul_freeMk,
      ModuleCat.FreeMonoidal.μIso_hom_freeMk_tmul_freeMk, Functor.mapIso_hom, Functor.mapIso_hom,
      ModuleCat.free_map_apply, ModuleCat.free_map_apply, hm]
    congr 1
  · intro W h
    change (ModuleCat.free _).map (E (op W)).toIso.hom
      ((ModuleCat.FreeMonoidal.μIso (R.obj (op W)) _ _).hom (ModuleCat.freeMk _ ⊗ₜ ModuleCat.freeMk _)) = _
    rw [ModuleCat.FreeMonoidal.μIso_hom_freeMk_tmul_freeMk, ModuleCat.free_map_apply]
    rfl
