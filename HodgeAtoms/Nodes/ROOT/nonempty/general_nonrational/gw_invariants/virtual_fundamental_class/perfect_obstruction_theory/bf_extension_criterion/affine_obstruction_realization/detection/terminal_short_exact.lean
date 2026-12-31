module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_sections_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_affine_restrictions
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- The evaluated short complex of coefficient sheaves on the identity chart of an affine
scheme identified with `Spec R` has injective first map, surjective second map and exact
composition. -/
theorem affineObstruction_terminal_shortExact
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) [IsAffine U]
    (E : ShortComplex (ModuleCat.{u} R)) (hE : E.ShortExact) :
    letI := etaleAssociatedModuleFunctor_preservesZeroMorphisms.{u,u} R U eU
    let M := (E.map (etaleAssociatedModuleFunctor.{u,u} R U eU)).map
      (SheafOfModules.restrictScalars (structureSheafComparison (schemeStack U)).hom)
    Function.Injective (M.f.val.app (op (schemeEtaleObj U (𝟙 U)))) ∧
      Function.Surjective (M.g.val.app (op (schemeEtaleObj U (𝟙 U)))) ∧
      Function.Exact (M.f.val.app (op (schemeEtaleObj U (𝟙 U))))
        (M.g.val.app (op (schemeEtaleObj U (𝟙 U)))) := by
  classical
  letI := etaleAssociatedModuleFunctor_preservesZeroMorphisms.{u,u} R U eU
  let F := etaleAssociatedModuleFunctor.{u,u} R U eU
  let α := (structureSheafComparison (schemeStack U)).hom
  let A := SheafOfModules.restrictScalars α
  let M := (E.map F).map A
  change Function.Injective ((A.map (F.map E.f)).val.app (op (schemeEtaleObj U (𝟙 U)))) ∧
    Function.Surjective ((A.map (F.map E.g)).val.app (op (schemeEtaleObj U (𝟙 U)))) ∧
    Function.Exact ((A.map (F.map E.f)).val.app (op (schemeEtaleObj U (𝟙 U))))
      ((A.map (F.map E.g)).val.app (op (schemeEtaleObj U (𝟙 U))))
  let I0 := schemeEtaleObj U (𝟙 U)
  let X := (schemeStack U).toSchPseudofunctor
  let S := structureSheaf X
  let hT := schemeEtaleObjIdentityIsTerminal U
  let ev := SheafOfModules.evaluation S (op I0)
  let adj := associatedSheafAdjunction S hT
  haveI hunit : IsIso adj.unit :=
    associatedSheafUnitIsIsoStructureSheaf (T := U) inferInstance
  let φ := (((Scheme.ΓSpecIso R).symm ≪≫ Scheme.Γ.mapIso eU.op).commRingCatIsoToRingEquiv).trans
    (schemeEtaleRingEquiv U (𝟙 U)) |>.trans
    (((sheafToPresheaf _ _).mapIso (structureSheafComparison_gen
      (schemeStack U).toSchPseudofunctor)).app (op I0)).ringCatIsoToRingEquiv
  let P : ModuleCat.{u} R ⥤ ModuleCat.{u + 1} (S.obj.obj (op I0)) :=
    ModuleCat.uliftFunctor.{u + 1, u} R ⋙
      ModuleCat.restrictScalars.{u + 1} φ.symm.toRingHom
  let F₁ := P ⋙ associatedSheafFunctor S hT
  obtain ⟨θ₀⟩ := etaleAssociatedModule_terminal_iso_uliftFunctor R U eU
  let θ : F₁ ≅ F := θ₀
  let a (N : ModuleCat.{u} R) : P.obj N ≅ ev.obj (F.obj N) :=
    asIso (adj.unit.app (P.obj N)) ≪≫ ev.mapIso (θ.app N)
  have a_nat : ∀ {N N' : ModuleCat.{u} R} (f : N ⟶ N'),
      (a N).hom ≫ ev.map (F.map f) = (P.map f) ≫ (a N').hom := by
    intro N N' f
    calc
      (a N).hom ≫ ev.map (F.map f)
          = adj.unit.app (P.obj N) ≫ ev.map ((θ.app N).hom ≫ F.map f) := by
              simp only [a, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Category.assoc,
                ← Functor.map_comp]
      _ = adj.unit.app (P.obj N) ≫ ev.map (F₁.map f ≫ (θ.app N').hom) := by
              exact congrArg (fun t => adj.unit.app (P.obj N) ≫ ev.map t)
                (θ.hom.naturality f).symm
      _ = adj.unit.app (P.obj N) ≫ ev.map (F₁.map f) ≫ ev.map ((θ.app N').hom) := by
              rw [Functor.map_comp]
      _ = (P.map f) ≫ adj.unit.app (P.obj N') ≫ ev.map ((θ.app N').hom) := by
              have hu : adj.unit.app (P.obj N) ≫ ev.map (F₁.map f) =
                  (P.map f) ≫ adj.unit.app (P.obj N') := by
                simpa only [F₁, ev, Functor.id_obj, Functor.id_map, Functor.comp_obj,
                  Functor.comp_map] using (adj.unit.naturality (P.map f)).symm
              rw [← Category.assoc, hu, Category.assoc]
      _ = (P.map f) ≫ (a N').hom := by
              simp only [a, Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
  let w (N : ModuleCat.{u} R) : N ≃+ (A.obj (F.obj N)).val.obj (op I0) :=
    let l : P.obj N ≃ₗ[S.obj.obj (op I0)] ev.obj (F.obj N) :=
      LinearEquiv.ofBijective (a N).hom.hom
        (ConcreteCategory.bijective_of_isIso (a N).hom)
    ((AddEquiv.ulift : ULift.{u + 1} N ≃+ N).symm).trans l.toAddEquiv
  have w_nat : ∀ {N N' : ModuleCat.{u} R} (f : N ⟶ N') (x : N),
      (A.map (F.map f)).val.app (op I0) (w N x) = w N' (f.hom x) := by
    intro N N' f x
    have h := congrArg (fun m : P.obj N ⟶ ev.obj (F.obj N') =>
      m.hom (ULift.up x)) (a_nat f)
    have hAapp : ((A.map (F.map f)).val.app (op I0)).hom ((a N).hom.hom (ULift.up x)) =
        (ev.map (F.map f)).hom ((a N).hom.hom (ULift.up x)) := by
      change ((SheafOfModules.restrictScalars α).map (F.map f)).val.app (op I0)
          ((a N).hom.hom (ULift.up x)) =
        (ev.map (F.map f)) ((a N).hom.hom (ULift.up x))
      rw [SheafOfModules.restrictScalars_map_val, PresheafOfModules.restrictScalars_map_app]
      rfl
    have hP : ((P.map f).hom) (ULift.up x) = ULift.up (f.hom x) := by
      change ((ModuleCat.uliftFunctor.{u + 1, u} R).map f) (ULift.up x) =
        ULift.up (f.hom x)
      rfl
    have h' : (ev.map (F.map f)) ((a N).hom.hom (ULift.up x)) =
        (a N').hom.hom (ULift.up (f.hom x)) := by
      have h := congrArg (fun m : P.obj N ⟶ ev.obj (F.obj N') =>
        m.hom (ULift.up x)) (a_nat f)
      simp only [ModuleCat.hom_comp] at h
      change (ev.map (F.map f)).hom ((a N).hom.hom (ULift.up x)) =
        (a N').hom.hom ((P.map f).hom (ULift.up x)) at h
      rwa [hP] at h
    have hwN : w N x = (a N).hom.hom (ULift.up x) := rfl
    have hwN' : w N' (f.hom x) = (a N').hom.hom (ULift.up (f.hom x)) := rfl
    rw [hwN, hwN', hAapp]
    exact h'
  have hf := hE.moduleCat_injective_f
  have hg := hE.moduleCat_surjective_g
  have hex := (CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    (S := E)).mp hE.exact
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨a0, rfl⟩ := (w E.X₁).surjective x
    obtain ⟨b0, rfl⟩ := (w E.X₁).surjective y
    have h : w E.X₂ (E.f.hom a0) = w E.X₂ (E.f.hom b0) := by
      rw [← w_nat E.f a0, ← w_nat E.f b0]
      exact hxy
    exact congrArg (w E.X₁) (hf ((w E.X₂).injective h))
  · intro y
    obtain ⟨c, rfl⟩ := (w E.X₃).surjective y
    obtain ⟨b0, hb0⟩ := hg c
    refine ⟨w E.X₂ b0, ?_⟩
    rw [w_nat E.g b0, hb0]
  · intro y
    obtain ⟨c, rfl⟩ := (w E.X₂).surjective y
    have hg0 : (A.map (F.map E.g)).val.app (op I0) (w E.X₂ c) = 0 ↔ E.g c = 0 := by
      constructor
      · intro h
        apply (w E.X₃).injective
        rw [← w_nat E.g c, h, (w E.X₃).map_zero]
      · intro h
        rw [w_nat E.g c, h, (w E.X₃).map_zero]
    have hr : w E.X₂ c ∈ Set.range ((A.map (F.map E.f)).val.app (op I0)) ↔
        c ∈ Set.range E.f := by
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨a0, rfl⟩ := (w E.X₁).surjective x
        refine ⟨a0, (w E.X₂).injective ?_⟩
        exact (w_nat E.f a0).symm.trans hx
      · rintro ⟨a0, rfl⟩
        exact ⟨w E.X₁ a0, w_nat E.f a0⟩
    rw [hg0, hr]
    exact hex c

end HodgeAtoms.Stack
