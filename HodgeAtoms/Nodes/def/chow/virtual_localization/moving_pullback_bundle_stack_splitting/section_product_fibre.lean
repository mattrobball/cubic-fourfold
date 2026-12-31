module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_snd
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules
import Mathlib.Algebra.Category.ModuleCat.Sheaf

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

/-- For a pair of Cartesian finite locally free modules `M`, `N` on a stack `Z`, the sections of
their direct sum `M ⊞ N` at any test object `y` of the big site of `Z` are the product of the
sections of `M` and of `N` at `y`. The forward map is the pair of projections
`stackFiniteLocallyFree_biprod_fst` and `stackFiniteLocallyFree_biprod_snd`, the inverse is given
by the splitting inclusions, and the equivalence is natural in `y` (hence in the underlying test
scheme). -/
theorem stackFiniteLocallyFree_biprod_sections_equiv
    {Z : StackInGroupoids.{u}} (M N : StackFiniteLocallyFreeModule Z) :
    ∃ e : ∀ y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ,
        (stackFiniteLocallyFree_biprod M N).carrier.val.obj y ≃
          M.carrier.val.obj y × N.carrier.val.obj y,
      (∀ (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ)
        (w : (stackFiniteLocallyFree_biprod M N).carrier.val.obj y),
        (e y w).1 = (stackFiniteLocallyFree_biprod_fst M N).val.app y w) ∧
      (∀ (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ)
        (w : (stackFiniteLocallyFree_biprod M N).carrier.val.obj y),
        (e y w).2 = (stackFiniteLocallyFree_biprod_snd M N).val.app y w) ∧
      (∀ {y y' : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ} (f : y ⟶ y')
        (w : (stackFiniteLocallyFree_biprod M N).carrier.val.obj y),
        e y' ((stackFiniteLocallyFree_biprod M N).carrier.val.map f w) =
          (M.carrier.val.map f (e y w).1, N.carrier.val.map f (e y w).2)) ∧
      (∀ {y y' : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ} (f : y ⟶ y')
        (p : M.carrier.val.obj y × N.carrier.val.obj y),
        (stackFiniteLocallyFree_biprod M N).carrier.val.map f ((e y).symm p) =
          (e y').symm (M.carrier.val.map f p.1, N.carrier.val.map f p.2)) := by
  obtain ⟨i, s, hi_snd, hs_fst, hi_fst, htotal⟩ :=
    stackFiniteLocallyFree_biprod_splitting M N
  -- The remaining zero identity of the splitting: `s ≫ snd = 0`.
  have hs_snd : s ≫ stackFiniteLocallyFree_biprod_snd M N = 0 := by
    have h1 : s ≫ (stackFiniteLocallyFree_biprod_snd M N ≫ i +
        stackFiniteLocallyFree_biprod_fst M N ≫ s) = s := by
      rw [htotal, Category.comp_id]
    rw [Preadditive.comp_add] at h1
    simp only [← Category.assoc, hs_fst, Category.id_comp] at h1
    have hzero : (s ≫ stackFiniteLocallyFree_biprod_snd M N) ≫ i = 0 := by
      have hsub := congrArg (fun t => t - s) h1
      simpa using hsub
    have h2 : ((s ≫ stackFiniteLocallyFree_biprod_snd M N) ≫ i) ≫
        stackFiniteLocallyFree_biprod_snd M N = 0 := by
      rw [hzero]
      simp
    rw [Category.assoc, hi_snd, Category.comp_id] at h2
    exact h2
  have zero_val_NM : (0 : N.carrier ⟶ M.carrier).val = 0 := rfl
  have zero_val_MN : (0 : M.carrier ⟶ N.carrier).val = 0 := rfl
  -- Values of the splitting identities at one test object.
  have htotal_app :
      ∀ (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ)
        (w : (stackFiniteLocallyFree_biprod M N).carrier.val.obj y),
        i.val.app y ((stackFiniteLocallyFree_biprod_snd M N).val.app y w) +
          s.val.app y ((stackFiniteLocallyFree_biprod_fst M N).val.app y w) = w := by
    intro y w
    have h := congrArg
      (fun φ : (stackFiniteLocallyFree_biprod M N).carrier ⟶
          (stackFiniteLocallyFree_biprod M N).carrier => φ.val.app y w) htotal
    simpa only [SheafOfModules.add_val, PresheafOfModules.add_app,
      SheafOfModules.comp_val, PresheafOfModules.comp_app,
      SheafOfModules.id_val, PresheafOfModules.id_app,
      ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      ModuleCat.comp_apply, ModuleCat.id_apply] using h
  have hi_fst_app :
      ∀ (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ)
        (b : N.carrier.val.obj y),
        (stackFiniteLocallyFree_biprod_fst M N).val.app y (i.val.app y b) = 0 := by
    intro y b
    have h := congrArg
      (fun φ : N.carrier ⟶ M.carrier => φ.val.app y b) hi_fst
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
      zero_val_NM, PresheafOfModules.zero_app, ModuleCat.hom_zero, ModuleCat.comp_apply,
      LinearMap.zero_apply] using h
  have hs_fst_app :
      ∀ (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ)
        (a : M.carrier.val.obj y),
        (stackFiniteLocallyFree_biprod_fst M N).val.app y (s.val.app y a) = a := by
    intro y a
    have h := congrArg
      (fun φ : M.carrier ⟶ M.carrier => φ.val.app y a) hs_fst
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
      SheafOfModules.id_val, PresheafOfModules.id_app,
      ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.comp_apply,
      ModuleCat.id_apply, LinearMap.comp_apply, LinearMap.id_apply] using h
  have hi_snd_app :
      ∀ (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ)
        (b : N.carrier.val.obj y),
        (stackFiniteLocallyFree_biprod_snd M N).val.app y (i.val.app y b) = b := by
    intro y b
    have h := congrArg
      (fun φ : N.carrier ⟶ N.carrier => φ.val.app y b) hi_snd
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
      SheafOfModules.id_val, PresheafOfModules.id_app,
      ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.comp_apply,
      ModuleCat.id_apply, LinearMap.comp_apply, LinearMap.id_apply] using h
  have hs_snd_app :
      ∀ (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ)
        (a : M.carrier.val.obj y),
        (stackFiniteLocallyFree_biprod_snd M N).val.app y (s.val.app y a) = 0 := by
    intro y a
    have h := congrArg
      (fun φ : M.carrier ⟶ N.carrier => φ.val.app y a) hs_snd
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
      zero_val_MN, PresheafOfModules.zero_app, ModuleCat.hom_zero, ModuleCat.comp_apply,
      LinearMap.zero_apply] using h
  have fst_map_add :
      ∀ (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ)
        (u v : (stackFiniteLocallyFree_biprod M N).carrier.val.obj y),
        (stackFiniteLocallyFree_biprod_fst M N).val.app y (u + v) =
          (stackFiniteLocallyFree_biprod_fst M N).val.app y u +
            (stackFiniteLocallyFree_biprod_fst M N).val.app y v := by
    intro y u v
    exact map_add ((stackFiniteLocallyFree_biprod_fst M N).val.app y).hom u v
  have snd_map_add :
      ∀ (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ)
        (u v : (stackFiniteLocallyFree_biprod M N).carrier.val.obj y),
        (stackFiniteLocallyFree_biprod_snd M N).val.app y (u + v) =
          (stackFiniteLocallyFree_biprod_snd M N).val.app y u +
            (stackFiniteLocallyFree_biprod_snd M N).val.app y v := by
    intro y u v
    exact map_add ((stackFiniteLocallyFree_biprod_snd M N).val.app y).hom u v
  let e : ∀ y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ,
      (stackFiniteLocallyFree_biprod M N).carrier.val.obj y ≃
        M.carrier.val.obj y × N.carrier.val.obj y := fun y =>
    { toFun := fun w =>
        ((stackFiniteLocallyFree_biprod_fst M N).val.app y w,
          (stackFiniteLocallyFree_biprod_snd M N).val.app y w)
      invFun := fun p => i.val.app y p.2 + s.val.app y p.1
      left_inv := fun w => by
        simpa using htotal_app y w
      right_inv := fun p => by
        apply Prod.ext
        · change (stackFiniteLocallyFree_biprod_fst M N).val.app y
              (i.val.app y p.2 + s.val.app y p.1) = p.1
          rw [fst_map_add y, hi_fst_app y p.2, hs_fst_app y p.1, zero_add]
        · change (stackFiniteLocallyFree_biprod_snd M N).val.app y
              (i.val.app y p.2 + s.val.app y p.1) = p.2
          rw [snd_map_add y, hi_snd_app y p.2, hs_snd_app y p.1, add_zero] }
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · intro y w
    rfl
  · intro y w
    rfl
  · intro y y' f w
    apply Prod.ext
    · exact PresheafOfModules.naturality_apply
        (stackFiniteLocallyFree_biprod_fst M N).val f w
    · exact PresheafOfModules.naturality_apply
        (stackFiniteLocallyFree_biprod_snd M N).val f w
  · intro y y' f p
    have hmap_add :
        (stackFiniteLocallyFree_biprod M N).carrier.val.map f
            (i.val.app y p.2 + s.val.app y p.1) =
          (stackFiniteLocallyFree_biprod M N).carrier.val.map f (i.val.app y p.2) +
            (stackFiniteLocallyFree_biprod M N).carrier.val.map f (s.val.app y p.1) :=
      map_add ((stackFiniteLocallyFree_biprod M N).carrier.val.map f).hom _ _
    change (stackFiniteLocallyFree_biprod M N).carrier.val.map f
        (i.val.app y p.2 + s.val.app y p.1) =
      i.val.app y' (N.carrier.val.map f p.2) + s.val.app y' (M.carrier.val.map f p.1)
    rw [hmap_add]
    rw [← PresheafOfModules.naturality_apply i.val f p.2,
      ← PresheafOfModules.naturality_apply s.val f p.1]
    rfl

end HodgeAtoms.Stack
