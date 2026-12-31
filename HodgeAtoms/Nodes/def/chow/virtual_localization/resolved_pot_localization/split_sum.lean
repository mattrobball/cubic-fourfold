module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback

/-! # Split maps and direct sums of bundles on a stack -/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}

/-- A bundle with split maps from two bundles whose projectors add up to the identity is
isomorphic to their direct sum. -/
theorem stackFiniteLocallyFree_iso_biprod_of_split {M N P : StackFiniteLocallyFreeModule Z}
    (i : N.carrier ⟶ P.carrier) (r : P.carrier ⟶ N.carrier)
    (s : M.carrier ⟶ P.carrier) (q : P.carrier ⟶ M.carrier)
    (h₁ : i ≫ r = 𝟙 _) (h₂ : s ≫ q = 𝟙 _) (h : r ≫ i + q ≫ s = 𝟙 _) :
    Nonempty (P.carrier ≅ (stackFiniteLocallyFree_biprod M N).carrier) := by
  have h₃ : i ≫ q = 0 := by
    have e : i + (i ≫ q) ≫ s = i + 0 := by
      have := congrArg (fun a => i ≫ a) h
      simpa only [Preadditive.comp_add, ← Category.assoc, h₁, Category.id_comp,
        Category.comp_id, add_zero] using this
    have e' := congrArg (fun a => a ≫ q) (add_left_cancel e)
    simpa only [Category.assoc, h₂, Category.comp_id, zero_comp] using e'
  have h₄ : s ≫ r = 0 := by
    have e : (s ≫ r) ≫ i + s = 0 + s := by
      have := congrArg (fun a => s ≫ a) h
      simpa only [Preadditive.comp_add, ← Category.assoc, h₂, Category.id_comp,
        Category.comp_id, zero_add] using this
    have e' := congrArg (fun a => a ≫ r) (add_right_cancel e)
    simpa only [Category.assoc, h₁, Category.comp_id, zero_comp] using e'
  obtain ⟨ψ, hψ₁, hψ₂⟩ := stackFiniteLocallyFree_biprod_exists_lift M N q r
  let φ : (stackFiniteLocallyFree_biprod M N).carrier ⟶ P.carrier :=
    stackFiniteLocallyFree_biprod_fst M N ≫ s + stackFiniteLocallyFree_biprod_snd M N ≫ i
  have hq : φ ≫ q = stackFiniteLocallyFree_biprod_fst M N := by
    simp only [φ, Preadditive.add_comp, Category.assoc, h₂, h₃, Category.comp_id, comp_zero,
      add_zero]
  have hr : φ ≫ r = stackFiniteLocallyFree_biprod_snd M N := by
    simp only [φ, Preadditive.add_comp, Category.assoc, h₁, h₄, Category.comp_id, comp_zero,
      zero_add]
  refine ⟨⟨ψ, φ, ?_, ?_⟩⟩
  · simp only [φ, Preadditive.comp_add, ← Category.assoc, hψ₁, hψ₂]
    rw [add_comm, h]
  · apply stackFiniteLocallyFree_biprod_hom_ext
    · rw [Category.assoc, hψ₁, hq, Category.id_comp]
    · rw [Category.assoc, hψ₂, hr, Category.id_comp]

/-- The direct sum of two bundles does not depend on their order. -/
theorem stackFiniteLocallyFree_biprod_swap (M N : StackFiniteLocallyFreeModule Z) :
    Nonempty ((stackFiniteLocallyFree_biprod M N).carrier ≅
      (stackFiniteLocallyFree_biprod N M).carrier) := by
  obtain ⟨i, s, h₁, h₂, -, h⟩ := stackFiniteLocallyFree_biprod_splitting (M := M) (N := N)
  exact stackFiniteLocallyFree_iso_biprod_of_split s (stackFiniteLocallyFree_biprod_fst M N) i
    (stackFiniteLocallyFree_biprod_snd M N) h₂ h₁ ((add_comm _ _).trans h)

/-- The pullback of a direct sum of bundles is the direct sum of the pullbacks. -/
theorem stackFiniteLocallyFree_pullback_biprod {W : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom W Z) (M N : StackFiniteLocallyFreeModule Z) :
    Nonempty ((stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_biprod M N)).carrier ≅
      (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback p M)
        (stackFiniteLocallyFree_pullback p N)).carrier) := by
  have hcomp {A B C : StackFiniteLocallyFreeModule Z} (φ : A.carrier ⟶ B.carrier)
      (ψ : B.carrier ⟶ C.carrier) : stackFiniteLocallyFree_pullbackMap p (φ ≫ ψ) =
        stackFiniteLocallyFree_pullbackMap p φ ≫ stackFiniteLocallyFree_pullbackMap p ψ := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro w
    simp only [stackFiniteLocallyFree_pullbackMap_val, SheafOfModules.comp_val]
    rfl
  have hid (A : StackFiniteLocallyFreeModule Z) :
      stackFiniteLocallyFree_pullbackMap p (𝟙 A.carrier) = 𝟙 _ := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro w
    simp only [stackFiniteLocallyFree_pullbackMap_val]
    rfl
  have hadd {A B : StackFiniteLocallyFreeModule Z} (φ ψ : A.carrier ⟶ B.carrier) :
      stackFiniteLocallyFree_pullbackMap p (φ + ψ) =
        stackFiniteLocallyFree_pullbackMap p φ + stackFiniteLocallyFree_pullbackMap p ψ := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro w
    change _ = (stackFiniteLocallyFree_pullbackMap p φ).val.app w +
      (stackFiniteLocallyFree_pullbackMap p ψ).val.app w
    simp only [stackFiniteLocallyFree_pullbackMap_val]
    rfl
  obtain ⟨i, s, h₁, h₂, -, h⟩ := stackFiniteLocallyFree_biprod_splitting (M := M) (N := N)
  refine stackFiniteLocallyFree_iso_biprod_of_split
    (stackFiniteLocallyFree_pullbackMap p i)
    (stackFiniteLocallyFree_pullbackMap p (stackFiniteLocallyFree_biprod_snd M N))
    (stackFiniteLocallyFree_pullbackMap p s)
    (stackFiniteLocallyFree_pullbackMap p (stackFiniteLocallyFree_biprod_fst M N)) ?_ ?_ ?_
  · rw [← hcomp, h₁, hid]
  · rw [← hcomp, h₂, hid]
  · rw [← hcomp, ← hcomp, ← hadd, h, hid]

end HodgeAtoms.Stack
