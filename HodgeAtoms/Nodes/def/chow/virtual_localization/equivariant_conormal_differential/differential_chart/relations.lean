module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.Prod
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.graph_iso

public section
open CategoryTheory Opposite
universe u v w t
namespace HodgeAtoms

/-- Two natural families of local generators with the same linear relations
determine an isomorphism carrying each generator to its partner. -/
theorem sheafIsoOfMatchingRelations
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} (M N : SheafOfModules.{w} R)
    {I : Type t} (x : ∀ T : C, I → M.val.obj (op T)) (y : ∀ T : C, I → N.val.obj (op T))
    (rx : ∀ {T U : C} (f : U ⟶ T) (i : I), M.val.map f.op (x T i) = x U i)
    (ry : ∀ {T U : C} (f : U ⟶ T) (i : I), N.val.map f.op (y T i) = y U i)
    (gx : ∀ (T : C) (m : M.val.obj (op T)), ∃ S ∈ J T, ∀ ⦃U : C⦄ (f : U ⟶ T), S f →
      M.val.map f.op m ∈ Submodule.span (R.obj.obj (op U)) (Set.range (x U)))
    (gy : ∀ (T : C) (n : N.val.obj (op T)), ∃ S ∈ J T, ∀ ⦃U : C⦄ (f : U ⟶ T), S f →
      N.val.map f.op n ∈ Submodule.span (R.obj.obj (op U)) (Set.range (y U)))
    (rel : ∀ (T : C) (m : M.val.obj (op T)) (n : N.val.obj (op T)),
      (m, n) ∈ Submodule.span (R.obj.obj (op T)) (Set.range fun i => (x T i, y T i)) →
      (m = 0 ↔ n = 0)) :
    ∃ e : M ≅ N, ∀ T i, e.hom.val.app (op T) (x T i) = y T i := by
  let P := fun T => Submodule.span (R.obj.obj (op T)) (Set.range fun i => (x T i, y T i))
  have res : ∀ {T U : C} (f : U ⟶ T) (z : M.val.obj (op T) × N.val.obj (op T)),
      z ∈ P T → (M.val.map f.op z.1, N.val.map f.op z.2) ∈ P U := by
    intro T U f z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      simp only [rx f, ry f]
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero =>
      simp only [Prod.fst_zero, Prod.snd_zero, map_zero]
      exact (P U).zero_mem
    | add a b _ _ ha hb =>
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      exact (P U).add_mem ha hb
    | smul r a _ ha =>
      simp only [Prod.smul_fst, Prod.smul_snd, PresheafOfModules.map_smul]
      exact (P U).smul_mem (R.obj.map f.op r) ha
  have ex : ∃! e : M ≅ N, ∀ T m n, (m, n) ∈ P T → e.hom.val.app (op T) m = n := by
    refine sheafOfModules_existsUnique_iso_of_graph M N (fun T m n => (m,n) ∈ P T)
      (fun f m n h => res f (m,n) h) ?_ ?_ (fun {T} => rel T) ?_ ?_
    · intro T m m' n n' h h'
      exact ⟨⊤, J.top_mem T, fun {U} f _ => res f (m + m', n + n') ((P T).add_mem h h')⟩
    · intro T m n r h
      exact (P T).smul_mem r h
    · intro T m
      obtain ⟨S, hS, h⟩ := gx T m
      refine ⟨S, hS, fun {U} f hf => ?_⟩
      have hz := h f hf
      generalize M.val.map f.op m = z at hz ⊢
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        exact ⟨y U i, Submodule.subset_span ⟨i, rfl⟩⟩
      | zero => exact ⟨0, (P U).zero_mem⟩
      | add a b _ _ ha hb =>
        obtain ⟨n, hn⟩ := ha
        obtain ⟨n', hn'⟩ := hb
        exact ⟨n + n', (P U).add_mem hn hn'⟩
      | smul r a _ ha =>
        obtain ⟨n, hn⟩ := ha
        exact ⟨r • n, (P U).smul_mem r hn⟩
    · intro T n
      obtain ⟨S, hS, h⟩ := gy T n
      refine ⟨S, hS, fun {U} f hf => ?_⟩
      have hz := h f hf
      generalize N.val.map f.op n = z at hz ⊢
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        exact ⟨x U i, Submodule.subset_span ⟨i, rfl⟩⟩
      | zero => exact ⟨0, (P U).zero_mem⟩
      | add a b _ _ ha hb =>
        obtain ⟨m, hm⟩ := ha
        obtain ⟨m', hm'⟩ := hb
        exact ⟨m + m', (P U).add_mem hm hm'⟩
      | smul r a _ ha =>
        obtain ⟨m, hm⟩ := ha
        exact ⟨r • m, (P U).smul_mem r hm⟩
  obtain ⟨e, he, -⟩ := ex
  exact ⟨e, fun T i => he T _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩

end HodgeAtoms
