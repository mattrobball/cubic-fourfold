module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Equiv.Defs
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.relations

public section
open CategoryTheory Opposite
universe u v w t
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- To identify two families of sections it suffices to compare their relations
on a covering class of objects where the first family spans. -/
theorem sheafIsoOfAffineGenerators
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} (M N : SheafOfModules.{w} R)
    {I : Type t} (x : ∀ T : C, I → M.val.obj (op T)) (y : ∀ T : C, I → N.val.obj (op T))
    (rx : ∀ {T U : C} (f : U ⟶ T) (i : I), M.val.map f.op (x T i) = x U i)
    (ry : ∀ {T U : C} (f : U ⟶ T) (i : I), N.val.map f.op (y T i) = y U i)
    (gy : ∀ (T : C) (n : N.val.obj (op T)), ∃ S ∈ J T, ∀ ⦃U : C⦄ (f : U ⟶ T), S f →
      N.val.map f.op n ∈ Submodule.span (R.obj.obj (op U)) (Set.range (y U)))
    (A : C → Prop)
    (cov : ∀ T : C, ∃ S ∈ J T, ∀ ⦃V⦄ (a : V ⟶ T), S a →
      ∃ W, A W ∧ ∃ (p : W ⟶ T) (b : V ⟶ W), b ≫ p = a)
    (ha : ∀ T, A T →
      Submodule.span (R.obj.obj (op T)) (Set.range (x T)) = ⊤ ∧
      ∃ e : M.val.obj (op T) ≃ₗ[R.obj.obj (op T)] N.val.obj (op T),
        ∀ i, e (x T i) = y T i) :
    ∃ e : M ≅ N, ∀ T i, e.hom.val.app (op T) (x T i) = y T i := by
  refine sheafIsoOfMatchingRelations M N x y rx ry ?_ gy ?_
  · intro T m
    obtain ⟨S, hS, h⟩ := cov T
    refine ⟨S, hS, fun V a hmem => ?_⟩
    obtain ⟨W, hW, p, b, rfl⟩ := h a hmem
    rw [op_comp, PresheafOfModules.map_comp_apply]
    have hz : M.val.map p.op m ∈ Submodule.span (R.obj.obj (op W)) (Set.range (x W)) := by
      rw [(ha W hW).1]
      trivial
    generalize M.val.map p.op m = z at hz ⊢
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      rw [rx]
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => erw [map_zero (M.val.map b.op).hom]; exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => erw [map_add (M.val.map b.op).hom]; exact Submodule.add_mem _ h₁ h₂
    | smul r _ _ h => erw [PresheafOfModules.map_smul M.val b.op]; exact Submodule.smul_mem _ _ h
  · intro T m n hmn
    obtain ⟨S, hS, h⟩ := cov T
    have test : ∀ W, A W → ∀ p : W ⟶ T,
        (M.val.map p.op m = 0 ↔ N.val.map p.op n = 0) := by
      intro W hW p
      obtain ⟨e, he⟩ := (ha W hW).2
      have eq : ∀ z : M.val.obj (op T) × N.val.obj (op T),
          z ∈ Submodule.span (R.obj.obj (op T)) (Set.range fun i => (x T i, y T i)) →
          e (M.val.map p.op z.1) = N.val.map p.op z.2 := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨i, rfl⟩ := hz
          simp only [rx p, ry p, he]
        | zero => simp only [Prod.fst_zero, Prod.snd_zero, map_zero, e.map_zero]
        | add _ _ _ _ h₁ h₂ => simp only [Prod.fst_add, Prod.snd_add, map_add, e.map_add, h₁, h₂]
        | smul r _ _ h =>
          simp only [Prod.smul_fst, Prod.smul_snd, PresheafOfModules.map_smul, e.map_smul, h]
      have hw : e (M.val.map p.op m) = N.val.map p.op n := eq (m,n) hmn
      rw [← hw]
      exact e.map_eq_zero_iff.symm
    constructor
    · intro hm
      refine N.isSheaf.isSeparated T S hS _ _ (fun V a ha => ?_)
      obtain ⟨W, hW, p, b, rfl⟩ := h a ha
      have hw := (test W hW p).mp (by rw [hm, map_zero])
      change N.val.map (b ≫ p).op n = N.val.map (b ≫ p).op 0
      rw [map_zero, op_comp, PresheafOfModules.map_comp_apply, hw]
      exact map_zero _
    · intro hn
      refine M.isSheaf.isSeparated T S hS _ _ (fun V a ha => ?_)
      obtain ⟨W, hW, p, b, rfl⟩ := h a ha
      have hw := (test W hW p).mpr (by rw [hn, map_zero])
      change M.val.map (b ≫ p).op m = M.val.map (b ≫ p).op 0
      rw [map_zero, op_comp, PresheafOfModules.map_comp_apply, hw]
      exact map_zero _

end HodgeAtoms
