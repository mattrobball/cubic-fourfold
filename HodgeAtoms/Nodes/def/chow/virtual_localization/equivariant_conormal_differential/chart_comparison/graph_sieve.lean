module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points

/-!
# Local properties of sections of sheaves of modules

Properties of sections which hold after restriction to the members of a covering sieve are local.
The statements are for abstract sheaves of modules, where restriction along a composite is cheap to
check.
-/

public section

open CategoryTheory Opposite

universe u v w

namespace HodgeAtoms

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} (M N : SheafOfModules.{w} R)

/-- A property of sections which holds locally on each member of a covering sieve holds locally. -/
theorem sheafOfModules_locally_of_covering (P : ∀ T : C, M.val.obj (op T) → Prop) {T : C}
    (y : M.val.obj (op T)) {S : Sieve T} (hS : S ∈ J T)
    (h : ∀ ⦃T' : C⦄ (g : T' ⟶ T), S g → ∃ S' ∈ J T', ∀ ⦃U : C⦄ (f : U ⟶ T'), S' f →
      P U (M.val.map f.op (M.val.map g.op y))) :
    ∃ S ∈ J T, ∀ ⦃U : C⦄ (f : U ⟶ T), S f → P U (M.val.map f.op y) := by
  refine exists_covering_of_covering J hS (fun U f => P U (M.val.map f.op y)) (fun T₁ g hg => ?_)
  obtain ⟨S', hS', hp⟩ := h g hg
  refine ⟨S', hS', fun U f hf => ?_⟩
  have hy : M.val.map (f ≫ g).op y = M.val.map f.op (M.val.map g.op y) :=
    PresheafOfModules.map_comp_apply M.val g.op f.op y
  change P U (M.val.map (f ≫ g).op y)
  rw [hy]
  exact hp f hf

/-- The local form of a relation between sections of two sheaves of modules is local. -/
theorem sheafOfModules_locallyRelated_of_covering
    (P : ∀ T : C, M.val.obj (op T) → N.val.obj (op T) → Prop) {T : C} (y : M.val.obj (op T))
    (n : N.val.obj (op T)) {S : Sieve T} (hS : S ∈ J T)
    (h : ∀ ⦃T' : C⦄ (g : T' ⟶ T), S g → ∃ S' ∈ J T', ∀ ⦃U : C⦄ (f : U ⟶ T'), S' f →
      P U (M.val.map f.op (M.val.map g.op y)) (N.val.map f.op (N.val.map g.op n))) :
    ∃ S ∈ J T, ∀ ⦃U : C⦄ (f : U ⟶ T), S f → P U (M.val.map f.op y) (N.val.map f.op n) := by
  refine exists_covering_of_covering J hS
    (fun U f => P U (M.val.map f.op y) (N.val.map f.op n)) (fun T₁ g hg => ?_)
  obtain ⟨S', hS', hp⟩ := h g hg
  refine ⟨S', hS', fun U f hf => ?_⟩
  have hy : M.val.map (f ≫ g).op y = M.val.map f.op (M.val.map g.op y) :=
    PresheafOfModules.map_comp_apply M.val g.op f.op y
  have hn : N.val.map (f ≫ g).op n = N.val.map f.op (N.val.map g.op n) :=
    PresheafOfModules.map_comp_apply N.val g.op f.op n
  change P U (M.val.map (f ≫ g).op y) (N.val.map (f ≫ g).op n)
  rw [hy, hn]
  exact hp f hf

end HodgeAtoms
