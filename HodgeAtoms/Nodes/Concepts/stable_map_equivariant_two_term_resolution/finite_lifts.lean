module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import Mathlib.CategoryTheory.Preadditive.Biproducts

public section
open Opposite CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped ZeroObject
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- When sections coming from a class of sources span on each affine chart,
finite sums of sources suffice to lift any finite list of chart sections. -/
theorem finiteLinearizedSections {X : StackInGroupoids.{0}}
    (Z : DifferentialStackModules X) (Q : DifferentialStackModules X → Prop)
    (hz : Q 0) (hb : ∀ {B E}, Q B → Q E → Q (B ⊞ E))
    (hspan : ∀ (U : AffineEtaleChart X)
      (V : Submodule ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op U.object))
        (Z.val.obj (op U.object))),
      (∀ (B : DifferentialStackModules X), Q B → ∀ (u : B ⟶ Z) t,
        u.val.app (op U.object) t ∈ V) → V = ⊤)
    (k : ℕ) (U : Fin k → AffineEtaleChart X)
    (s : ∀ i, Z.val.obj (op (U i).object)) :
    ∃ (B : DifferentialStackModules X) (_ : Q B) (u : B ⟶ Z),
      ∀ i, ∃ t, u.val.app (op (U i).object) t = s i := by
  classical
  have one (W : AffineEtaleChart X) (x : Z.val.obj (op W.object)) :
      ∃ (B : DifferentialStackModules X) (_ : Q B) (u : B ⟶ Z), ∃ t,
        u.val.app (op W.object) t = x := by
    let V : Submodule ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op W.object))
        (Z.val.obj (op W.object)) := {
      carrier := {y | ∃ (B : DifferentialStackModules X) (_ : Q B) (u : B ⟶ Z), ∃ t,
        u.val.app (op W.object) t = y}
      zero_mem' := ⟨0, hz, 0, 0, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨B,hB,u,t,rfl⟩ ⟨E,hE,v,r,rfl⟩
        refine ⟨B ⊞ E, hb hB hE, biprod.desc u v,
          (biprod.inl : B ⟶ B ⊞ E).val.app (op W.object) t +
          (biprod.inr : E ⟶ B ⊞ E).val.app (op W.object) r, ?_⟩
        rw [map_add]
        exact congrArg₂ (· + ·)
          (congrArg (fun f : B ⟶ Z => f.val.app (op W.object) t) (biprod.inl_desc u v))
          (congrArg (fun f : E ⟶ Z => f.val.app (op W.object) r) (biprod.inr_desc u v))
      smul_mem' := by
        rintro c _ ⟨B,hB,u,t,rfl⟩
        exact ⟨B,hB,u,c • t,map_smul (u.val.app (op W.object)).hom c t⟩ }
    have h := hspan W V (fun B hB u t => ⟨B,hB,u,t,rfl⟩)
    exact show x ∈ V from h.ge Submodule.mem_top
  suffices ∀ I : Finset (Fin k), ∃ (B : DifferentialStackModules X) (_ : Q B) (u : B ⟶ Z),
      ∀ i ∈ I, ∃ t, u.val.app (op (U i).object) t = s i by
    obtain ⟨B,hB,u,hu⟩ := this Finset.univ
    exact ⟨B,hB,u,fun i => hu i (Finset.mem_univ _)⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨0,hz,0,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨B,hB,u,hu⟩ := ih
    obtain ⟨E,hE,v,r,hr⟩ := one (U i) (s i)
    refine ⟨B ⊞ E,hb hB hE,biprod.desc u v,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨(biprod.inr : E ⟶ B ⊞ E).val.app _ r,
        (congrArg (fun f : E ⟶ Z => f.val.app _ r) (biprod.inr_desc u v)).trans hr⟩
    · obtain ⟨t,ht⟩ := hu j hj
      exact ⟨(biprod.inl : B ⟶ B ⊞ E).val.app _ t,
        (congrArg (fun f : B ⟶ Z => f.val.app _ t) (biprod.inl_desc u v)).trans ht⟩

end HodgeAtoms
