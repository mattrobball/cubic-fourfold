module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso

/-! # Maps from a stack to a scheme given by points -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Let `W` be a scheme whose points are determined by their images in `A` and `B`. Maps from a
stack to `A` and to `B` whose values come from points of `W` come from one map to `W`. Any other map
to a scheme whose values are the images of these points comes from the same map to `W`. -/
theorem exists_schemeStack_hom_of_common_points {K : StackInGroupoids.{0}} {W A B : Scheme.{0}}
    (p : W ⟶ A) (q : W ⟶ B)
    (hpq : ∀ {T : Scheme.{0}} (a b : T ⟶ W), a ≫ p = b ≫ p → a ≫ q = b ≫ q → a = b)
    (α : StackInGroupoids.Hom K (schemeStack A)) (β : StackInGroupoids.Hom K (schemeStack B))
    (g : ∀ (T : Scheme.{0}), K.toSchPseudofunctor.obj ⟨op T⟩ → (T ⟶ W))
    (hα : ∀ (T : Scheme.{0}) (x : K.toSchPseudofunctor.obj ⟨op T⟩),
      (fib[α,⟨op T⟩].obj x).down.as = g T x ≫ p)
    (hβ : ∀ (T : Scheme.{0}) (x : K.toSchPseudofunctor.obj ⟨op T⟩),
      (fib[β,⟨op T⟩].obj x).down.as = g T x ≫ q) :
    ∃ F : StackInGroupoids.Hom K (schemeStack W),
      ∀ {D : Scheme.{0}} (r : W ⟶ D) (γ : StackInGroupoids.Hom K (schemeStack D)),
        (∀ (T : Scheme.{0}) (x : K.toSchPseudofunctor.obj ⟨op T⟩),
          (fib[γ,⟨op T⟩].obj x).down.as = g T x ≫ r) →
        Nonempty (Cell(K, schemeStack D; γ, F ≫ schemeStackMap r)) := by
  refine ⟨schemeStackHomOfPoints (fun V x => g V.as.unop x) ?_ ?_, fun r γ h =>
    ⟨strongTransIsoSchemeStackOfObjEq fun T x => h T x⟩⟩
  · intro V x y φ
    refine hpq _ _ ?_ ?_
    · exact (hα _ x).symm.trans ((Discrete.eq_of_hom (fib[α,V].map φ)).trans (hα _ y))
    · exact (hβ _ x).symm.trans ((Discrete.eq_of_hom (fib[β,V].map φ)).trans (hβ _ y))
  · intro V V' v x
    refine hpq _ _ ?_ ?_
    · refine (hα _ _).symm.trans ((Discrete.eq_of_hom
        ((α.naturality v).hom.toNatTrans.app x)).trans ?_)
      exact (congrArg (v.as.unop ≫ ·) (hα _ x)).trans (Category.assoc _ _ _).symm
    · refine (hβ _ _).symm.trans ((Discrete.eq_of_hom
        ((β.naturality v).hom.toNatTrans.app x)).trans ?_)
      exact (congrArg (v.as.unop ≫ ·) (hβ _ x)).trans (Category.assoc _ _ _).symm

end HodgeAtoms
