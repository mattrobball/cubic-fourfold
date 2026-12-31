module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_lift
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
/-- The value of an arrow between maps of stacks at an object over `T`. -/
local notation "cell(" c "," T "," x ")" =>
  (Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.Modification.app (Pseudofunctor.StrongTrans.Hom.as c) ⟨op T⟩)).app x

/-- Two maps from a scheme to a stack with isomorphic values at the identity are isomorphic, by an isomorphism with the
given value there. -/
theorem exists_cell_of_value_id {W : Scheme.{u}} {F : SchPseudofunctor.{u}}
    (f g : (schemeStack W).toSchPseudofunctor ⟶ F)
    (α : val(f,W,(⟨⟨𝟙 W⟩⟩ : (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩)) ≅
      val(g,W,(⟨⟨𝟙 W⟩⟩ : (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩))) :
    ∃ c : f ≅ g, cell(c.hom,W,(⟨⟨𝟙 W⟩⟩ : (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩)) = α.hom := by
  let E := Pseudofunctor.yonedaEvaluation.{u + 1} F W
  have : E.IsEquivalence := (Pseudofunctor.yonedaEquiv.{u + 1} F W).isEquivalence_functor
  exact ⟨E.preimageIso α, E.map_preimage α.hom⟩

/-- A map between schemes, as a map of stacks, is given by composition with its value at the identity. -/
theorem pt_schemeStack_hom_eq {W Z T : Scheme.{u}}
    (h : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor) (q : T ⟶ W) :
    pt (yoneda.obj Z) val(h,T,(⟨⟨q⟩⟩ : (schemeStack W).toSchPseudofunctor.obj ⟨op T⟩)) =
      q ≫ pt (yoneda.obj Z) val(h,W,(⟨⟨𝟙 W⟩⟩ : (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩)) := by
  obtain ⟨α, rfl⟩ := Pseudofunctor.exists_eq_ofPresheafMap h
  have n := congrFun (congrArg (fun t => (ConcreteCategory.hom t : _ → _)) (α.naturality q.op)) (𝟙 W)
  exact (congrArg (α.app (op T)) (Category.comp_id q)).symm.trans n

/-- An object of a stack over a base is the value at the identity of a map over the base from its scheme with the
structure map of the object. -/
theorem exists_schemeOverStack_hom_of_str {S W : Scheme.{0}} {Q : StackOver S}
    (q : Q.X.toSchPseudofunctor.obj ⟨op W⟩) (r : W ⟶ S) (h : Q.str q = r) :
    ∃ τ : StackOver.Hom (schemeOverStack (Over.mk r)) Q,
      Nonempty (val(τ.left,W,(⟨⟨𝟙 W⟩⟩ : (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩)) ≅ q) := by
  obtain ⟨k, τ, ⟨i⟩⟩ := exists_schemeOverStack_hom q
  have h₁ := StackOver.Hom.str_app τ W (⟨⟨𝟙 W⟩⟩ : (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩)
  have h₂ : Q.str val(τ.left,W,(⟨⟨𝟙 W⟩⟩ : (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩)) = Q.str q :=
    congrArg (pt (yoneda.obj S)) (eq_of_hom_schemeFibre ((Q.toBase.app ⟨op W⟩).toFunctor.map i.hom))
  have h₃ : (schemeOverStack (Over.mk k)).str (⟨⟨𝟙 W⟩⟩ : (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩) = k :=
    Category.id_comp k
  obtain rfl : k = r := h₃.symm.trans (h₁.symm.trans (h₂.trans h))
  exact ⟨τ, ⟨i⟩⟩

end HodgeAtoms.Stack
