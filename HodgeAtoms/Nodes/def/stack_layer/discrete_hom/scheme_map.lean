module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Every strong transformation between the stacks of two schemes comes from a unique
morphism of schemes: there is a morphism `q : P ⟶ M` such that the given strong
transformation is modified to the strong transformation induced by the Yoneda map of `q`.
Route: the underlying pseudofunctor of a scheme stack is the discrete pseudofunctor of its
Yoneda presheaf (`schemeStack_toSchPseudofunctor`), every strong transformation between
discrete pseudofunctors of presheaves is induced by a morphism of presheaves on the nose
(TauCeti `Pseudofunctor.exists_eq_ofPresheafMap`), and a morphism between representable
presheaves is the Yoneda map of a morphism of schemes. -/
@[blueprint "def.stack_layer.discrete_hom.scheme_map"]
theorem schemeStackStrongTrans_exists_yonedaMap {P M : Scheme.{u}}
    (a : Pseudofunctor.StrongTrans (schemeStack P).toSchPseudofunctor
      (schemeStack M).toSchPseudofunctor) :
    ∃ q : P ⟶ M, Nonempty (Pseudofunctor.StrongTrans.Modification a
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))) := by
  obtain ⟨α, hα⟩ : ∃ α : yoneda.obj P ⟶ yoneda.obj M, a = Pseudofunctor.ofPresheafMap α :=
    Pseudofunctor.exists_eq_ofPresheafMap a
  refine ⟨yoneda.preimage α, ?_⟩
  have hq : yoneda.map (yoneda.preimage α) = α := yoneda.map_preimage α
  rw [hα, hq]
  exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩

end HodgeAtoms.Stack
