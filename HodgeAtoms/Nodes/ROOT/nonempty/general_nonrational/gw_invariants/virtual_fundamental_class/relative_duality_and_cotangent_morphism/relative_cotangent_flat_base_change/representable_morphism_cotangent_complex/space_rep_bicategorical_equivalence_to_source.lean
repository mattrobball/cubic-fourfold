module

public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The first-projection analogue of `SpaceRep.bicategoricalEquivalenceToBase`: the equivalence
realising a space representation respects the projection to the source scheme. -/
def SpaceRep.bicategoricalEquivalenceToSource {G : SchPseudofunctor.{u}}
    {U T : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep a t) :
    R.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a t ≅
      HodgeAtoms.Stack.ofPresheafHom R.toSource := by
  have thin (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x y : (schemeStack U).toSchPseudofunctor.obj b) (k l : x ⟶ y) : k = l := by
    let x' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj b.as)) := x
    let y' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj b.as)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
  let v := R.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a t
  let w := HodgeAtoms.Stack.ofPresheafHom R.toSource
  have component (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj b) :
      (v.app b).toFunctor.obj x = (w.app b).toFunctor.obj x := rfl
  exact Pseudofunctor.StrongTrans.isoMk
    (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (component b x))
      (by intros; exact thin b _ _ _ _)))
    (by intros; ext x; exact thin _ _ _ _ _)

end HodgeAtoms.Stack
