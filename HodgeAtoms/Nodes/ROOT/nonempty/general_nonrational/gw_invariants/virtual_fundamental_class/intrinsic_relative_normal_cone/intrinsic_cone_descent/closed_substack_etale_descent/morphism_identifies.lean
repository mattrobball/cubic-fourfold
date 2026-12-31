module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.scalePoint
import HodgeAtoms.Nodes.«def».stack_layer.base_hom_property
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.AlgebraicGeometry.Stack.Basic

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.IntrinsicConeDescent

universe u

set_option quotPrecheck false

/-- Two morphisms of scheme pseudofunctors into a common target are identified when
they are equivalent over the target and the equivalence is unique up to a unique
compatible invertible modification. -/
@[blueprint "closed_substack_etale_descent_morphism_identifies"]
def morphismIdentifies {A B W : SchPseudofunctor.{u}} (a : A ⟶ W) (b : B ⟶ W) : Prop :=
  (∃ (e : Bicategory.Equivalence A B), Nonempty (e.hom ≫ b ≅ a)) ∧
  (∀ (e e' : Bicategory.Equivalence A B)
    (θ : e.hom ≫ b ≅ a) (θ' : e'.hom ≫ b ≅ a),
    ∃! η : e.hom ≅ e'.hom, whiskerRightIso η b ≪≫ θ' = θ)

/-- Unfolding equation for `morphismIdentifies`. -/
theorem morphismIdentifies_iff {A B W : SchPseudofunctor.{u}} (a : A ⟶ W) (b : B ⟶ W) :
    morphismIdentifies a b ↔
      (∃ (e : Bicategory.Equivalence A B), Nonempty (e.hom ≫ b ≅ a)) ∧
      (∀ (e e' : Bicategory.Equivalence A B)
        (θ : e.hom ≫ b ≅ a) (θ' : e'.hom ≫ b ≅ a),
        ∃! η : e.hom ≅ e'.hom, whiskerRightIso η b ≪≫ θ' = θ) :=
  Iff.rfl

end HodgeAtoms.IntrinsicConeDescent
