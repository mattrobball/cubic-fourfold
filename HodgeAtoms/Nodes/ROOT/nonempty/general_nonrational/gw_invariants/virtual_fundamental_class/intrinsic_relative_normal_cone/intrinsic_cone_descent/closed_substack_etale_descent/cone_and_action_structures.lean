module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack

/-! # Cone and action structures over a scheme

The three structures of the node: graded cone algebras and their cones (1),
pointed contracting A¹-actions (2), and cone-stack structures (3). Stack
conventions and 2-fibre products are those of the cited use nodes.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Stack

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false

local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
local notation "fibre(" X ", " T ")" => (X).toSchPseudofunctor.obj ⟨op T⟩

/-! ## (3) Cone-stack structures -/

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A cone-stack structure on `Z → X` over a scheme `S` supplies a pointed
contracting action and a jointly surjective representable étale family on `X`.
Over each member the graded cone maps smoothly, surjectively and equivariantly
to the pullback of `Z`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures"]
structure ConeStackStructure {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) where
  /-- The base stack is Artin. -/
  isArtinBase : HodgeAtoms.IsAlgebraicStack X
  /-- The total stack is Artin. -/
  isArtin : HodgeAtoms.IsAlgebraicStack Z
  /-- The pointed contracting affine-line action on `Z`. -/
  action : PointedContractingA1Action X Z πZ πX
  /-- The set of indices of the étale family. -/
  I : Type u
  /-- The members of the family, with their structure maps to `S`. -/
  V : I → Scheme.{u}
  sV : ∀ b : I, V b ⟶ S
  /-- The atlas maps over `S`. -/
  atlas : ∀ b : I, (schemeStack (V b)).toSchPseudofunctor ⟶ X.toSchPseudofunctor
  atlasOver : ∀ b : I, atlas b ≫ πX ≅ HodgeAtoms.schemeStackMap (sV b)
  /-- The atlas maps are representable and étale. -/
  isEtale_atlas : ∀ b : I, IsRepresentableWith (HoldsViaSome @Etale) (atlas b)
  /-- Every object lifts to members of the family locally on its test scheme. -/
  jointlySurjective : ∀ (T : Scheme.{u}) (x : fibre(X, T)),
    ∃ U : Scheme.Cover.{u, u} Scheme.etalePrecoverage T, ∀ i : U.I₀,
      ∃ (b : I) (v : fibre(schemeStack (V b), U.X i)),
        Nonempty ((atTest(atlas b, U.X i)).obj v ≅
          (X.toSchPseudofunctor.map (U.f i).op.toLoc).toFunctor.obj x)
  /-- The graded cone algebras on the cover members. -/
  B : ∀ b : I, GradedConeAlgebra (V b)
  /-- The cones of those algebras. -/
  cone : ∀ b : I, Cone (V b) (B b)
  /-- The classifying map as a pointed equivariant morphism over the chart. Its action and
  zero comparisons live in the 2-fibre product, so they respect its gluing in `X`. -/
  chart : ∀ b : I,
    EquivariantMorphism ((cone b).representedStackAction (sV b))
      (action.pullback (atlas b) (HodgeAtoms.schemeStackMap (sV b)) (atlasOver b))
  /-- The classifying maps are representable and smooth. -/
  isSmooth_φ : ∀ b : I, IsRepresentableWith (HoldsViaSome @Smooth) (chart b).φ
  /-- The classifying maps are representable and surjective. -/
  isSurjective_φ : ∀ b : I, IsRepresentableWith (HoldsViaSome @Surjective) (chart b).φ

end HodgeAtoms.Cones
