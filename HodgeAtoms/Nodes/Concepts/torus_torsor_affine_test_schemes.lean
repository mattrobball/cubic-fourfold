module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.torus_torsor_affine_test_schemes.affine
import HodgeAtoms.Nodes.Concepts.torus_torsor_affine_test_schemes.flat

public import HodgeAtoms.Nodes.def.chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- After base change to any scheme a principal split-torus bundle over Spec R has an affine scheme model, and its projection is flat. -/
@[blueprint "torus_torsor_affine_test_schemes"]
theorem torusTorsorAffineTestSchemes {R : Type u} [CommRing R] (r : ℕ)
    {P Z : StackOver (Spec (CommRingCat.of R))} (q : StackOver.Hom P Z) :
    let S := Spec (CommRingCat.of R)
    let T := TauCeti.SplitTorus.groupScheme R (ULift (Fin r))
    let point := Over.mk (𝟙 S)
    let B := quotientStackOver T.X point
    ∀ (z : StackOver.Hom Z B) (e : StackOver.Hom (schemeOverStack point) B)
      (p : StackOver.Hom P (schemeOverStack point)),
      IsTwoCartesian q.left p.left z.left e.left →
      IsRepresentableWith (fun {F _} v =>
        ∃ (V : Scheme.{u}) (i : yoneda.obj V ≅ F), IsAffineHom (yoneda.preimage (i.hom ≫ v))) q.left ∧
      IsFlatMorphismDMStacks q.left :=
  fun z e p h => ⟨torusTorsorAffineTestSchemes_affine r q z e p h,
    torusTorsorAffineTestSchemes_flat r q z e p h⟩

end HodgeAtoms
