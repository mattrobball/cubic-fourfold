module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The coarse function-field degree of a morphism of integral closed substacks

The relation "`d` is the degree `[κ(A) : κ(B)]` read on some compatible dense affine opens `A`, `B`
of the selected coarse spaces along `q`": the witnesses of `compatibleDenseAffineOpens`, with the
degree recorded.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- `HasCoarseDegree W V q d`: for integral closed substacks `W`, `V` of stacks `X`, `Y` over
`Spec k` and a morphism `q : W ⟶ V` over `k`, there are nonempty integral affine schemes `A`, `B`, a
dominant morphism `g : A ⟶ B`, a morphism `f : M_W ⟶ M_V` of the selected coarse spaces with dense
image on points and `π_W ≫ f ≅ q ≫ π_V`, and representable open immersions `jA : h_A ⟶ M_W`,
`jB : h_B ⟶ M_V` of dense image on points with `jB ∘ g = f ∘ jA`, such that the function field
`κ(A)` has dimension `d` over `κ(B)` through `g`. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree"]
def HasCoarseDegree {k : Type u} [Field k] {X Y : StackOver (Spec (CommRingCat.of k))}
    (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (q : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y)) (d : ℕ) : Prop :=
  let a := selectedCoarseDenseAffineOpen X W
  let b := selectedCoarseDenseAffineOpen Y V
  ∃ (A B : Scheme.{u}) (g : A ⟶ B) (_ : AlgebraicGeometry.IsIntegral A) (_ : AlgebraicGeometry.IsIntegral B) (_ : IsDominant g)
    (f : a.1 ⟶ b.1) (jA : yoneda.obj A ⟶ a.1.left.obj) (jB : yoneda.obj B ⟶ b.1.left.obj),
    DenseRange (Points.map f.left.hom) ∧
    Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
      (q.left.vcomp b.2.1.left)) ∧
    IsAffine A ∧ Nonempty A ∧ IsAffine B ∧ Nonempty B ∧
    (@IsOpenImmersion).presheaf jA ∧ DenseRange (Points.map jA) ∧
    (@IsOpenImmersion).presheaf jB ∧ DenseRange (Points.map jB) ∧
    yoneda.map g ≫ jB = jA ≫ f.left.hom ∧
    (letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
      Module.finrank B.functionField A.functionField = d)

end HodgeAtoms.Stack
