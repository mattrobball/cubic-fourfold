module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stack_product_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stack_product_dimension
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- **The product of two smooth stacks.** Two smooth algebraic stacks `A` and `B` over a field, of
dimensions `a` and `b`, have a product `D`: it is a smooth algebraic stack of dimension `a + b`, and two
maps to `A` and to `B` give a map to `D`. -/
theorem exists_stackProduct {K : Type} [Field K] {A B : StackOver (Spec (CommRingCat.of K))} {a b : ℤ}
    (hA : SmoothAlgebraicStackOfDimension A a) (hB : SmoothAlgebraicStackOfDimension B b) :
    ∃ (D : StackOver (Spec (CommRingCat.of K))) (u : StackOver.Hom D A) (v : StackOver.Hom D B),
      SmoothAlgebraicStackOfDimension D (a + b) ∧ IsTwoCartesian u.left v.left A.toBase B.toBase ∧
      ∀ (X : StackOver (Spec (CommRingCat.of K))) (p : StackOver.Hom X A) (q : StackOver.Hom X B),
        ∃ k : StackOver.Hom X D,
          Nonempty (Cell(X.X, A.X; p.left, k.left.vcomp u.left)) ∧
          Nonempty (Cell(X.X, B.X; q.left, k.left.vcomp v.left)) := by
  let S : Scheme.{0} := Spec (CommRingCat.of K)
  let pt : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S)⟩
  let fA : StackOver.Hom A pt := Over.homMk A.toBase (Category.comp_id _)
  let fB : StackOver.Hom B pt := Over.homMk B.toBase (Category.comp_id _)
  let D := StackOver.twoFibreProduct fA fB
  let u : StackOver.Hom D A := StackOver.twoFibreProductFst fA fB
  let v : StackOver.Hom D B := StackOver.twoFibreProductSnd fA fB
  have halg : IsAlgebraicStack D.X :=
    twoFibreProduct_isAlgebraicStack A.toBase B.toBase hA.1 (schemeStack_isAlgebraicStack S) hB.1
  have hsm : IsSmoothOver D := isSmoothOver_twoFibreProduct_point hA.2.1 hB.2.1
  have hdim : ∀ x : GeometricPoint D.X, HasDimensionAt D x (a + b) :=
    fun x => hasDimensionAt_twoFibreProduct_point hA hB x
  have hcart : IsTwoCartesian u.left v.left A.toBase B.toBase := by
    refine ⟨{ isGroupoidValued_source := A.X.isGroupoid
              isGroupoidValued_target := (schemeStack S).isGroupoid
              isGroupoidValued_base := B.X.isGroupoid
              apex := D.X.toSchPseudofunctor
              fst := TauCeti.Stack.twoFiberProduct.fst.{1, 0} A.toBase B.toBase
              snd := TauCeti.Stack.twoFiberProduct.snd.{1, 0} A.toBase B.toBase
              comm := twoFibreProductComm.{0, 1} A.toBase B.toBase
              isEquivalence := fun T => by
                have h := twoFibreProductStack_square_isEquivalence A.toBase B.toBase T.unop
                convert h using 6
                all_goals first | rfl | (ext; simp [Pseudofunctor.StrongTrans.isoApp_hom]) }, rfl, HEq.rfl, HEq.rfl⟩
  refine ⟨D, u, v, ⟨halg, hsm, hdim⟩, hcart, fun X p q => ?_⟩
  have h : p.left.vcomp A.toBase = q.left.vcomp B.toBase := (Over.w p).trans (Over.w q).symm
  let θ := eqToIso (C := X.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) h
  let l : StackInGroupoids.Hom X.X D.X :=
    twoFibreProductLift.{0, 1} A.toBase B.toBase p.left q.left θ
  have e₁ : Cell(X.X, A.X; l.vcomp u.left, p.left) :=
    twoFibreProductLift_fstIso.{0, 1} A.toBase B.toBase p.left q.left θ
  have e₂ : Cell(X.X, B.X; l.vcomp v.left, q.left) :=
    twoFibreProductLift_sndIso.{0, 1} A.toBase B.toBase p.left q.left θ
  have hl : l.vcomp D.toBase = X.toBase := by
    have h₁ : (l.vcomp u.left).vcomp A.toBase = p.left.vcomp A.toBase :=
      hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e₁ A.toBase)
    exact (congrArg (fun k => l.vcomp k) (Over.w u).symm).trans
      ((vcomp_assoc_schemeStack l u.left A.toBase).trans (h₁.trans (Over.w p)))
  exact ⟨Over.homMk l hl, ⟨e₁.symm⟩, ⟨e₂.symm⟩⟩

end HodgeAtoms.Stack
