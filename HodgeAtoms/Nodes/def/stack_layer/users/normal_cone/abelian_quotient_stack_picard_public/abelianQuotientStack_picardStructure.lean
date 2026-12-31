module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_picard_inverses_strict_commutativity
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_restriction_strong_monoidal
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.trivialization
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# `[B/A]` is a strictly commutative Picard stack

For a site `(C, J)` and a morphism `d : A ⟶ B` of sheaves of abelian groups, the quotient stack
`abelianQuotientStack J A B d` (objects: TauCeti torsors `P` under `A` with an equivariant map
`f : P → B`) is a stack for `J`; its fibres are strictly commutative Picard groupoids whose tensor
product is the contracted product of torsors (the sheaf quotient of `P × P'` by the antidiagonal
`A`-action), and the restriction functors are monoidal; its restriction to a slice site is the
quotient stack of the restricted sheaves; and the trivial objects `τ_b` satisfy
`τ_b ≅ τ_{b'} ↔ b - b' ∈ d(A(U))`, `Aut τ_b ≅ ker d`, and every object is locally trivial.

This restates, on TauCeti's `Sheaf.Torsor` and for sheaves of abelian groups in any universe `w`,
the project's old `abelian_quotient_stack_picard` (there on the project's own `SheafTorsor`, with
sheaves in universe `max u v`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)





/-- Part (b): the fibres of `[B/A]` are strictly commutative Picard groupoids under the
contracted product, with canonical constraints, and the restriction functors are monoidal. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_picard.picard_structure"]
theorem abelianQuotientStack_picardStructure
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)] :
    ∃ (M : ∀ U : C, MonoidalCategory (sliceQuotientObjects J A B d U))
      (S : ∀ U : C, letI := M U; SymmetricCategory (sliceQuotientObjects J A B d U))
      (μ : ∀ U : C, letI := M U; ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U),
        x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
          (x ⊗ y).torsor.sheaf.obj.obj (op W)),
      (∀ U : C, letI := M U; letI := S U;
        (∀ (x y : sliceQuotientObjects J A B d U) {W W' : Over U} (h : W' ⟶ W)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          (x ⊗ y).torsor.sheaf.obj.map h.op (μ U x y W p q) =
            μ U x y W' (x.torsor.sheaf.obj.map h.op p) (y.torsor.sheaf.obj.map h.op q)) ∧
        (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U) (a : (A.over U).obj.obj (op W))
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          μ U x y W (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) q =
              abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) •
                μ U x y W p q ∧
            μ U x y W p (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • q) =
              abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) •
                μ U x y W p q) ∧
        (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          (x ⊗ y).toB W (μ U x y W p q) =
            (x.toB W p : ((B.over U).obj.obj (op W) : Type w)) + y.toB W q) ∧
        (∃ e : QuotientObject.Trivialization J A B d U (𝟙_ (sliceQuotientObjects J A B d U)) 0,
          ∀ (x : sliceQuotientObjects J A B d U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
            (λ_ x).hom.toIso.hom.hom.hom.app (op W)
                (μ U _ x W (e.iso.hom.hom.hom.app (op W)
                  (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))) p) = p ∧
              (ρ_ x).hom.toIso.hom.hom.hom.app (op W)
                (μ U x _ W p (e.iso.hom.hom.hom.app (op W)
                  (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0)))) = p) ∧
        (∀ (x y z : sliceQuotientObjects J A B d U) (W : Over U)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
            (r : z.torsor.sheaf.obj.obj (op W)),
          (α_ x y z).hom.toIso.hom.hom.hom.app (op W) (μ U (x ⊗ y) z W (μ U x y W p q) r) =
            μ U x (y ⊗ z) W p (μ U y z W q r)) ∧
        (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          (β_ x y).hom.toIso.hom.hom.hom.app (op W) (μ U x y W p q) = μ U y x W q p) ∧
        (∀ x : sliceQuotientObjects J A B d U, ∃ (y : sliceQuotientObjects J A B d U)
            (e : x.torsor.sheaf ≅ y.torsor.sheaf),
          (∀ (W : Over U) (a : (A.over U).obj.obj (op W)) (p : x.torsor.sheaf.obj.obj (op W)),
            e.hom.hom.app (op W)
                (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) =
              abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd (-a)) •
                e.hom.hom.app (op W) p) ∧
          (∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
            y.toB W (e.hom.hom.app (op W) p) = -(x.toB W p : ((B.over U).obj.obj (op W) : Type w))) ∧
          Nonempty (x ⊗ y ≅ 𝟙_ (sliceQuotientObjects J A B d U))) ∧
        (∀ x : sliceQuotientObjects J A B d U, (β_ x x).hom = 𝟙 (x ⊗ x)) ∧
        (∀ {x x' y y' : sliceQuotientObjects J A B d U} (f : x ⟶ x') (g : y ⟶ y')
            (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
            (q : y.torsor.sheaf.obj.obj (op W)),
          (f ⊗ₘ g).toIso.hom.hom.hom.app (op W) (μ U x y W p q) =
            μ U x' y' W (f.toIso.hom.hom.hom.app (op W) p)
              (g.toIso.hom.hom.hom.app (op W) q))) ∧
      (∀ {U V : C} (g : V ⟶ U), letI := M U; letI := M V;
        ∃ F : (QuotientObject.pullbackFunctor J A B d g).Monoidal, letI := F;
          ∀ (x y : sliceQuotientObjects J A B d U) (W : Over V)
            (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
            (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
            (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B d g) x y).toIso.hom.hom.hom.app
                (op W) (μ V _ _ W p q) =
              μ U x y ((Over.map g).obj W) p q) := by
  classical
  refine
    ⟨fun U => Classical.choose (sliceMonoidalContractedProduct J A B d U),
     fun U => Classical.choose (Classical.choose_spec (sliceMonoidalContractedProduct J A B d U)),
     fun U => Classical.choose (Classical.choose_spec
       (Classical.choose_spec (sliceMonoidalContractedProduct J A B d U))),
     fun U => ?_, fun g => ?_⟩
  · beta_reduce
    have hspecAll := Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (sliceMonoidalContractedProduct J A B d U)))
    have hspec := hspecAll.1
    have hinv := slicePicardInversesStrictCommutativity J A B d U
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2,
      hinv.1, hinv.2, hspecAll.2.2⟩
  · beta_reduce
    exact sliceRestrictionStrongMonoidal J A B d g


section SliceRestriction


















end SliceRestriction




end HodgeAtoms.Stack

end

public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)

/-- The section maps selected by `abelianQuotientStack_picardStructure`, with target
the tensor of the monoidal structure selected by the same witness.
Their compatibility laws are available in `quotientPicardSection_spec`. -/
@[blueprint "HodgeAtoms.Stack.quotientPicardSection"]
noncomputable def quotientPicardSection
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)] (U : C) :
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      Classical.choose (abelianQuotientStack_picardStructure J A B d) U;
      ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U),
        x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
          (x ⊗ y).torsor.sheaf.obj.obj (op W) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A B d))) U

/-- Compatibility with statements that still refer directly to the existential witness. -/
theorem quotientPicardSection_eq_choose
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)] (U : C) :
    quotientPicardSection J A B d U =
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (abelianQuotientStack_picardStructure J A B d))) U := by
  rfl

/-- The selected section maps satisfy the fibre and restriction laws of the Picard structure. -/
theorem quotientPicardSection_spec
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)] :
    let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
    let S := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))
    let μ := quotientPicardSection J A B d;
      (∀ U : C, letI := M U; letI := S U;
        (∀ (x y : sliceQuotientObjects J A B d U) {W W' : Over U} (h : W' ⟶ W)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          (x ⊗ y).torsor.sheaf.obj.map h.op (μ U x y W p q) =
            μ U x y W' (x.torsor.sheaf.obj.map h.op p) (y.torsor.sheaf.obj.map h.op q)) ∧
        (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U) (a : (A.over U).obj.obj (op W))
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          μ U x y W (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) q =
              abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) •
                μ U x y W p q ∧
            μ U x y W p (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • q) =
              abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) •
                μ U x y W p q) ∧
        (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          (x ⊗ y).toB W (μ U x y W p q) =
            (x.toB W p : ((B.over U).obj.obj (op W) : Type w)) + y.toB W q) ∧
        (∃ e : QuotientObject.Trivialization J A B d U (𝟙_ (sliceQuotientObjects J A B d U)) 0,
          ∀ (x : sliceQuotientObjects J A B d U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
            (λ_ x).hom.toIso.hom.hom.hom.app (op W)
                (μ U _ x W (e.iso.hom.hom.hom.app (op W)
                  (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))) p) = p ∧
              (ρ_ x).hom.toIso.hom.hom.hom.app (op W)
                (μ U x _ W p (e.iso.hom.hom.hom.app (op W)
                  (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0)))) = p) ∧
        (∀ (x y z : sliceQuotientObjects J A B d U) (W : Over U)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
            (r : z.torsor.sheaf.obj.obj (op W)),
          (α_ x y z).hom.toIso.hom.hom.hom.app (op W) (μ U (x ⊗ y) z W (μ U x y W p q) r) =
            μ U x (y ⊗ z) W p (μ U y z W q r)) ∧
        (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
            (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          (β_ x y).hom.toIso.hom.hom.hom.app (op W) (μ U x y W p q) = μ U y x W q p) ∧
        (∀ x : sliceQuotientObjects J A B d U, ∃ (y : sliceQuotientObjects J A B d U)
            (e : x.torsor.sheaf ≅ y.torsor.sheaf),
          (∀ (W : Over U) (a : (A.over U).obj.obj (op W)) (p : x.torsor.sheaf.obj.obj (op W)),
            e.hom.hom.app (op W)
                (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) =
              abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd (-a)) •
                e.hom.hom.app (op W) p) ∧
          (∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
            y.toB W (e.hom.hom.app (op W) p) = -(x.toB W p : ((B.over U).obj.obj (op W) : Type w))) ∧
          Nonempty (x ⊗ y ≅ 𝟙_ (sliceQuotientObjects J A B d U))) ∧
        (∀ x : sliceQuotientObjects J A B d U, (β_ x x).hom = 𝟙 (x ⊗ x)) ∧
        (∀ {x x' y y' : sliceQuotientObjects J A B d U} (f : x ⟶ x') (g : y ⟶ y')
            (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
            (q : y.torsor.sheaf.obj.obj (op W)),
          (f ⊗ₘ g).toIso.hom.hom.hom.app (op W) (μ U x y W p q) =
            μ U x' y' W (f.toIso.hom.hom.hom.app (op W) p)
              (g.toIso.hom.hom.hom.app (op W) q))) ∧
      (∀ {U V : C} (g : V ⟶ U), letI := M U; letI := M V;
        ∃ F : (QuotientObject.pullbackFunctor J A B d g).Monoidal, letI := F;
          ∀ (x y : sliceQuotientObjects J A B d U) (W : Over V)
            (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
            (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
            (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B d g) x y).toIso.hom.hom.hom.app
                (op W) (μ V _ _ W p q) =
              μ U x y ((Over.map g).obj W) p q) := by
  delta quotientPicardSection
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A B d)))

end HodgeAtoms.Stack
