module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.PreTorsor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso

public noncomputable section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

/-- A transparent name for the contracted-product laws on a quotient stack fibre.
It packages the laws shared by the construction, inversion, and restriction proofs. -/
@[blueprint "slice_contracted_product_laws"]
abbrev SliceContractedProductLaws {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) (U : C)
    [HasWeakSheafify (J.over U) (Type w)] [(J.over U).WEqualsLocallyBijective (Type w)]
    (M : MonoidalCategory (sliceQuotientObjects J A B d U))
    (S : letI := M; SymmetricCategory (sliceQuotientObjects J A B d U))
    (μ : letI := M; ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W)) : Prop :=
  (letI := M
   letI := S
   (∀ (x y : sliceQuotientObjects J A B d U) {W W' : Over U} (h : W' ⟶ W)
       (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
     (x ⊗ y).torsor.sheaf.obj.map h.op (μ x y W p q) =
       μ x y W' (x.torsor.sheaf.obj.map h.op p) (y.torsor.sheaf.obj.map h.op q)) ∧
   (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
       (a : (A.over U).obj.obj (op W))
       (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
     μ x y W (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p)
         q =
       abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) •
         μ x y W p q ∧
     μ x y W p
         (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • q) =
       abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) •
         μ x y W p q) ∧
   (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
       (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
     (x ⊗ y).toB W (μ x y W p q) =
       (x.toB W p : ((B.over U).obj.obj (op W) : Type w)) + y.toB W q) ∧
   (∃ e : QuotientObject.Trivialization J A B d U
       (𝟙_ (sliceQuotientObjects J A B d U)) 0,
     ∀ (x : sliceQuotientObjects J A B d U) (W : Over U)
         (p : x.torsor.sheaf.obj.obj (op W)),
       (λ_ x).hom.toIso.hom.hom.hom.app (op W)
           (μ _ x W (e.iso.hom.hom.hom.app (op W)
             (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
               (Multiplicative.ofAdd 0))) p) = p ∧
         (ρ_ x).hom.toIso.hom.hom.hom.app (op W)
           (μ x _ W p (e.iso.hom.hom.hom.app (op W)
             (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
               (Multiplicative.ofAdd 0)))) = p) ∧
   (∀ (x y z : sliceQuotientObjects J A B d U) (W : Over U)
       (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
       (r : z.torsor.sheaf.obj.obj (op W)),
     (α_ x y z).hom.toIso.hom.hom.hom.app (op W) (μ (x ⊗ y) z W (μ x y W p q) r) =
       μ x (y ⊗ z) W p (μ y z W q r)) ∧
   (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
       (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
     (β_ x y).hom.toIso.hom.hom.hom.app (op W) (μ x y W p q) = μ y x W q p)) ∧
  (∀ (x y : sliceQuotientObjects J A B d U)
      (T : Sheaf (J.over U) (Type w))
      (ν : ∀ W : Over U,
        x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
          T.obj.obj (op W)),
    (∀ {W W' : Over U} (hW : W' ⟶ W)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      T.obj.map hW.op (ν W p q) =
        ν W' (x.torsor.sheaf.obj.map hW.op p) (y.torsor.sheaf.obj.map hW.op q)) →
    (∀ (W : Over U) (a : (A.over U).obj.obj (op W))
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      ν W (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p)
          q =
        ν W p
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • q)) →
    ∃! φ : (x ⊗ y).torsor.sheaf ⟶ T,
      ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
        (q : y.torsor.sheaf.obj.obj (op W)),
        φ.hom.app (op W) (μ x y W p q) = ν W p q) ∧
  (∀ {x x' y y' : sliceQuotientObjects J A B d U} (φ : x ⟶ x') (ψ : y ⟶ y')
      (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
      (q : y.torsor.sheaf.obj.obj (op W)),
    (φ ⊗ₘ ψ).toIso.hom.hom.hom.app (op W) (μ x y W p q) =
      μ x' y' W (φ.toIso.hom.hom.hom.app (op W) p)
        (ψ.toIso.hom.hom.hom.app (op W) q))

end HodgeAtoms.Stack
