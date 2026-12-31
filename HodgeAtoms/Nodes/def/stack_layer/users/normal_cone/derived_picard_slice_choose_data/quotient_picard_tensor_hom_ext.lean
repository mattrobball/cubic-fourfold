module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.ofArrow

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

/-- Two morphisms out of a contracted product in a restricted quotient fibre
agree when they agree on every contracted-product section: torsor sections
exist locally (the torsors cover the top sieve), contracted-product sections
are locally jointly surjective, and torsor maps are separated and
equivariant. -/
@[blueprint "quotient_picard_tensor_hom_ext"]
theorem quotientPicard_tensorHomExt
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (V : Over U) :
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
    ∀ {a b z : sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V} {φ ψ : a ⊗ b ⟶ z},
      (∀ (W : Over V) (p : a.torsor.sheaf.obj.obj (op W))
        (q : b.torsor.sheaf.obj.obj (op W)),
        φ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U)
              ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V a b W p q) =
          ψ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U)
              ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V a b W p q)) →
      φ = ψ := by
  letI : MonoidalCategory
      (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
  intro a b z φ ψ test
  have local_hom_ext : ∀ {a' b' : sliceQuotientObjects (J.over U) (d.left.over U)
        (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V}
      {φ' ψ' : a' ⟶ b'}
      (S : ∀ W : Over V, Sieve W)
      (hS : ∀ W, S W ∈ ((J.over U).over V) W)
      (test' : ∀ {W Z : Over V} (k : Z ⟶ W), S W k →
        ∃ p : a'.torsor.sheaf.obj.obj (op Z),
          φ'.toIso.hom.hom.hom.app (op Z) p = ψ'.toIso.hom.hom.hom.app (op Z) p),
      φ' = ψ' := by
    intro a' b' φ' ψ' S hS test'
    apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
    ext X p
    apply (b'.torsor.sheaf.property.isSheafFor _ (hS X.unop)).isSeparatedFor.ext
    intro Z k hk
    change b'.torsor.sheaf.obj.map k.op (φ'.toIso.hom.hom.hom.app X p) =
      b'.torsor.sheaf.obj.map k.op (ψ'.toIso.hom.hom.hom.app X p)
    rw [← φ'.toIso.hom.hom.hom.naturality_apply, ← ψ'.toIso.hom.hom.hom.naturality_apply]
    obtain ⟨q, hq⟩ := test' k hk
    obtain ⟨a0, ha⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf ((J.over U).over V)).obj
        ((d.left.over U).over V)).obj.obj (op Z))
      q (a'.torsor.sheaf.obj.map k.op p)
    change φ'.toIso.hom.hom.hom.app (op Z) q = ψ'.toIso.hom.hom.hom.app (op Z) q at hq
    rw [← ha, φ'.toIso.hom.map_smul, ψ'.toIso.hom.map_smul, hq]
  apply local_hom_ext (S := fun W =>
    Sieve.ofObjects (fun i : {i : Over V //
      Nonempty (a.torsor.sheaf.obj.obj (op i))} => i.val) W ⊓
    Sieve.ofObjects (fun i : {i : Over V //
      Nonempty (b.torsor.sheaf.obj.obj (op i))} => i.val) W)
  · intro W
    exact ((J.over U).over V).intersection_covering (a.torsor.coversTop W)
      (b.torsor.coversTop W)
  · rintro W Z k ⟨⟨⟨X1, ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨Y2, ⟨q⟩⟩, ⟨j⟩⟩⟩
    exact ⟨quotientPicardSection (J.over U) (d.left.over U) (d.right.over U)
      ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V a b Z
      (a.torsor.sheaf.obj.map i.op p) (b.torsor.sheaf.obj.map j.op q), test Z _ _⟩

end HodgeAtoms.Stack
