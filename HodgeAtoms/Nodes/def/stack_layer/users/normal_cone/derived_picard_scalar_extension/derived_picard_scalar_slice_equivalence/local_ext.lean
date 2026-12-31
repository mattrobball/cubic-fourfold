module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSection
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.ofArrow

public section

universe u' v' w t t'

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

open scoped MonoidalCategory

/-- Two morphisms of quotient objects over a slice agree when they agree on a family of torsor
sections which exist locally. -/
@[blueprint "slice_quotient_hom_ext_of_local"]
theorem sliceQuotient_hom_ext_of_local {C' : Type u'} [Category.{v'} C']
    (J' : GrothendieckTopology C')
    [∀ U' : C', HasWeakSheafify (J'.over U') (Type w)]
    [∀ U' : C', (J'.over U').WEqualsLocallyBijective (Type w)]
    (A' B' : Sheaf J' AddCommGrpCat.{w}) (δ' : A' ⟶ B') (U' : C')
    {a b : sliceQuotientObjects J' A' B' δ' U'} {φ ψ : a ⟶ b}
    (T : Over U' → Type t) (hT : ∀ X : Over U', ∃ S ∈ (J'.over U') X,
      ∀ (Z : Over U') (k : Z ⟶ X), S k → Nonempty (T Z))
    (G : ∀ W : Over U', T W → a.torsor.sheaf.obj.obj (op W))
    (htest : ∀ (W : Over U') (p : T W),
      φ.toIso.hom.hom.hom.app (op W) (G W p) = ψ.toIso.hom.hom.hom.app (op W) (G W p)) :
    φ = ψ := by
  apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
  ext X p
  obtain ⟨S, hS, hne⟩ := hT X.unop
  apply (b.torsor.sheaf.property.isSheafFor _ hS).isSeparatedFor.ext
  intro Z k hk
  obtain ⟨q₀⟩ := hne Z k hk
  change b.torsor.sheaf.obj.map k.op (φ.toIso.hom.hom.hom.app X p) =
    b.torsor.sheaf.obj.map k.op (ψ.toIso.hom.hom.hom.app X p)
  rw [← φ.toIso.hom.hom.hom.naturality_apply, ← ψ.toIso.hom.hom.hom.naturality_apply]
  obtain ⟨a0, ha⟩ := MulAction.exists_smul_eq
    (((abelianSheafToGrpSheaf (J'.over U')).obj (A'.over U')).obj.obj (op Z))
    (G Z q₀) (a.torsor.sheaf.obj.map k.op p)
  rw [← ha, φ.toIso.hom.map_smul, ψ.toIso.hom.map_smul, htest Z q₀]

/-- Two morphisms out of a contracted product over a slice agree when they agree on the
contracted sections of two families of sections which exist locally. -/
@[blueprint "slice_quotient_tensor_ext_of_local"]
theorem sliceQuotient_tensor_ext_of_local {C' : Type u'} [Category.{v'} C']
    (J' : GrothendieckTopology C')
    [∀ U' : C', HasWeakSheafify (J'.over U') (Type w)]
    [∀ U' : C', (J'.over U').WEqualsLocallyBijective (Type w)]
    (A' B' : Sheaf J' AddCommGrpCat.{w}) (δ' : A' ⟶ B') (U' : C') :
    letI : MonoidalCategory (sliceQuotientObjects J' A' B' δ' U') :=
      (PicardStackDiagram.ofArrow J' (Arrow.mk δ')).monoidal ⟨op U'⟩
    ∀ {a b z : sliceQuotientObjects J' A' B' δ' U'} {φ ψ : a ⊗ b ⟶ z}
      (T : Over U' → Type t) (T' : Over U' → Type t')
      (_ : ∀ X : Over U', ∃ S ∈ (J'.over U') X,
        ∀ (Z : Over U') (k : Z ⟶ X), S k → Nonempty (T Z))
      (_ : ∀ X : Over U', ∃ S ∈ (J'.over U') X,
        ∀ (Z : Over U') (k : Z ⟶ X), S k → Nonempty (T' Z))
      (G : ∀ W : Over U', T W → a.torsor.sheaf.obj.obj (op W))
      (G' : ∀ W : Over U', T' W → b.torsor.sheaf.obj.obj (op W)),
      (∀ (W : Over U') (p : T W) (q : T' W),
        φ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J' A' B' δ' U' a b W (G W p) (G' W q)) =
          ψ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J' A' B' δ' U' a b W (G W p) (G' W q))) →
      φ = ψ := by
  letI : MonoidalCategory (sliceQuotientObjects J' A' B' δ' U') :=
    (PicardStackDiagram.ofArrow J' (Arrow.mk δ')).monoidal ⟨op U'⟩
  intro a b z φ ψ T T' hT hT' G G' test
  refine sliceQuotient_hom_ext_of_local J' A' B' δ' U' (fun W => T W × T' W) (fun X => ?_)
    (fun W p => quotientPicardSection J' A' B' δ' U' a b W (G W p.1) (G' W p.2))
    (fun W p => test W p.1 p.2)
  obtain ⟨S, hS, hne⟩ := hT X
  obtain ⟨S', hS', hne'⟩ := hT' X
  exact ⟨S ⊓ S', (J'.over U').intersection_covering hS hS', fun Z k hk =>
    ⟨((hne Z k hk.1).some, (hne' Z k hk.2).some)⟩⟩

/-- The sections of the torsor of a quotient object over a slice exist locally. -/
@[blueprint "slice_quotient_sections_local"]
theorem sliceQuotient_sections_local {C' : Type u'} [Category.{v'} C']
    (J' : GrothendieckTopology C')
    [∀ U' : C', HasWeakSheafify (J'.over U') (Type w)]
    [∀ U' : C', (J'.over U').WEqualsLocallyBijective (Type w)]
    (A' B' : Sheaf J' AddCommGrpCat.{w}) (δ' : A' ⟶ B') (U' : C')
    (a : sliceQuotientObjects J' A' B' δ' U') (X : Over U') :
    ∃ S ∈ (J'.over U') X, ∀ (Z : Over U') (k : Z ⟶ X), S k →
      Nonempty (a.torsor.sheaf.obj.obj (op Z)) := by
  refine ⟨_, a.torsor.coversTop X, ?_⟩
  rintro Z k ⟨⟨W0, ⟨p0⟩⟩, ⟨i⟩⟩
  exact ⟨a.torsor.sheaf.obj.map i.op p0⟩

end HodgeAtoms.Stack
