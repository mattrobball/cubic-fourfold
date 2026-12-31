module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSection
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.ofArrow

public section

universe u' v' w

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

open scoped MonoidalCategory

/-- Two morphisms between quotient objects over a slice agree when they agree on all
torsor sections: torsor sections exist locally, and torsor maps are separated and
equivariant. -/
theorem scalarSliceHomExt {C' : Type u'} [Category.{v'} C'] (J' : GrothendieckTopology C')
    [∀ U' : C', HasWeakSheafify (J'.over U') (Type w)]
    [∀ U' : C', (J'.over U').WEqualsLocallyBijective (Type w)]
    (A' B' : Sheaf J' AddCommGrpCat.{w}) (δ' : A' ⟶ B') (U' : C')
    {a b : sliceQuotientObjects J' A' B' δ' U'} {φ ψ : a ⟶ b}
    (htest : ∀ (W : Over U') (p : a.torsor.sheaf.obj.obj (op W)),
      φ.toIso.hom.hom.hom.app (op W) p = ψ.toIso.hom.hom.hom.app (op W) p) :
    φ = ψ := by
  apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
  ext X p
  apply (b.torsor.sheaf.property.isSheafFor _ (a.torsor.coversTop X.unop)).isSeparatedFor.ext
  rintro Z k ⟨⟨W0, ⟨p0⟩⟩, ⟨i⟩⟩
  change b.torsor.sheaf.obj.map k.op (φ.toIso.hom.hom.hom.app X p) =
    b.torsor.sheaf.obj.map k.op (ψ.toIso.hom.hom.hom.app X p)
  rw [← φ.toIso.hom.hom.hom.naturality_apply, ← ψ.toIso.hom.hom.hom.naturality_apply]
  let q := a.torsor.sheaf.obj.map i.op p0
  have hq : φ.toIso.hom.hom.hom.app (op Z) q = ψ.toIso.hom.hom.hom.app (op Z) q :=
    htest Z q
  obtain ⟨a0, ha⟩ := MulAction.exists_smul_eq
    (((abelianSheafToGrpSheaf (J'.over U')).obj (A'.over U')).obj.obj (op Z))
    q (a.torsor.sheaf.obj.map k.op p)
  rw [← ha, φ.toIso.hom.map_smul, ψ.toIso.hom.map_smul, hq]

/-- Two morphisms out of a contracted product over a slice agree when they agree on
every contracted-product section. -/
theorem scalarSliceTensorExt {C' : Type u'} [Category.{v'} C'] (J' : GrothendieckTopology C')
    [∀ U' : C', HasWeakSheafify (J'.over U') (Type w)]
    [∀ U' : C', (J'.over U').WEqualsLocallyBijective (Type w)]
    (A' B' : Sheaf J' AddCommGrpCat.{w}) (δ' : A' ⟶ B') (U' : C') :
    letI : MonoidalCategory (sliceQuotientObjects J' A' B' δ' U') :=
      (PicardStackDiagram.ofArrow J' (Arrow.mk δ')).monoidal ⟨op U'⟩
    ∀ {a b z : sliceQuotientObjects J' A' B' δ' U'} {φ ψ : a ⊗ b ⟶ z},
      (∀ (W : Over U') (p : a.torsor.sheaf.obj.obj (op W))
        (q : b.torsor.sheaf.obj.obj (op W)),
        φ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J' A' B' δ' U' a b W p q) =
          ψ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J' A' B' δ' U' a b W p q)) →
      φ = ψ := by
  letI : MonoidalCategory (sliceQuotientObjects J' A' B' δ' U') :=
    (PicardStackDiagram.ofArrow J' (Arrow.mk δ')).monoidal ⟨op U'⟩
  intro a b z φ ψ test
  apply scalarSliceHomExt J' A' B' δ' U'
  intro W r
  have hS := (J'.over U').intersection_covering (a.torsor.coversTop W)
    (b.torsor.coversTop W)
  apply (z.torsor.sheaf.property.isSheafFor _ hS).isSeparatedFor.ext
  rintro Z k ⟨⟨⟨X1, ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨Y2, ⟨q⟩⟩, ⟨j⟩⟩⟩
  rw [← φ.toIso.hom.hom.hom.naturality_apply, ← ψ.toIso.hom.hom.hom.naturality_apply]
  let p' := a.torsor.sheaf.obj.map i.op p
  let q' := b.torsor.sheaf.obj.map j.op q
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
    (((abelianSheafToGrpSheaf (J'.over U')).obj (A'.over U')).obj.obj (op Z))
    (quotientPicardSection J' A' B' δ' U' a b Z p' q')
    ((a ⊗ b).torsor.sheaf.obj.map k.op r)
  rw [← hg, φ.toIso.hom.map_smul, ψ.toIso.hom.map_smul]
  exact congrArg (g • ·) (test Z p' q')

end HodgeAtoms.Stack
