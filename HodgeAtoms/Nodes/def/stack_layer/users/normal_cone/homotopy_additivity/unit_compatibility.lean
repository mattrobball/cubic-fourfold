module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.homotopy_isomorphism

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.homotopy_additivity.epsilon_phi_zero

public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- A homotopy identifies the two comparisons out of a trivialized object if they
carry the distinguished zero to the images of the same source zero. -/
private theorem QuotientObject.homotopyIso_comp_of_zero_sections
    {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    {φ₀ ψ₀ : A.over U ⟶ A'.over U} {φ₁ ψ₁ : B.over U ⟶ B'.over U}
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (comm' : ((J.overPullback AddCommGrpCat U).map d) ≫ ψ₁ =
      ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (k : B.over U ⟶ A'.over U)
    (hk₀ : ((J.overPullback AddCommGrpCat U).map d) ≫ k = ψ₀ - φ₀)
    (hk₁ : k ≫ ((J.overPullback AddCommGrpCat U).map d') = ψ₁ - φ₁)
    {x : sliceQuotientObjects J A B d U} {y : sliceQuotientObjects J A' B' d' U}
    (e : QuotientObject.Trivialization J A B d U x 0)
    (e' : QuotientObject.Trivialization J A' B' d' U y 0)
    (a : y ⟶ (QuotientObject.pushforward φ₀ φ₁ comm).obj x)
    (b : y ⟶ (QuotientObject.pushforward ψ₀ ψ₁ comm').obj x)
    (hEpsφ : ∀ W : Over U, a.toIso.hom.hom.hom.app (op W)
        (e'.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd 0))) =
      (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
        (e.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))))
    (hEpsψ : ∀ W : Over U, b.toIso.hom.hom.hom.app (op W)
        (e'.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd 0))) =
      (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W)
        (e.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0)))) :
    a ≫ (QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom.app x = b := by
  classical
  -- The translation by −k vanishes at the zero section.
  have hθ_zero (W : Over U) :
      ((QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom.app x).toIso.hom.hom.hom.app
          (op W)
          ((x.torsor.toMap
            ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
            (e.iso.hom.hom.hom.app (op W)
              (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0)))) =
        (x.torsor.toMap
          ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W)
          (e.iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))) := by
    let s0 := e.iso.hom.hom.hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))
    have hf : x.toB W s0 = 0 := by
      show x.toB W
        (e.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))) = 0
      have h := e.toB_eq W 0
      rw [h]
      simp
    let tφ := x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)
    let tψ := x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)
    let h := x.homotopyCarrierMap k hk₀
    have hkey : h.hom.hom.app (op W) (tφ.hom.app (op W) s0) =
        (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
          (Multiplicative.ofAdd (-k.hom.app (op W) (x.toB W s0)))) •
          (tψ.hom.app (op W) s0) :=
      congrArg (fun f => f.hom.app (op W) s0)
        (Sheaf.Torsor.toMap_mapLift _ _ : tφ ≫ h.hom = _)
    change h.hom.hom.app (op W) (tφ.hom.app (op W) s0) = tψ.hom.app (op W) s0
    rw [hkey, hf, map_zero, neg_zero, ofAdd_zero, map_one, one_smul]
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.hom_ext
  ext X p
  let z' := e'.iso.hom.hom.hom.app X
    (abelianSheafToGrpSheafObjEquiv (A'.over U) X (Multiplicative.ofAdd 0))
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
    (((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj X) z' p
  show (((QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom.app x).toIso.hom.hom.hom.app X
        (a.toIso.hom.hom.hom.app X p)) =
      (b.toIso.hom.hom.hom.app X p)
  let s0 := e.iso.hom.hom.hom.app X
    (abelianSheafToGrpSheafObjEquiv (A.over U) X (Multiplicative.ofAdd 0))
  have hEφ : a.toIso.hom.hom.hom.app X z' =
      (x.torsor.toMap
        ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app X s0 := hEpsφ X.unop
  have hEψ : b.toIso.hom.hom.hom.app X z' =
      (x.torsor.toMap
        ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app X s0 := hEpsψ X.unop
  have hθ : (((QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom.app x).toIso.hom.hom.hom.app X
        ((x.torsor.toMap
          ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app X s0)) =
        ((x.torsor.toMap
          ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app X s0) := hθ_zero X.unop
  rw [← hg,
    a.toIso.hom.map_smul X g z',
    (((QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom.app x).toIso.hom).map_smul X g
      (a.toIso.hom.hom.hom.app X z'),
    hEφ, hθ,
    b.toIso.hom.map_smul X g z', hEψ]

/-- The homotopy isomorphism commutes with the monoidal unit comparisons. -/
@[blueprint "homotopy_additivity_unit_compatibility"]
theorem QuotientObject.homotopy_additive_unit_compatibility
    {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    {φ₀ ψ₀ : A.over U ⟶ A'.over U} {φ₁ ψ₁ : B.over U ⟶ B'.over U}
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (comm' : ((J.overPullback AddCommGrpCat U).map d) ≫ ψ₁ =
      ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (k : B.over U ⟶ A'.over U)
    (hk₀ : ((J.overPullback AddCommGrpCat U).map d) ≫ k = ψ₀ - φ₀)
    (hk₁ : k ≫ ((J.overPullback AddCommGrpCat U).map d') = ψ₁ - φ₁) :
    let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
    let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
    let S := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))
    let S' := Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A' B' d'))
    letI := M U; letI := M' U; letI := S U; letI := S' U
    letI := Classical.choose
      (QuotientObject.pushforward_local_additive (d := d) (d' := d') U φ₀ φ₀ φ₁ φ₁ comm comm).1
    letI := Classical.choose
      (QuotientObject.pushforward_local_additive (d := d) (d' := d') U ψ₀ ψ₀ ψ₁ ψ₁ comm' comm').1
    Functor.LaxMonoidal.ε (QuotientObject.pushforward φ₀ φ₁ comm) ≫
      (QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom.app
        (𝟙_ (sliceQuotientObjects J A B d U)) =
      Functor.LaxMonoidal.ε (QuotientObject.pushforward ψ₀ ψ₁ comm') := by
  classical
  let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
  let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
  let S := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))
  let S' := Classical.choose (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A' B' d'))
  letI := M U; letI := M' U; letI := S U; letI := S' U
  letI Fφ := Classical.choose
      (QuotientObject.pushforward_local_additive (d := d) (d' := d') U φ₀ φ₀ φ₁ φ₁ comm comm).1
  letI Fψ := Classical.choose
      (QuotientObject.pushforward_local_additive (d := d) (d' := d') U ψ₀ ψ₀ ψ₁ ψ₁ comm' comm').1
  obtain ⟨e, helam⟩ := ((quotientPicardSection_spec J A B d).1 U).2.2.2.1
  obtain ⟨e', helam'⟩ := ((quotientPicardSection_spec J A' B' d').1 U).2.2.2.1
  -- Apply the same zero-section lemma to both unit comparisons.
  have hEpsφ := QuotientObject.homotopy_additive_epsilon_phi_zero (d := d) (d' := d') U comm
    Fφ (Classical.choose_spec (QuotientObject.pushforward_local_additive
      (d := d) (d' := d') U φ₀ φ₀ φ₁ φ₁ comm comm).1) e e' helam helam'
  have hEpsψ := QuotientObject.homotopy_additive_epsilon_phi_zero (d := d) (d' := d') U comm'
    Fψ (Classical.choose_spec (QuotientObject.pushforward_local_additive
      (d := d) (d' := d') U ψ₀ ψ₀ ψ₁ ψ₁ comm' comm').1) e e' helam helam'
  exact QuotientObject.homotopyIso_comp_of_zero_sections U comm comm' k hk₀ hk₁ e e'
    (Functor.LaxMonoidal.ε (QuotientObject.pushforward φ₀ φ₁ comm))
    (Functor.LaxMonoidal.ε (QuotientObject.pushforward ψ₀ ψ₁ comm')) hEpsφ hEpsψ

end HodgeAtoms.Stack
