module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.sum_unit_zero_iso
import Mathlib.CategoryTheory.Monoidal.Category

public section

universe w v u

open CategoryTheory Opposite
open MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- The comparison from the zero-square and `φ` push-forwards to the sum-square push-forward is
the normalized zero comparison followed by the left unitor and transport along the inverse of
the equality between the sum-square and `φ` push-forward functors. -/
@[blueprint "def.stack_layer.users.normal_cone.sum_unit_left_source_transport"]
theorem QuotientObject.pushforward_zero_add_section_transport
    {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    (φ₀ : A.over U ⟶ A'.over U) (φ₁ : B.over U ⟶ B'.over U)
    (c₀ : ((J.overPullback AddCommGrpCat U).map d) ≫ (0 + φ₁) =
      (0 + φ₀) ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (c₁ : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (hpushforward_eq : QuotientObject.pushforward (J := J.over U) (0 + φ₀) (0 + φ₁) c₀ =
      QuotientObject.pushforward φ₀ φ₁ c₁)
    (x : sliceQuotientObjects J A B d U)
    (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) :
    let restrict := J.overPullback AddCommGrpCat U
    letI := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
    let z := (Classical.choice (QuotientObject.pushforward_sum_unit_zero_iso
      (d := d) (d' := d') U)).val
    let μ' := Classical.choose (Classical.choose_spec (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A' B' d'))) U
    let Fzero := QuotientObject.pushforward (J := J.over U)
      (restrict.map (0 : A ⟶ A')) (restrict.map (0 : B ⟶ B'))
      (restrict.map_commSq (CommSq.mk (f := d) (g := (0 : A ⟶ A'))
        (h := (0 : B ⟶ B')) (i := d') (by simp))).w
    let Fsum := QuotientObject.pushforward (J := J.over U) (0 + φ₀) (0 + φ₁) c₀
    let Fphi := QuotientObject.pushforward (J := J.over U) φ₀ φ₁ c₁
    let h : Fsum = Fphi := hpushforward_eq
    let transportToSum := (eqToIso h).inv.app x
    let unitReduction := (z.hom.app x ⊗ₘ 𝟙 (Fphi.obj x)) ≫ (λ_ (Fphi.obj x)).hom
    let candidateInverse := fun s =>
      transportToSum.toIso.hom.hom.hom.app (op W)
        (unitReduction.toIso.hom.hom.hom.app (op W) s)
    candidateInverse (μ' (Fzero.obj x) (Fphi.obj x) W
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            (restrict.map (0 : A ⟶ A')))).hom.app (op W) p)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)) =
    abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
      (Multiplicative.ofAdd (0 + 0)) •
        (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (0 + φ₀))).hom.app (op W) p := by
  classical
  intro restrict z μ' Fzero Fsum Fphi h transportToSum unitReduction candidateInverse
  letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
    (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
  rcases (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A' B' d')))).1 U with
    ⟨_, _, _, unitLaw, _, _, _, _, hTensorMap⟩
  let e := Classical.choose unitLaw
  have hunit := Classical.choose_spec unitLaw
  have hz := (Classical.choice (QuotientObject.pushforward_sum_unit_zero_iso
    (d := d) (d' := d') U)).property
  have h1 : abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd 0) = 1 := by
    rw [ofAdd_zero, map_one]
  have hz0 := hz x W p 0
  have hsmul : abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd 0) •
      (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (restrict.map (0 : A ⟶ A')))).hom.app (op W) p =
      (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (restrict.map (0 : A ⟶ A')))).hom.app (op W) p := by
    rw [h1, one_smul]
  have hza : (z.hom.app x).toIso.hom.hom.hom.app (op W)
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (restrict.map (0 : A ⟶ A')))).hom.app (op W) p) =
      e.iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd 0)) :=
    (congrArg ((z.hom.app x).toIso.hom.hom.hom.app (op W)) hsmul.symm).trans hz0
  have hmain : unitReduction.toIso.hom.hom.hom.app (op W)
      (μ' (Fzero.obj x) (Fphi.obj x) W
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (restrict.map (0 : A ⟶ A')))).hom.app (op W) p)
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          φ₀)).hom.app (op W) p)) =
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        φ₀)).hom.app (op W) p) := by
    change (λ_ (Fphi.obj x)).hom.toIso.hom.hom.hom.app (op W)
      (((z.hom.app x ⊗ₘ 𝟙 (Fphi.obj x))).toIso.hom.hom.hom.app (op W)
        ((Classical.choose (Classical.choose_spec (Classical.choose_spec
          (abelianQuotientStack_picardStructure J A' B' d')))) U
          ((QuotientObject.pushforward (J := J.over U)
            ((J.overPullback AddCommGrpCat U).map (0 : A ⟶ A'))
            ((J.overPullback AddCommGrpCat U).map (0 : B ⟶ B'))
            (((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk (f := d) (g := (0 : A ⟶ A'))
              (h := (0 : B ⟶ B')) (i := d') (by simp))).w)).obj x)
          (Fphi.obj x) W
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            (restrict.map (0 : A ⟶ A')))).hom.app (op W) p)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            φ₀)).hom.app (op W) p))) = _
    erw [hTensorMap (z.hom.app x) (𝟙 (Fphi.obj x)) W _ _]
    change (λ_ (Fphi.obj x)).hom.toIso.hom.hom.hom.app (op W)
      ((Classical.choose (Classical.choose_spec (Classical.choose_spec
        (abelianQuotientStack_picardStructure J A' B' d')))) U (𝟙_ (sliceQuotientObjects J A' B' d' U))
        (Fphi.obj x) W
        ((z.hom.app x).toIso.hom.hom.hom.app (op W)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            (restrict.map (0 : A ⟶ A')))).hom.app (op W) p))
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          φ₀)).hom.app (op W) p)) = _
    rw [hza]
    exact (hunit (Fphi.obj x) W _).1
  have hφ' : (abelianSheafToGrpSheaf (J.over U)).map φ₀ =
      (abelianSheafToGrpSheaf (J.over U)).map (0 + φ₀) :=
    congrArg _ (zero_add φ₀).symm
  have eqToHom_sheaf : ∀ {y z : sliceQuotientObjects J A' B' d' U} (h : y = z),
      (eqToHom h).toIso.hom.hom =
        eqToHom (congrArg (fun o : sliceQuotientObjects J A' B' d' U => o.torsor.sheaf) h) := by
    intro y z h
    cases h
    rfl
  have s1 : transportToSum.toIso.hom.hom = ((eqToIso h).inv.app x).toIso.hom.hom := rfl
  have s2 : ((eqToIso h).inv.app x).toIso.hom.hom = ((eqToHom h.symm).app x).toIso.hom.hom := rfl
  have e3 := eqToHom_app h.symm x
  have s3 : ((eqToHom h.symm).app x).toIso.hom.hom =
      (eqToHom (Functor.congr_obj h.symm x)).toIso.hom.hom :=
    congrArg (fun η => η.toIso.hom.hom) e3
  have s4 : (eqToHom (Functor.congr_obj h.symm x)).toIso.hom.hom =
      eqToHom (congrArg (fun o : sliceQuotientObjects J A' B' d' U => o.torsor.sheaf)
        (Functor.congr_obj h.symm x)) := eqToHom_sheaf _
  have s5 : eqToHom (congrArg (fun o : sliceQuotientObjects J A' B' d' U => o.torsor.sheaf)
        (Functor.congr_obj h.symm x)) =
      eqToHom (congrArg (fun ρ => (x.torsor.map ρ).sheaf) hφ') :=
    congrArg eqToHom (proof_irrel _ _)
  have hτs : transportToSum.toIso.hom.hom =
      eqToHom (congrArg (fun ρ => (x.torsor.map ρ).sheaf) hφ') :=
    s1.trans (s2.trans (s3.trans (s4.trans s5)))
  have key : ∀ (m) (h : (abelianSheafToGrpSheaf (J.over U)).map φ₀ = m),
      x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀) ≫
        eqToHom (congrArg (fun ρ => (x.torsor.map ρ).sheaf) h) =
      x.torsor.toMap m := by
    intro m h
    cases h
    exact Category.comp_id _
  have hcore : x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀) ≫
        transportToSum.toIso.hom.hom =
      x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (0 + φ₀)) := by
    rw [hτs]
    exact key _ hφ'
  have hτsec : transportToSum.toIso.hom.hom.hom.app (op W)
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p) =
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (0 + φ₀))).hom.app (op W) p) := by
    have happ := congrArg (fun k => k.hom.app (op W) p) hcore
    change transportToSum.toIso.hom.hom.hom.app (op W)
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p) =
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (0 + φ₀))).hom.app (op W) p) at happ
    exact happ
  show transportToSum.toIso.hom.hom.hom.app (op W)
    (unitReduction.toIso.hom.hom.hom.app (op W)
      (μ' (Fzero.obj x) (Fphi.obj x) W
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (restrict.map (0 : A ⟶ A')))).hom.app (op W) p)
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          φ₀)).hom.app (op W) p))) =
    abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
      (Multiplicative.ofAdd (0 + 0)) •
        (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (0 + φ₀))).hom.app (op W) p
  rw [hmain]
  rw [hτsec]
  rw [zero_add (0 : (A'.over U).obj.obj (op W)), h1]
  exact (one_smul _ _).symm

end HodgeAtoms.Stack
