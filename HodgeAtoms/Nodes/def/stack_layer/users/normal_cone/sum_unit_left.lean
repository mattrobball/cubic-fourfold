module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.sum_unit_zero_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity.sum_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.sum_unit_left_source_transport

@[expose] public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

set_option maxHeartbeats 400000 in
/-- The chosen sum isomorphism has the left unit law for the normalized zero-map isomorphism. -/
@[blueprint "def.stack_layer.users.normal_cone.sum_unit_left"]
theorem QuotientObject.pushforward_sum_unit_left {d : A ⟶ B} {d' : A' ⟶ B'} (U : C) :
    letI := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
    let restrict := J.overPullback AddCommGrpCat U
    let z := (Classical.choice (QuotientObject.pushforward_sum_unit_zero_iso
      (d := d) (d' := d') U)).val
    ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d')
      (x : sliceQuotientObjects J A B d U),
    let er := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
      (restrict.map φ₀) 0 (restrict.map φ₁) 0
      (restrict.map_commSq (CommSq.mk h)).w (by simp)).2
    let el := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
      0 (restrict.map φ₀) 0 (restrict.map φ₁)
      (by simp) (restrict.map_commSq (CommSq.mk h)).w).2
    (el.hom.app x ≫ (z.hom.app x ⊗ₘ 𝟙 _) ≫ (λ_ _).hom =
      eqToHom (by simp only [zero_add]; rfl)) := by
  classical
  intro restrict z φ₀ φ₁ h x er el
  letI := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
  let Fzero := QuotientObject.pushforward (J := J.over U)
    (restrict.map (0 : A ⟶ A')) (restrict.map (0 : B ⟶ B'))
    (restrict.map_commSq (CommSq.mk (f := d) (g := (0 : A ⟶ A'))
      (h := (0 : B ⟶ B')) (i := d') (by simp))).w
  let Fphi := QuotientObject.pushforward (J := J.over U)
    (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk h)).w
  let commPhi := (restrict.map_commSq (CommSq.mk h)).w
  let commZero : restrict.map d ≫ 0 = 0 ≫ restrict.map d' := by simp
  have commSum : restrict.map d ≫ (0 + restrict.map φ₁) =
      (0 + restrict.map φ₀) ≫ restrict.map d' := by
    rw [Preadditive.comp_add, Preadditive.add_comp, commZero, commPhi]
  let Fsum := QuotientObject.pushforward (J := J.over U)
    (0 + restrict.map φ₀) (0 + restrict.map φ₁)
    commSum
  let hsource : Fsum = Fphi := by
    dsimp [Fsum, Fphi]
    simp only [zero_add]
  let L : (Fzero.prod' Fphi) ⋙ tensor (sliceQuotientObjects J A' B' d' U) ≅ Fphi :=
    NatIso.ofComponents
      (fun y => asIso ((z.hom.app y ⊗ₘ 𝟙 _) ≫ (λ_ _).hom))
      (by
        intro y y' f
        dsimp
        rw [← Category.assoc, CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom]
        simp [Category.assoc]
        calc
          (z.hom.app y ⊗ₘ Fphi.map f) ≫ (λ_ (Fphi.obj y')).hom =
              (((z.hom.app y ⊗ₘ 𝟙 (Fphi.obj y)) ≫
                (𝟙 (𝟙_ (sliceQuotientObjects J A' B' d' U)) ⊗ₘ Fphi.map f)) ≫
                  (λ_ (Fphi.obj y')).hom) := by
            rw [CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom]
            simp
          _ = (z.hom.app y ⊗ₘ 𝟙 (Fphi.obj y)) ≫ (λ_ (Fphi.obj y)).hom ≫ Fphi.map f := by
            simpa [Category.assoc] using congrArg
              (fun k => (z.hom.app y ⊗ₘ 𝟙 (Fphi.obj y)) ≫ k)
              (CategoryTheory.MonoidalCategory.leftUnitor_naturality (f := Fphi.map f))
        simp)
  let e₂ : Fsum ≅ (Fzero.prod' Fphi) ⋙ tensor (sliceQuotientObjects J A' B' d' U) :=
    (eqToIso hsource) ≪≫ L.symm
  have heq : el = e₂ := by
    apply QuotientObject.pushforward_local_additive_sum_unique U
      (Classical.choose (Classical.choose_spec (Classical.choose_spec
        (abelianQuotientStack_picardStructure J A' B' d'))) U)
      0 (restrict.map φ₀) 0 (restrict.map φ₁) commZero commPhi el e₂
    intro y W p
    let pφ := abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
      (Multiplicative.ofAdd (0 + 0)) •
        (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (0 + restrict.map φ₀))).hom.app (op W) p
    have hleft : (el.inv.app y).toIso.hom.hom.hom.app (op W)
        (Classical.choose (Classical.choose_spec (Classical.choose_spec
          (abelianQuotientStack_picardStructure J A' B' d'))) U _ _ W
          ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map 0)).hom.app (op W) p)
          ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            (restrict.map φ₀))).hom.app (op W) p)) = pφ := by
      change ((Classical.choose ((QuotientObject.pushforward_local_additive
          (d := d) (d' := d') U 0 (restrict.map φ₀) 0 (restrict.map φ₁)
          commZero commPhi).2)).inv.app y).toIso.hom.hom.hom.app (op W)
        (Classical.choose (Classical.choose_spec (Classical.choose_spec
          (abelianQuotientStack_picardStructure J A' B' d'))) U _ _ W
          ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map 0)).hom.app (op W) p)
          ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            (restrict.map φ₀))).hom.app (op W) p)) = pφ
      simpa only [quotientPicardSection_eq_choose, pφ, zero_add, ofAdd_zero, map_one, one_smul]
        using Classical.choose_spec ((QuotientObject.pushforward_local_additive
          (d := d) (d' := d') U 0 (restrict.map φ₀) 0 (restrict.map φ₁)
          commZero commPhi).2) y W p 0 0
    rw [hleft]
    let μ' := Classical.choose (Classical.choose_spec (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A' B' d'))) U
    let p0 := (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
      (restrict.map (0 : A ⟶ A')))).hom.app (op W) p
    let pφ0 := (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
      (restrict.map φ₀))).hom.app (op W) p
    change pφ =
      ((eqToIso hsource).inv.app y).toIso.hom.hom.hom.app (op W)
        ((((z.hom.app y ⊗ₘ 𝟙 (Fphi.obj y)) ≫ (λ_ (Fphi.obj y)).hom).toIso.hom.hom.hom.app (op W))
          (μ' (Fzero.obj y) (Fphi.obj y) W p0 pφ0))
    exact (QuotientObject.pushforward_zero_add_section_transport
      (d := d) (d' := d') U (restrict.map φ₀) (restrict.map φ₁)
      commSum commPhi hsource y W p).symm
  rw [heq]
  simp only [e₂, Iso.trans_hom, Iso.symm_hom]
  change (eqToIso hsource).hom.app x ≫ L.inv.app x ≫ L.hom.app x = _
  rw [← Category.assoc]
  have hcancel : L.inv.app x ≫ L.hom.app x = 𝟙 _ := by
    simpa using congrArg (fun η => η.app x) L.inv_hom_id
  rw [Category.assoc, hcancel, Category.comp_id]
  simp

end HodgeAtoms.Stack
