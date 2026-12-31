module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.sum_unit_zero_iso

@[expose] public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

omit [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)] in
/-- Helper for the right unit law: if `z_x` sends `pG` to `e₀(0)`, tensor morphisms act
componentwise on `μ₀`, the right unitor sends `μ₀(p, e₀(0))` to `p`, and `er_inv` followed by
`eqToHom hobj` sends `μ₀(pH, pG)` to `pH`, then `er_hom ≫ (𝟙 H ⊗ₘ z_x) ≫ ρ_H = eqToHom hobj`. -/
private theorem pushforward_sum_unit_right_aux {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    [MonoidalCategory (sliceQuotientObjects J A' B' d' U)]
    (μ₀ : ∀ (y₁ y₂ : sliceQuotientObjects J A' B' d' U) (W : Over U),
      y₁.torsor.sheaf.obj.obj (op W) → y₂.torsor.sheaf.obj.obj (op W) →
        (y₁ ⊗ y₂).torsor.sheaf.obj.obj (op W))
    (e₀ : QuotientObject.Trivialization J A' B' d' U (𝟙_ _) 0)
    (hunit₀ : ∀ (y : sliceQuotientObjects J A' B' d' U) (W : Over U)
      (p : y.torsor.sheaf.obj.obj (op W)),
      (ρ_ y).hom.toIso.hom.hom.hom.app (op W)
        (μ₀ y _ W p (e₀.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd 0)))) = p)
    (hTensor₀ : ∀ {y₁ y₁' y₂ y₂' : sliceQuotientObjects J A' B' d' U}
      (f : y₁ ⟶ y₁') (g : y₂ ⟶ y₂') (W : Over U)
      (p : y₁.torsor.sheaf.obj.obj (op W)) (q : y₂.torsor.sheaf.obj.obj (op W)),
      (f ⊗ₘ g).toIso.hom.hom.hom.app (op W) (μ₀ y₁ y₂ W p q) =
        μ₀ y₁' y₂' W (f.toIso.hom.hom.hom.app (op W) p)
          (g.toIso.hom.hom.hom.app (op W) q))
    (x : sliceQuotientObjects J A B d U)
    {H G Hsum : sliceQuotientObjects J A' B' d' U}
    (hobj : Hsum = H)
    (z_x : G ⟶ 𝟙_ _)
    (er_hom : Hsum ⟶ H ⊗ G) (er_inv : H ⊗ G ⟶ Hsum)
    (her_id : er_hom ≫ er_inv = 𝟙 Hsum)
    (pH : ∀ (Z : Over U), x.torsor.sheaf.obj.obj (op Z) → H.torsor.sheaf.obj.obj (op Z))
    (pG : ∀ (Z : Over U), x.torsor.sheaf.obj.obj (op Z) → G.torsor.sheaf.obj.obj (op Z))
    (hz₀ : ∀ (Z : Over U) (p : x.torsor.sheaf.obj.obj (op Z)),
      z_x.toIso.hom.hom.hom.app (op Z) (pG Z p) =
        e₀.iso.hom.hom.hom.app (op Z)
          (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) (Multiplicative.ofAdd 0)))
    (her₀ : ∀ (Z : Over U) (p : x.torsor.sheaf.obj.obj (op Z)),
      (eqToHom hobj).toIso.hom.hom.hom.app (op Z)
        (er_inv.toIso.hom.hom.hom.app (op Z) (μ₀ H G Z (pH Z p) (pG Z p))) = pH Z p) :
    er_hom ≫ (𝟙 H ⊗ₘ z_x) ≫ (ρ_ H).hom = eqToHom hobj := by
  let alpha : H ⊗ G ⟶ H := (𝟙 H ⊗ₘ z_x) ≫ (ρ_ H).hom
  let beta : H ⊗ G ⟶ H := er_inv ≫ eqToHom hobj
  have hcomp : alpha = beta := by
    apply QuotientIso.ext
    apply Iso.ext
    apply Sheaf.Torsor.hom_ext
    ext W q
    apply (H.torsor.sheaf.property.isSheafFor _ (x.torsor.coversTop W.unop)).isSeparatedFor.ext
    rintro Z k ⟨⟨X, ⟨p₀⟩⟩, ⟨i⟩⟩
    change H.torsor.sheaf.obj.map k.op (alpha.toIso.hom.hom.hom.app W q) =
      H.torsor.sheaf.obj.map k.op (beta.toIso.hom.hom.hom.app W q)
    rw [← alpha.toIso.hom.hom.hom.naturality_apply k.op q,
      ← beta.toIso.hom.hom.hom.naturality_apply k.op q]
    let p : x.torsor.sheaf.obj.obj (op Z) := x.torsor.sheaf.obj.map i.op p₀
    let gen : (H ⊗ G).torsor.sheaf.obj.obj (op Z) := μ₀ H G Z (pH Z p) (pG Z p)
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj (op Z)) gen
      ((H ⊗ G).torsor.sheaf.obj.map k.op q)
    rw [← hg, alpha.toIso.hom.map_smul, beta.toIso.hom.map_smul]
    congr 1
    have hα : alpha.toIso.hom.hom.hom.app (op Z) gen = pH Z p := by
      change (ρ_ H).hom.toIso.hom.hom.hom.app (op Z)
        ((𝟙 H ⊗ₘ z_x).toIso.hom.hom.hom.app (op Z) (μ₀ H G Z (pH Z p) (pG Z p))) = pH Z p
      rw [hTensor₀ (𝟙 H) z_x Z (pH Z p) (pG Z p)]
      change (ρ_ H).hom.toIso.hom.hom.hom.app (op Z)
        (μ₀ H (𝟙_ _) Z (pH Z p) (z_x.toIso.hom.hom.hom.app (op Z) (pG Z p))) = pH Z p
      rw [hz₀ Z p]
      exact hunit₀ H Z (pH Z p)
    exact hα.trans (her₀ Z p).symm
  calc
    er_hom ≫ (𝟙 H ⊗ₘ z_x) ≫ (ρ_ H).hom
      = er_hom ≫ alpha := rfl
    _ = er_hom ≫ beta := congrArg (er_hom ≫ ·) hcomp
    _ = (er_hom ≫ er_inv) ≫ eqToHom hobj := (Category.assoc _ _ _).symm
    _ = 𝟙 Hsum ≫ eqToHom hobj := congrArg (· ≫ eqToHom hobj) her_id
    _ = eqToHom hobj := Category.id_comp _

/-- The chosen sum isomorphism has the right unit law after identifying the zero map with the Picard unit. -/
@[blueprint "def.stack_layer.users.normal_cone.sum_unit_right"]
theorem QuotientObject.pushforward_sum_unit_right {d : A ⟶ B} {d' : A' ⟶ B'} (U : C) :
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
    (er.hom.app x ≫ (𝟙 _ ⊗ₘ z.hom.app x) ≫ (ρ_ _).hom =
      eqToHom (by simp only [add_zero]; rfl)) := by
  classical
  intro restrict z φ₀ φ₁ h x er _el
  let _ : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
    (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
  let μ' := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A' B' d')))
  rcases (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A' B' d')))).1 U with
    ⟨_, _, _, unitLaw, _, _, _, _, hTensorMap⟩
  let e := Classical.choose unitLaw
  have hunit := Classical.choose_spec unitLaw
  have hz := (Classical.choice (QuotientObject.pushforward_sum_unit_zero_iso
    (d := d) (d' := d') U)).property
  let commφ := (restrict.map_commSq (CommSq.mk h)).w
  have hformula := Classical.choose_spec
    ((QuotientObject.pushforward_local_additive (d := d) (d' := d') U
      (restrict.map φ₀) 0 (restrict.map φ₁) 0 commφ (by simp)).2)
  refine pushforward_sum_unit_right_aux U (μ' U) e (fun y W p => (hunit y W p).2) hTensorMap x
    (by simp only [add_zero]; rfl)
    (z.hom.app x) (er.hom.app x) (er.inv.app x) (er.hom_inv_id_app x)
    (fun Z p => (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (restrict.map φ₀))).hom.app
      (op Z) p)
    (fun Z p => (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (0 : A.over U ⟶ A'.over U))).hom.app
      (op Z) p)
    ?_ ?_
  · intro Z p
    have h1 : abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) (Multiplicative.ofAdd 0) = 1 := by
      rw [ofAdd_zero, map_one]
    have hz0 := hz x Z p 0
    have hsmul : abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) (Multiplicative.ofAdd 0) •
        (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (restrict.map (0 : A ⟶ A')))).hom.app
          (op Z) p =
        (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (0 : A.over U ⟶ A'.over U))).hom.app
          (op Z) p := by
      rw [h1, one_smul]
      rfl
    exact (congrArg ((z.hom.app x).toIso.hom.hom.hom.app (op Z)) hsmul.symm).trans hz0
  · intro Z p
    have h1 : abelianSheafToGrpSheafObjEquiv (A'.over U) (op Z) (Multiplicative.ofAdd 0) = 1 := by
      rw [ofAdd_zero, map_one]
    have h00 : (0 : (A'.over U).obj.obj (op Z)) + 0 = 0 := add_zero 0
    have hf := hformula x Z p 0 0
    rw [h00, h1, one_smul, one_smul, one_smul] at hf
    have haux : ∀ (ψ₀ : A.over U ⟶ A'.over U) (ψ₁ : B.over U ⟶ B'.over U)
        (hψ : ((J.overPullback AddCommGrpCat U).map d) ≫ ψ₁ =
          ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
        (h₀ : ψ₀ = restrict.map φ₀) (h₁ : ψ₁ = restrict.map φ₁)
        (heq : (QuotientObject.pushforward (J := J.over U) ψ₀ ψ₁ hψ).obj x =
          (QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) commφ).obj x),
        (eqToHom heq).toIso.hom.hom.hom.app (op Z)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op Z) p) =
        (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (restrict.map φ₀))).hom.app
          (op Z) p := by
      rintro ψ₀ ψ₁ hψ rfl rfl heq
      rfl
    have hμ : μ' U = quotientPicardSection J A' B' d' U :=
      (quotientPicardSection_eq_choose J A' B' d' U).symm
    rw [hμ]
    exact (congrArg _ hf).trans (haux _ _ _ (add_zero _) (add_zero _) _)

end HodgeAtoms.Stack
