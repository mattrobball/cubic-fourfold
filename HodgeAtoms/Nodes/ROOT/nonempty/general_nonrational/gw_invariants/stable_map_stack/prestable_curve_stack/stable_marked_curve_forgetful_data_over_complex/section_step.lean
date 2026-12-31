module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v w

/-- The universal-curve identification, from forgetting a marking: if stable `(r+1)`-marked
families are the same as stable `r`-marked families with a section, compatibly with cartesian
maps, then a fine moduli scheme of `(r+1)`-marked families is the universal curve over a fine
moduli scheme of `r`-marked families. A cartesian map of marked families over `a` is a pullback
square over `a` which carries markings to markings. -/
@[blueprint "HodgeAtoms.Stack.stableMarkedCurve_section_step"]
theorem stableMarkedCurve_section_step {B : Scheme.{u}} {r : ℕ}
    (X : Over B → Type v) (cur : (T : Over B) → X T → PointedPrestableFamily T.left r)
    (X' : Over B → Type w) (cur' : (T : Over B) → X' T → PointedPrestableFamily T.left (r + 1))
    (M M' : Over B) (U0 : X M) (F0 : X' M')
    (hU : ∀ (T : Over B) (G : X T), ∃ (α : T ⟶ M) (k : (cur T G).total ⟶ (cur M U0).total),
      IsPullback k (cur T G).toBase (cur M U0).toBase α.left ∧
        ∀ i, (cur T G).marking i ≫ k = α.left ≫ (cur M U0).marking i)
    (hUuniq : ∀ (T : Over B) (G : X T) (α β : T ⟶ M)
      (k l : (cur T G).total ⟶ (cur M U0).total),
      IsPullback k (cur T G).toBase (cur M U0).toBase α.left →
      (∀ i, (cur T G).marking i ≫ k = α.left ≫ (cur M U0).marking i) →
      IsPullback l (cur T G).toBase (cur M U0).toBase β.left →
      (∀ i, (cur T G).marking i ≫ l = β.left ≫ (cur M U0).marking i) →
      α = β ∧ k = l)
    (hU' : ∀ (T : Over B) (F : X' T), ∃ (α : T ⟶ M') (k : (cur' T F).total ⟶ (cur' M' F0).total),
      IsPullback k (cur' T F).toBase (cur' M' F0).toBase α.left ∧
        ∀ i, (cur' T F).marking i ≫ k = α.left ≫ (cur' M' F0).marking i)
    (hU'uniq : ∀ (T : Over B) (F : X' T) (α β : T ⟶ M')
      (k l : (cur' T F).total ⟶ (cur' M' F0).total),
      IsPullback k (cur' T F).toBase (cur' M' F0).toBase α.left →
      (∀ i, (cur' T F).marking i ≫ k = α.left ≫ (cur' M' F0).marking i) →
      IsPullback l (cur' T F).toBase (cur' M' F0).toBase β.left →
      (∀ i, (cur' T F).marking i ≫ l = β.left ≫ (cur' M' F0).marking i) →
      α = β)
    (Φ : (T : Over B) → X' T → X T)
    (δ : (T : Over B) → (F : X' T) → (T.left ⟶ (cur T (Φ T F)).total))
    (hδ : ∀ T F, δ T F ≫ (cur T (Φ T F)).toBase = 𝟙 T.left)
    (hpull : ∀ (T S : Over B) (a : T ⟶ S) (G : X S),
      ∃ (G' : X T) (h : (cur T G').total ⟶ (cur S G).total),
        IsPullback h (cur T G').toBase (cur S G).toBase a.left ∧
          ∀ i, (cur T G').marking i ≫ h = a.left ≫ (cur S G).marking i)
    (hpull' : ∀ (T S : Over B) (a : T ⟶ S) (F : X' S),
      ∃ (F' : X' T) (h : (cur' T F').total ⟶ (cur' S F).total),
        IsPullback h (cur' T F').toBase (cur' S F).toBase a.left ∧
          ∀ i, (cur' T F').marking i ≫ h = a.left ≫ (cur' S F).marking i)
    (hnat : ∀ (T S : Over B) (a : T ⟶ S) (F' : X' T) (F : X' S)
      (h : (cur' T F').total ⟶ (cur' S F).total),
      IsPullback h (cur' T F').toBase (cur' S F).toBase a.left →
      (∀ i, (cur' T F').marking i ≫ h = a.left ≫ (cur' S F).marking i) →
      ∃ k : (cur T (Φ T F')).total ⟶ (cur S (Φ S F)).total,
        IsPullback k (cur T (Φ T F')).toBase (cur S (Φ S F)).toBase a.left ∧
          (∀ i, (cur T (Φ T F')).marking i ≫ k = a.left ≫ (cur S (Φ S F)).marking i) ∧
          δ T F' ≫ k = a.left ≫ δ S F)
    (hsurj : ∀ (T : Over B) (G : X T) (s : T.left ⟶ (cur T G).total),
      s ≫ (cur T G).toBase = 𝟙 T.left →
      ∃ (F : X' T) (k : (cur T (Φ T F)).total ⟶ (cur T G).total),
        IsPullback k (cur T (Φ T F)).toBase (cur T G).toBase (𝟙 T.left) ∧
          (∀ i, (cur T (Φ T F)).marking i ≫ k = (cur T G).marking i) ∧
          δ T F ≫ k = s)
    (hinj : ∀ (T : Over B) (F F' : X' T) (k : (cur T (Φ T F)).total ⟶ (cur T (Φ T F')).total),
      IsPullback k (cur T (Φ T F)).toBase (cur T (Φ T F')).toBase (𝟙 T.left) →
      (∀ i, (cur T (Φ T F)).marking i ≫ k = (cur T (Φ T F')).marking i) →
      δ T F ≫ k = δ T F' →
      ∃ h : (cur' T F).total ⟶ (cur' T F').total,
        IsPullback h (cur' T F).toBase (cur' T F').toBase (𝟙 T.left) ∧
          ∀ i, (cur' T F).marking i ≫ h = (cur' T F').marking i) :
    ∃ (b : M' ≅ Over.mk ((cur M U0).toBase ≫ M.hom))
      (k : (cur M' (Φ M' F0)).total ⟶ (cur M U0).total),
      IsPullback k (cur M' (Φ M' F0)).toBase (cur M U0).toBase
          (b.hom.left ≫ (cur M U0).toBase) ∧
        δ M' F0 ≫ k = b.hom.left ∧
        ∀ i, (cur M' (Φ M' F0)).marking i ≫ k =
          (b.hom.left ≫ (cur M U0).toBase) ≫ (cur M U0).marking i := by
  -- the classifying map of the forgotten family, and the point of the universal curve
  obtain ⟨α, k, hk, hkm⟩ := hU M' (Φ M' F0)
  have hb0 : (δ M' F0 ≫ k) ≫ (cur M U0).toBase = α.left := by
    rw [Category.assoc, hk.w, ← Category.assoc, hδ, Category.id_comp]
  let Z : Over B := Over.mk ((cur M U0).toBase ≫ M.hom)
  let p : Z ⟶ M := Over.homMk (cur M U0).toBase rfl
  let b : M' ⟶ Z := Over.homMk (δ M' F0 ≫ k) (by
    change (δ M' F0 ≫ k) ≫ (cur M U0).toBase ≫ M.hom = M'.hom
    rw [← Category.assoc, hb0, Over.w α])
  have hbp : b ≫ p = α := Over.OverMorphism.ext hb0
  -- the inverse, from the diagonal section over the universal curve
  obtain ⟨GZ, kZ, hkZ, hkZm⟩ := hpull Z M p U0
  have hw : 𝟙 (cur M U0).total ≫ (cur M U0).toBase = 𝟙 (cur M U0).total ≫ p.left := rfl
  let δZ : Z.left ⟶ (cur Z GZ).total := hkZ.lift (𝟙 (cur M U0).total) (𝟙 (cur M U0).total) hw
  have hδZ1 : δZ ≫ kZ = 𝟙 (cur M U0).total := hkZ.lift_fst _ _ hw
  have hδZ2 : δZ ≫ (cur Z GZ).toBase = 𝟙 Z.left := hkZ.lift_snd _ _ hw
  obtain ⟨F, i, hi, him, hiδ⟩ := hsurj Z GZ δZ hδZ2
  obtain ⟨c, h, hh, hhm⟩ := hU' Z F
  have hiZ : IsPullback (i ≫ kZ) (cur Z (Φ Z F)).toBase (cur M U0).toBase (𝟙 Z ≫ p).left :=
    hi.paste_horiz hkZ
  have hiZm : ∀ j, (cur Z (Φ Z F)).marking j ≫ i ≫ kZ =
      (𝟙 Z ≫ p).left ≫ (cur M U0).marking j := by
    intro j
    rw [← Category.assoc, him, hkZm, Category.id_comp]
  have hcb : c ≫ b = 𝟙 Z := by
    obtain ⟨m, hm, hmm, hmδ⟩ := hnat Z M' c F F0 h hh hhm
    have hmk : IsPullback (m ≫ k) (cur Z (Φ Z F)).toBase (cur M U0).toBase (c ≫ α).left :=
      hm.paste_horiz hk
    have hmkm : ∀ j, (cur Z (Φ Z F)).marking j ≫ m ≫ k =
        (c ≫ α).left ≫ (cur M U0).marking j := by
      intro j
      rw [← Category.assoc, hmm, Category.assoc, hkm, ← Category.assoc, Over.comp_left]
    have huniq := hUuniq Z (Φ Z F) (c ≫ α) (𝟙 Z ≫ p) (m ≫ k) (i ≫ kZ) hmk hmkm hiZ hiZm
    apply Over.OverMorphism.ext
    change c.left ≫ δ M' F0 ≫ k = 𝟙 (cur M U0).total
    rw [← Category.assoc, ← hmδ, Category.assoc, huniq.2, ← Category.assoc, hiδ, hδZ1]
  have hbc : b ≫ c = 𝟙 M' := by
    obtain ⟨F2, n, hn, hnm⟩ := hpull' M' Z b F
    obtain ⟨m, hm, hmm, hmδ⟩ := hnat M' Z b F2 F n hn hnm
    have hbα : b ≫ 𝟙 Z ≫ p = α := by rw [Category.id_comp, hbp]
    have hbαl : b.left ≫ (𝟙 Z ≫ p).left = α.left := by rw [← Over.comp_left, hbα]
    have hmiZ : IsPullback (m ≫ i ≫ kZ) (cur M' (Φ M' F2)).toBase (cur M U0).toBase α.left :=
      hbαl ▸ hm.paste_horiz hiZ
    have hmiZm : ∀ j, (cur M' (Φ M' F2)).marking j ≫ m ≫ i ≫ kZ =
        α.left ≫ (cur M U0).marking j := by
      intro j
      rw [← Category.assoc, hmm, Category.assoc, hiZm, ← Category.assoc, hbαl]
    let j : (cur M' (Φ M' F2)).total ⟶ (cur M' (Φ M' F0)).total :=
      hk.lift (m ≫ i ≫ kZ) (cur M' (Φ M' F2)).toBase hmiZ.w
    have hj1 : j ≫ k = m ≫ i ≫ kZ := hk.lift_fst _ _ hmiZ.w
    have hj2 : j ≫ (cur M' (Φ M' F0)).toBase = (cur M' (Φ M' F2)).toBase :=
      hk.lift_snd _ _ hmiZ.w
    have hj : IsPullback j (cur M' (Φ M' F2)).toBase (cur M' (Φ M' F0)).toBase (𝟙 M'.left) := by
      refine IsPullback.of_right ?_ (by rw [hj2, Category.comp_id]) hk
      rw [hj1, Category.id_comp]
      exact hmiZ
    have hjm : ∀ l, (cur M' (Φ M' F2)).marking l ≫ j = (cur M' (Φ M' F0)).marking l := by
      intro l
      refine hk.hom_ext ?_ ?_
      · rw [Category.assoc, hj1, hmiZm, hkm]
      · rw [Category.assoc, hj2, (cur M' (Φ M' F2)).marking_comp_toBase,
          (cur M' (Φ M' F0)).marking_comp_toBase]
    have hjδ : δ M' F2 ≫ j = δ M' F0 := by
      refine hk.hom_ext ?_ ?_
      · rw [Category.assoc, hj1, ← Category.assoc, hmδ, Category.assoc, ← Category.assoc (δ Z F),
          hiδ, hδZ1]
        exact Category.comp_id (δ M' F0 ≫ k)
      · rw [Category.assoc, hj2, hδ, hδ]
    obtain ⟨e, he, hem⟩ := hinj M' F2 F0 j hj hjm hjδ
    have hnh : IsPullback (n ≫ h) (cur' M' F2).toBase (cur' M' F0).toBase (b ≫ c).left :=
      hn.paste_horiz hh
    have hnhm : ∀ l, (cur' M' F2).marking l ≫ n ≫ h =
        (b ≫ c).left ≫ (cur' M' F0).marking l := by
      intro l
      rw [← Category.assoc, hnm, Category.assoc, hhm, ← Category.assoc, Over.comp_left]
    have hem' : ∀ l, (cur' M' F2).marking l ≫ e = (𝟙 M' : M' ⟶ M').left ≫ (cur' M' F0).marking l := by
      intro l
      rw [hem, Over.id_left, Category.id_comp]
    exact hU'uniq M' F2 (b ≫ c) (𝟙 M') (n ≫ h) e hnh hnhm he hem'
  refine ⟨⟨b, c, hbc, hcb⟩, k, ?_, rfl, ?_⟩
  · change IsPullback k _ _ ((δ M' F0 ≫ k) ≫ (cur M U0).toBase)
    rw [hb0]
    exact hk
  · intro l
    change _ = ((δ M' F0 ≫ k) ≫ (cur M U0).toBase) ≫ _
    rw [hb0]
    exact hkm l

end HodgeAtoms.Stack
