module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Unit, composition and section from labelled arrows

Let a scheme `V` over `G × W` represent arrows with a label in `G` between objects which belong to the
points of `W`. The composition of arrows gives a unit, a composition and, from loops over `U`, a section
of `V`.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

/-- The unit section of `G × V`. -/
local notation "unitSec(" G "," V ")" => (λ_ V).inv ≫ η[Grp.X G] ▷ V

/-- Let the points of `V` over `T` correspond, naturally in `T`, to the arrows between the objects of
points of `W` over `T` with a label in `G`. Labels are multiplicative, and an arrow is determined by its
label and its composite with a restriction arrow. Let the objects of the points of `U` have loops with
every label, which are multiplicative and natural. Then `V` has a unit, a composition and a section over
`G × U`. -/
theorem exists_groupoid_maps_of_arrows {𝒯 : Type*} [Category* 𝒯] [CartesianMonoidalCategory 𝒯]
    (G : Grp 𝒯) {U W V : 𝒯} (incl : U ⟶ W) (m : V ⟶ G.X ⊗ W) (n : V ⟶ W)
    {E : Type*} [Category* E] (Ξ : Over W ⥤ E)
    (L : ∀ {T : 𝒯} {a b : T ⟶ W}, (T ⟶ G.X) →
      (Ξ.obj (Over.mk a) ⟶ Ξ.obj (Over.mk b)) → Prop)
    (L_one : ∀ {T : 𝒯} (a : T ⟶ W), L 1 (𝟙 (Ξ.obj (Over.mk a))))
    (L_mul : ∀ {T : 𝒯} {a b c : T ⟶ W} {g g' : T ⟶ G.X}
      {r : Ξ.obj (Over.mk a) ⟶ Ξ.obj (Over.mk b)} {r' : Ξ.obj (Over.mk b) ⟶ Ξ.obj (Over.mk c)},
      L g r → L g' r' → L (g * g') (r ≫ r'))
    (L_cancel : ∀ {T T' : 𝒯} (f : T' ⟶ T) {a b : T' ⟶ W} {c : T ⟶ W} (h : f ≫ c = b)
      {g : T' ⟶ G.X} {r r' : Ξ.obj (Over.mk a) ⟶ Ξ.obj (Over.mk b)}, L g r → L g r' →
      r ≫ Ξ.map (Over.homMk f h : Over.mk b ⟶ Over.mk c) =
        r' ≫ Ξ.map (Over.homMk f h : Over.mk b ⟶ Over.mk c) → r = r')
    (R : ∀ {T : 𝒯} (v : T ⟶ V) {a b : T ⟶ W}, v ≫ n = a → v ≫ m ≫ snd _ _ = b →
      (Ξ.obj (Over.mk a) ⟶ Ξ.obj (Over.mk b)))
    (R_label : ∀ {T : 𝒯} (v : T ⟶ V) {a b : T ⟶ W} (ha : v ≫ n = a) (hb : v ≫ m ≫ snd _ _ = b),
      L (v ≫ m ≫ fst _ _) (R v ha hb))
    (R_nat : ∀ {T T' : 𝒯} (f : T' ⟶ T) (v : T ⟶ V) {a b : T ⟶ W} (ha : v ≫ n = a)
      (hb : v ≫ m ≫ snd _ _ = b) {a' b' : T' ⟶ W} (ha' : f ≫ a = a') (hb' : f ≫ b = b')
      (hv : (f ≫ v) ≫ n = a') (hv' : (f ≫ v) ≫ m ≫ snd _ _ = b'),
      R (f ≫ v) hv hv' ≫ Ξ.map (Over.homMk f hb' : Over.mk b' ⟶ Over.mk b) =
        Ξ.map (Over.homMk f ha' : Over.mk a' ⟶ Over.mk a) ≫ R v ha hb)
    (R_inj : ∀ {T : 𝒯} (v v' : T ⟶ V) {a b : T ⟶ W} (ha : v ≫ n = a) (hb : v ≫ m ≫ snd _ _ = b)
      (ha' : v' ≫ n = a) (hb' : v' ≫ m ≫ snd _ _ = b), v ≫ m ≫ fst _ _ = v' ≫ m ≫ fst _ _ →
      R v ha hb = R v' ha' hb' → v = v')
    (R_surj : ∀ {T : 𝒯} (g : T ⟶ G.X) (a b : T ⟶ W)
      (r : Ξ.obj (Over.mk a) ⟶ Ξ.obj (Over.mk b)), L g r →
      ∃ (v : T ⟶ V) (ha : v ≫ n = a) (hb : v ≫ m ≫ snd _ _ = b),
        v ≫ m ≫ fst _ _ = g ∧ R v ha hb = r)
    (σ : ∀ {T : 𝒯} (_ : T ⟶ G.X) (x : T ⟶ U) {a : T ⟶ W}, x ≫ incl = a →
      (Ξ.obj (Over.mk a) ⟶ Ξ.obj (Over.mk a)))
    (σ_label : ∀ {T : 𝒯} (g : T ⟶ G.X) (x : T ⟶ U) {a : T ⟶ W} (h : x ≫ incl = a), L g (σ g x h))
    (σ_one : ∀ {T : 𝒯} (x : T ⟶ U) {a : T ⟶ W} (h : x ≫ incl = a), σ 1 x h = 𝟙 _)
    (σ_mul : ∀ {T : 𝒯} (g g' : T ⟶ G.X) (x : T ⟶ U) {a : T ⟶ W} (h : x ≫ incl = a),
      σ g x h ≫ σ g' x h = σ (g * g') x h)
    (σ_nat : ∀ {T T' : 𝒯} (f : T' ⟶ T) (g : T ⟶ G.X) (x : T ⟶ U) {a : T ⟶ W} (h : x ≫ incl = a)
      {g' : T' ⟶ G.X} {x' : T' ⟶ U} (_ : f ≫ g = g') (_ : f ≫ x = x') {a' : T' ⟶ W}
      (h' : x' ≫ incl = a') (hf : f ≫ a = a'),
      σ g' x' h' ≫ Ξ.map (Over.homMk f hf : Over.mk a' ⟶ Over.mk a) =
        Ξ.map (Over.homMk f hf : Over.mk a' ⟶ Over.mk a) ≫ σ g x h) :
    ∃ (s₀ : G.X ⊗ U ⟶ V) (u : W ⟶ V)
      (comp : ∀ (T : 𝒯) (v v' : T ⟶ V), v ≫ n = v' ≫ m ≫ snd _ _ → (T ⟶ V)),
      s₀ ≫ m = G.X ◁ incl ∧ s₀ ≫ n = snd _ _ ≫ incl ∧
      u ≫ m = unitSec(G, W) ∧ u ≫ n = 𝟙 _ ∧ incl ≫ u = unitSec(G, U) ≫ s₀ ∧
      (∀ T v v' h, comp T v v' h ≫ m =
        lift ((v' ≫ m ≫ fst _ _) * (v ≫ m ≫ fst _ _)) (v ≫ m ≫ snd _ _)) ∧
      (∀ T v v' h, comp T v v' h ≫ n = v' ≫ n) ∧
      (∀ (T T' : 𝒯) (f : T' ⟶ T) (v v' : T ⟶ V) (h h'),
        f ≫ comp T v v' h = comp T' (f ≫ v) (f ≫ v') h') ∧
      ∀ (T : 𝒯) (g g' : T ⟶ G.X) (x : T ⟶ U) (h),
        comp T (lift g x ≫ s₀) (lift g' x ≫ s₀) h = lift (g' * g) x ≫ s₀ := by
  obtain ⟨s₀, hs₁, hs₂, hs₃, hs₄⟩ := R_surj (fst G.X U) (snd G.X U ≫ incl) (snd G.X U ≫ incl)
    (σ (fst _ _) (snd _ _) rfl) (σ_label _ _ _)
  obtain ⟨u, hu₁, hu₂, hu₃, hu₄⟩ := R_surj (1 : W ⟶ G.X) (𝟙 W) (𝟙 W) (𝟙 _) (L_one _)
  have hcomp : ∀ (T : 𝒯) (v v' : T ⟶ V) (h : v ≫ n = v' ≫ m ≫ snd _ _),
      ∃ (w : T ⟶ V) (h₁ : w ≫ n = v' ≫ n) (h₂ : w ≫ m ≫ snd _ _ = v ≫ m ≫ snd _ _),
        w ≫ m ≫ fst _ _ = (v' ≫ m ≫ fst _ _) * (v ≫ m ≫ fst _ _) ∧
        R w h₁ h₂ = R v' rfl h.symm ≫ R v rfl rfl := fun T v v' h =>
    R_surj _ _ _ _ (L_mul (R_label v' rfl h.symm) (R_label v rfl rfl))
  choose comp hc₁ hc₂ hc₃ hc₄ using hcomp
  -- the composites with the section
  have hsec₁ : ∀ {T : 𝒯} (g : T ⟶ G.X) (x : T ⟶ U), (lift g x ≫ s₀) ≫ n = x ≫ incl := by
    intro T g x
    rw [Category.assoc, hs₁, lift_snd_assoc]
  have hsec₂ : ∀ {T : 𝒯} (g : T ⟶ G.X) (x : T ⟶ U),
      (lift g x ≫ s₀) ≫ m ≫ snd _ _ = x ≫ incl := by
    intro T g x
    rw [Category.assoc, hs₂, lift_snd_assoc]
  have hsec₃ : ∀ {T : 𝒯} (g : T ⟶ G.X) (x : T ⟶ U), (lift g x ≫ s₀) ≫ m ≫ fst _ _ = g := by
    intro T g x
    rw [Category.assoc, hs₃, lift_fst]
  have hsec : ∀ {T : 𝒯} (g : T ⟶ G.X) (x : T ⟶ U) {a : T ⟶ W} (h : x ≫ incl = a)
      (h₁ : (lift g x ≫ s₀) ≫ n = a) (h₂ : (lift g x ≫ s₀) ≫ m ≫ snd _ _ = a),
      R (lift g x ≫ s₀) h₁ h₂ = σ g x h := by
    intro T g x a h h₁ h₂
    have hf : lift g x ≫ snd G.X U ≫ incl = a := by rw [lift_snd_assoc, h]
    have hl := R_label (lift g x ≫ s₀) h₁ h₂
    rw [hsec₃] at hl
    refine L_cancel (lift g x) hf hl (σ_label g x h) ?_
    rw [R_nat (lift g x) s₀ hs₁ hs₂ hf hf h₁ h₂, hs₄]
    exact (σ_nat (lift g x) (fst _ _) (snd _ _) rfl (lift_fst _ _) (lift_snd _ _) h hf).symm
  have hunit : ∀ Z : 𝒯, unitSec(G, Z) = lift (1 : Z ⟶ G.X) (𝟙 Z) := by
    intro Z
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc, whiskerRight_fst, ← Category.assoc, Hom.one_def]
      exact congrArg (fun k => k ≫ η[G.X]) (toUnit_unique _ _)
    · rw [lift_snd, Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
  refine ⟨s₀, u, comp, ?_, hs₁, ?_, hu₁, ?_, ?_, hc₁, ?_, ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, hs₃, whiskerLeft_fst]
    · rw [Category.assoc, hs₂, whiskerLeft_snd]
  · rw [hunit]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, hu₃, lift_fst]
    · rw [Category.assoc, hu₂, lift_snd]
  · rw [hunit]
    have h₁ : (incl ≫ u) ≫ n = incl := by rw [Category.assoc, hu₁, Category.comp_id]
    have h₂ : (incl ≫ u) ≫ m ≫ snd _ _ = incl := by rw [Category.assoc, hu₂, Category.comp_id]
    have h₃ : (incl ≫ u) ≫ m ≫ fst _ _ = 1 := by
      rw [Category.assoc, hu₃]
      exact MonObj.comp_one _
    have k₁ : (lift 1 (𝟙 U) ≫ s₀) ≫ n = incl := (hsec₁ _ _).trans (Category.id_comp _)
    have k₂ : (lift 1 (𝟙 U) ≫ s₀) ≫ m ≫ snd _ _ = incl := (hsec₂ _ _).trans (Category.id_comp _)
    refine R_inj _ _ h₁ h₂ k₁ k₂ (h₃.trans (hsec₃ _ _).symm) ?_
    rw [hsec 1 (𝟙 U) (Category.id_comp _) k₁ k₂, σ_one]
    have hl := R_label (incl ≫ u) h₁ h₂
    rw [h₃] at hl
    refine L_cancel incl (Category.comp_id incl) hl (L_one _) ?_
    rw [R_nat incl u hu₁ hu₂ (Category.comp_id incl) (Category.comp_id incl) h₁ h₂, hu₄,
      Category.id_comp, Category.comp_id]
  · intro T v v' h
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, hc₃, lift_fst]
    · rw [Category.assoc, hc₂, lift_snd]
  · intro T T' f v v' h h'
    have h₁ : (f ≫ comp T v v' h) ≫ n = (f ≫ v') ≫ n := by
      rw [Category.assoc, hc₁, Category.assoc]
    have h₂ : (f ≫ comp T v v' h) ≫ m ≫ snd _ _ = (f ≫ v) ≫ m ≫ snd _ _ := by
      rw [Category.assoc, hc₂, Category.assoc]
    have h₃ : (f ≫ comp T v v' h) ≫ m ≫ fst _ _ =
        ((f ≫ v') ≫ m ≫ fst _ _) * ((f ≫ v) ≫ m ≫ fst _ _) := by
      rw [Category.assoc, hc₃, MonObj.comp_mul, Category.assoc, Category.assoc]
    have e₁ : f ≫ v' ≫ n = (f ≫ v') ≫ n := (Category.assoc _ _ _).symm
    have e₂ : f ≫ v ≫ m ≫ snd _ _ = (f ≫ v) ≫ m ≫ snd _ _ := (Category.assoc _ _ _).symm
    have e₄ : f ≫ v ≫ n = (f ≫ v) ≫ n := (Category.assoc _ _ _).symm
    refine R_inj _ _ h₁ h₂ (hc₁ _ _ _ _) (hc₂ _ _ _ _) (h₃.trans (hc₃ _ _ _ _).symm) ?_
    have hl := R_label (f ≫ comp T v v' h) h₁ h₂
    have hl' := R_label (comp T' (f ≫ v) (f ≫ v') h') (hc₁ _ _ _ _) (hc₂ _ _ _ _)
    rw [h₃] at hl
    rw [hc₃] at hl'
    refine L_cancel f e₂ hl hl' ?_
    rw [R_nat f (comp T v v' h) (hc₁ _ _ _ _) (hc₂ _ _ _ _) e₁ e₂ h₁ h₂, hc₄, hc₄]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (fun k => _ ≫ k) (R_nat f v rfl rfl e₄ e₂ rfl rfl).symm)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (fun k => k ≫ R v rfl rfl) ?_
    exact (R_nat f v' rfl h.symm e₁ e₄ rfl h'.symm).symm
  · intro T g g' x h
    have key : ∀ {a b c : T ⟶ W} (h₁ : (lift g' x ≫ s₀) ≫ n = a)
        (h₂ : (lift g' x ≫ s₀) ≫ m ≫ snd _ _ = b) (h₃ : (lift g x ≫ s₀) ≫ n = b)
        (h₄ : (lift g x ≫ s₀) ≫ m ≫ snd _ _ = c) (k₁ : (lift (g' * g) x ≫ s₀) ≫ n = a)
        (k₂ : (lift (g' * g) x ≫ s₀) ≫ m ≫ snd _ _ = c),
        R (lift g' x ≫ s₀) h₁ h₂ ≫ R (lift g x ≫ s₀) h₃ h₄ =
          R (lift (g' * g) x ≫ s₀) k₁ k₂ := by
      intro a b c h₁ h₂ h₃ h₄ k₁ k₂
      obtain rfl : x ≫ incl = a := (hsec₁ _ _).symm.trans h₁
      obtain rfl : x ≫ incl = b := (hsec₂ _ _).symm.trans h₂
      obtain rfl : x ≫ incl = c := (hsec₂ _ _).symm.trans h₄
      rw [hsec g' x rfl h₁ h₂, hsec g x rfl h₃ h₄, hsec (g' * g) x rfl k₁ k₂, σ_mul]
    refine R_inj _ _ (hc₁ _ _ _ _) (hc₂ _ _ _ _) ((hsec₁ _ _).trans (hsec₁ _ _).symm)
      ((hsec₂ _ _).trans (hsec₂ _ _).symm) ?_ ?_
    · rw [hc₃, hsec₃, hsec₃, hsec₃]
    · rw [hc₄]
      exact key _ _ _ _ _ _

end HodgeAtoms
