module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Polynomial

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "res[" X ", " h "]" =>
  CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))

local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

theorem functionRestrict_restrict {X : Scheme.{u}} {T₁ T₂ T₃ : X.Opens} (h₁ : T₁ ≤ T₂)
    (h₂ : T₂ ≤ T₃) (a : Γ(X, T₃)) :
    res[X, h₁] (res[X, h₂] a) = res[X, h₁.trans h₂] a := by
  change (X.presheaf.map (homOfLE h₂).op ≫ X.presheaf.map (homOfLE h₁).op) a = _
  rw [← X.presheaf.map_comp]
  rfl

theorem functionRestrict_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) {V : Y.Opens} {T T' : X.Opens}
    (e : T' ≤ f ⁻¹ᵁ V) (h : T ≤ T') (a : Γ(Y, V)) :
    res[X, h] (pb[f, V, T', e] a) = pb[f, V, T, h.trans e] a :=
  congrArg (fun φ => φ.hom a) (Scheme.Hom.appLE_map f e (homOfLE h).op)

theorem appLE_functionRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) {V V' : Y.Opens} {T : X.Opens}
    (e : T ≤ f ⁻¹ᵁ V') (h : V' ≤ V) (a : Γ(Y, V)) :
    pb[f, V', T, e] (res[Y, h] a) = pb[f, V, T, fun _ hx => h (e hx)] a :=
  congrArg (fun φ => φ.hom a) (Scheme.Hom.map_appLE f e (homOfLE h).op)

theorem exists_functionGlue {X : Scheme.{u}} {T T₁ T₂ : X.Opens} (h₁ : T₁ ≤ T) (h₂ : T₂ ≤ T)
    (hc : T ≤ T₁ ⊔ T₂) (a : Γ(X, T₁)) (b : Γ(X, T₂))
    (hab : res[X, (inf_le_left : T₁ ⊓ T₂ ≤ T₁)] a = res[X, (inf_le_right : T₁ ⊓ T₂ ≤ T₂)] b) :
    ∃ c : Γ(X, T), res[X, h₁] c = a ∧ res[X, h₂] c = b := by
  have e : T = T₁ ⊔ T₂ := le_antisymm hc (sup_le h₁ h₂)
  subst e
  refine ⟨(X.sheaf.objSupIsoProdEqLocus T₁ T₂).inv ⟨(a, b), hab⟩, ?_, ?_⟩
  · exact X.sheaf.objSupIsoProdEqLocus_inv_fst T₁ T₂ ⟨(a, b), hab⟩
  · exact X.sheaf.objSupIsoProdEqLocus_inv_snd T₁ T₂ ⟨(a, b), hab⟩

/-- A pole chart over an open `V` of the target of `r`, without the comparison between the basic
opens of `h` and `u`. -/
structure WeakPoleData {S Y X : Scheme.{u}} (r : X ⟶ Y) (p : S ⟶ X) (Um : X.Opens)
    (V : Y.Opens) where
  W : X.Opens
  isAffine : IsAffineOpen W
  le : W ≤ r ⁻¹ᵁ V
  cover : r ⁻¹ᵁ V ≤ Um ⊔ W
  u : Γ(X, W)
  h : Γ(X, r ⁻¹ᵁ V ⊓ Um)
  basic_u : X.basicOpen u = W ⊓ Um
  mul : res[X, basic_u.le.trans (inf_le_inf_right Um le)] h * res[X, X.basicOpen_le u] u = 1
  ker : p.ker.ideal ⟨W, isAffine⟩ = Ideal.span {u}
  regular : ∀ (T : X.Opens) (hT : T ≤ W) (a : Γ(X, T)), a * res[X, hT] u = 0 → a = 0

/-- A pole chart over an open `V` of the target of `r`: a function `h` off the marking `p` with a
simple pole along it, and the reciprocal `u` of `h` on an affine neighbourhood `W` of the
marking. -/
structure PoleData {S Y X : Scheme.{u}} (r : X ⟶ Y) (p : S ⟶ X) (Um : X.Opens)
    (V : Y.Opens) extends WeakPoleData r p Um V where
  basic_h : X.basicOpen h = X.basicOpen u

namespace WeakPoleData

variable {S Y X : Scheme.{u}} {r : X ⟶ Y} {p : S ⟶ X} {Um : X.Opens} {V : Y.Opens}

theorem basic_le (D : WeakPoleData r p Um V) : X.basicOpen D.u ≤ r ⁻¹ᵁ V ⊓ Um :=
  D.basic_u.le.trans (inf_le_inf_right Um D.le)

theorem eq_zero_of_restrict_eq_zero (D : WeakPoleData r p Um V) {T : X.Opens} (hT : IsAffineOpen T)
    (h : T ≤ D.W) (a : Γ(X, T)) (ha : res[X, (inf_le_left : T ⊓ Um ≤ T)] a = 0) : a = 0 := by
  set g := res[X, h] D.u with hg
  have hb : X.basicOpen g ≤ T ⊓ Um := by
    rw [hg, Scheme.basicOpen_res, D.basic_u]
    exact inf_le_inf_left _ inf_le_right
  have hz : res[X, X.basicOpen_le g] a = 0 := by
    have := congrArg (res[X, hb]) ha
    rwa [functionRestrict_restrict, map_zero] at this
  have := hT.isLocalization_basicOpen g
  obtain ⟨⟨m, n, rfl⟩, hm⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers g) Γ(X, X.basicOpen g) a).mp hz
  change g ^ n * a = 0 at hm
  clear hz
  induction n with
  | zero => simpa using hm
  | succ n ih =>
    apply ih
    apply D.regular T h
    rw [← hg, ← hm, pow_succ]
    ring

theorem appLE_marking {V : Y.Opens} (D : WeakPoleData r p Um V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) :
    p ⁻¹ᵁ D.W = (p ≫ r) ⁻¹ᵁ V := by
  ext y
  change p y ∈ D.W ↔ r (p y) ∈ V
  refine ⟨fun hy => D.le hy, fun hy => ?_⟩
  rcases Opens.mem_sup.mp (D.cover (show p y ∈ r ⁻¹ᵁ V from hy)) with h | h
  · exact absurd (Set.mem_range_self y) ((hUm _).mp h)
  · exact h

theorem mem_span_iff [IsClosedImmersion p] (D : WeakPoleData r p Um V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (a : Γ(Y, V)) :
    pb[r, V, D.W, D.le] a ∈ Ideal.span {D.u} ↔ (p ≫ r).app V a = 0 := by
  have hpre := D.appLE_marking hUm
  have key : (p.app D.W) (pb[r, V, D.W, D.le] a) =
      res[S, hpre.le] ((p ≫ r).app V a) := by
    have h1 : r.appLE V D.W D.le ≫ p.app D.W =
        (p ≫ r).app V ≫ S.presheaf.map (homOfLE hpre.le).op := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
        Scheme.Hom.appLE_map]
    exact congrArg (fun φ => φ.hom a) h1
  rw [← D.ker, Scheme.Hom.ker_apply, RingHom.mem_ker, key]
  constructor
  · intro h
    have := congrArg (res[S, hpre.ge]) h
    rw [map_zero] at this
    have e : res[S, hpre.ge] (res[S, hpre.le] ((p ≫ r).app V a)) = (p ≫ r).app V a := by
      change (S.presheaf.map (homOfLE hpre.le).op ≫ S.presheaf.map (homOfLE hpre.ge).op)
        ((p ≫ r).app V a) = _
      rw [← S.presheaf.map_comp]
      change (S.presheaf.map (𝟙 _)) ((p ≫ r).app V a) = _
      rw [S.presheaf.map_id]
      rfl
    rwa [e] at this
  · intro h
    rw [h, map_zero]

theorem exists_sub_mem [IsClosedImmersion p] [IsClosedImmersion (p ≫ r)]
    (D : WeakPoleData r p Um V) (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hV : IsAffineOpen V)
    (m : Γ(X, D.W)) : ∃ (a : Γ(Y, V)) (c : Γ(X, D.W)), m = pb[r, V, D.W, D.le] a + c * D.u := by
  have hpre := D.appLE_marking hUm
  obtain ⟨a, ha⟩ := (p ≫ r).app_surjective V hV (pb[p, D.W, (p ≫ r) ⁻¹ᵁ V, hpre.ge] m)
  have hmem : m - pb[r, V, D.W, D.le] a ∈ Ideal.span {D.u} := by
    rw [← D.ker, Scheme.Hom.ker_apply, RingHom.mem_ker]
    have h1 : p.app D.W = p.appLE D.W ((p ≫ r) ⁻¹ᵁ V) hpre.ge ≫
        S.presheaf.map (homOfLE hpre.le).op := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
    have h2 : (p.appLE D.W ((p ≫ r) ⁻¹ᵁ V) hpre.ge).hom (pb[r, V, D.W, D.le] a) =
        (p ≫ r).app V a := by
      have h3 : r.appLE V D.W D.le ≫ p.appLE D.W ((p ≫ r) ⁻¹ᵁ V) hpre.ge = (p ≫ r).app V := by
        rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      exact congrArg (fun φ => φ.hom a) h3
    rw [h1, CommRingCat.comp_apply, map_sub, h2, ha, sub_self, map_zero]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  exact ⟨a, c, by rw [hc]; ring⟩

theorem exists_global (D : WeakPoleData r p Um V) (hr : ∀ V : Y.Opens, IsIso (r.app V))
    (m : Γ(X, r ⁻¹ᵁ V ⊓ Um)) (n : Γ(X, D.W))
    (h : res[X, D.basic_le] m = res[X, X.basicOpen_le D.u] n) :
    ∃ a : Γ(Y, V), pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] a = m ∧ pb[r, V, D.W, D.le] a = n := by
  have hle : (r ⁻¹ᵁ V ⊓ Um) ⊓ D.W ≤ X.basicOpen D.u := by
    rw [D.basic_u]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  obtain ⟨c, hc1, hc2⟩ := exists_functionGlue (X := X) (T := r ⁻¹ᵁ V)
    (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) D.le
    (fun x hx => by
      rcases Opens.mem_sup.mp (D.cover hx) with h | h
      · exact Opens.mem_sup.mpr (Or.inl ⟨hx, h⟩)
      · exact Opens.mem_sup.mpr (Or.inr h))
    m n (by
      have := congrArg (res[X, hle]) h
      rwa [functionRestrict_restrict, functionRestrict_restrict] at this)
  have := hr V
  refine ⟨(inv (r.app V)) c, ?_⟩
  have hc : pb[r, V, r ⁻¹ᵁ V, le_rfl] ((inv (r.app V)) c) = c := by
    rw [← Scheme.Hom.app_eq_appLE]
    change (inv (r.app V) ≫ r.app V) c = c
    rw [IsIso.inv_hom_id]
    rfl
  constructor
  · rw [← hc1]
    conv_rhs => rw [← hc]
    exact (functionRestrict_appLE r le_rfl _ _).symm
  · rw [← hc2]
    conv_rhs => rw [← hc]
    exact (functionRestrict_appLE r le_rfl _ _).symm

theorem eq_zero_of_appLE_eq_zero (D : WeakPoleData r p Um V) (hr : ∀ V : Y.Opens, IsIso (r.app V))
    (a : Γ(Y, V)) (ha : pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] a = 0) : a = 0 := by
  have hW : pb[r, V, D.W, D.le] a = 0 := by
    apply D.eq_zero_of_restrict_eq_zero D.isAffine le_rfl
    have hle : D.W ⊓ Um ≤ r ⁻¹ᵁ V ⊓ Um := inf_le_inf_right _ D.le
    have := congrArg (res[X, hle]) ha
    rw [functionRestrict_appLE, map_zero] at this
    rwa [functionRestrict_appLE]
  have h0 : res[X, D.basic_le] (0 : Γ(X, r ⁻¹ᵁ V ⊓ Um)) =
      res[X, X.basicOpen_le D.u] (0 : Γ(X, D.W)) := by rw [map_zero, map_zero]
  have hglob : pb[r, V, r ⁻¹ᵁ V, le_rfl] a = 0 := by
    refine X.sheaf.eq_of_locally_eq₂ (U₁ := r ⁻¹ᵁ V ⊓ Um) (U₂ := D.W) (V := r ⁻¹ᵁ V)
      (homOfLE inf_le_left) (homOfLE D.le) (fun x hx => ?_) _ _ ?_ ?_
    · rcases Opens.mem_sup.mp (D.cover hx) with h | h
      · exact Opens.mem_sup.mpr (Or.inl ⟨hx, h⟩)
      · exact Opens.mem_sup.mpr (Or.inr h)
    · change res[X, (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V)] _ =
        res[X, (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V)] 0
      rw [map_zero, functionRestrict_appLE]
      exact ha
    · change res[X, D.le] _ = res[X, D.le] 0
      rw [map_zero, functionRestrict_appLE]
      exact hW
  have := hr V
  have h1 : r.app V a = 0 := by rw [Scheme.Hom.app_eq_appLE]; exact hglob
  have h2 := congrArg (inv (r.app V)) h1
  rw [map_zero] at h2
  change (r.app V ≫ inv (r.app V)) a = 0 at h2
  rwa [IsIso.hom_inv_id] at h2

theorem isUnit_u (D : WeakPoleData r p Um V) : IsUnit (res[X, X.basicOpen_le D.u] D.u) :=
  IsUnit.of_mul_eq_one_right _ D.mul

end WeakPoleData

namespace PoleData

variable {S Y X : Scheme.{u}} {r : X ⟶ Y} {p : S ⟶ X} {Um : X.Opens} {V : Y.Opens}

theorem basic_le (D : PoleData r p Um V) : X.basicOpen D.u ≤ r ⁻¹ᵁ V ⊓ Um :=
  WeakPoleData.basic_le D.toWeakPoleData

theorem eq_zero_of_restrict_eq_zero (D : PoleData r p Um V) {T : X.Opens} (hT : IsAffineOpen T)
    (h : T ≤ D.W) (a : Γ(X, T)) (ha : res[X, (inf_le_left : T ⊓ Um ≤ T)] a = 0) : a = 0 :=
  WeakPoleData.eq_zero_of_restrict_eq_zero D.toWeakPoleData hT h a ha

theorem appLE_marking {V : Y.Opens} (D : PoleData r p Um V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) :
    p ⁻¹ᵁ D.W = (p ≫ r) ⁻¹ᵁ V :=
  WeakPoleData.appLE_marking D.toWeakPoleData hUm

theorem mem_span_iff [IsClosedImmersion p] (D : PoleData r p Um V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (a : Γ(Y, V)) :
    pb[r, V, D.W, D.le] a ∈ Ideal.span {D.u} ↔ (p ≫ r).app V a = 0 :=
  WeakPoleData.mem_span_iff D.toWeakPoleData hUm a

theorem exists_sub_mem [IsClosedImmersion p] [IsClosedImmersion (p ≫ r)]
    (D : PoleData r p Um V) (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hV : IsAffineOpen V)
    (m : Γ(X, D.W)) : ∃ (a : Γ(Y, V)) (c : Γ(X, D.W)), m = pb[r, V, D.W, D.le] a + c * D.u :=
  WeakPoleData.exists_sub_mem D.toWeakPoleData hUm hV m

theorem exists_global (D : PoleData r p Um V) (hr : ∀ V : Y.Opens, IsIso (r.app V))
    (m : Γ(X, r ⁻¹ᵁ V ⊓ Um)) (n : Γ(X, D.W))
    (h : res[X, D.basic_le] m = res[X, X.basicOpen_le D.u] n) :
    ∃ a : Γ(Y, V), pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] a = m ∧ pb[r, V, D.W, D.le] a = n :=
  WeakPoleData.exists_global D.toWeakPoleData hr m n h

theorem eq_zero_of_appLE_eq_zero (D : PoleData r p Um V) (hr : ∀ V : Y.Opens, IsIso (r.app V))
    (a : Γ(Y, V)) (ha : pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] a = 0) : a = 0 :=
  WeakPoleData.eq_zero_of_appLE_eq_zero D.toWeakPoleData hr a ha

theorem isUnit_u (D : PoleData r p Um V) : IsUnit (res[X, X.basicOpen_le D.u] D.u) :=
  WeakPoleData.isUnit_u D.toWeakPoleData

/-- Every function off the marking is a polynomial in `h` with coefficients from the target. -/
theorem exists_eval_h [IsClosedImmersion p] [IsClosedImmersion (p ≫ r)]
    (D : PoleData r p Um V) (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p)
    (hr : ∀ V : Y.Opens, IsIso (r.app V)) (hV : IsAffineOpen V) (m : Γ(X, r ⁻¹ᵁ V ⊓ Um)) :
    ∃ P : Polynomial Γ(Y, V), P.eval₂ pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h = m := by
  have key : ∀ (n : ℕ) (m : Γ(X, r ⁻¹ᵁ V ⊓ Um)),
      (∃ z : Γ(X, D.W), res[X, D.basic_le] m * res[X, X.basicOpen_le D.u] D.u ^ n =
        res[X, X.basicOpen_le D.u] z) →
      ∃ P : Polynomial Γ(Y, V), P.eval₂ pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h = m := by
    intro n
    induction n with
    | zero =>
      rintro m ⟨z, hz⟩
      rw [pow_zero, mul_one] at hz
      obtain ⟨a, ha, -⟩ := D.exists_global hr m z hz
      exact ⟨C a, by rw [eval₂_C, ha]⟩
    | succ n ih =>
      rintro m ⟨z, hz⟩
      obtain ⟨b, c, hbc⟩ := D.exists_sub_mem hUm hV z
      obtain ⟨P, hP⟩ := ih (m - pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] b * D.h ^ (n + 1)) ⟨c, by
        apply D.isUnit_u.mul_right_cancel
        have hb : res[X, D.basic_le] (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] b) =
            res[X, X.basicOpen_le D.u] (pb[r, V, D.W, D.le] b) := by
          rw [functionRestrict_appLE, functionRestrict_appLE]
        rw [hbc, map_add, map_mul] at hz
        have hone : res[X, D.basic_le] D.h ^ (n + 1) *
            res[X, X.basicOpen_le D.u] D.u ^ (n + 1) = 1 := by
          rw [← mul_pow, D.mul, one_pow]
        rw [map_sub, map_mul, map_pow, hb]
        linear_combination hz - (res[X, X.basicOpen_le D.u] (pb[r, V, D.W, D.le] b)) * hone⟩
      exact ⟨P + C b * Polynomial.X ^ (n + 1), by
        rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow, hP, sub_add_cancel]⟩
  have := D.isAffine.isLocalization_basicOpen D.u
  obtain ⟨n, z, hz⟩ := IsLocalization.Away.surj (S := Γ(X, X.basicOpen D.u)) D.u
    (res[X, D.basic_le] m)
  exact key n m ⟨z, hz⟩

/-- Every function on the neighbourhood of the marking is a polynomial in `u`. -/
theorem exists_eval_u [IsClosedImmersion p] [IsClosedImmersion (p ≫ r)] [IsAffineHom (Um.ι ≫ r)]
    (D : PoleData r p Um V) (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p)
    (hr : ∀ V : Y.Opens, IsIso (r.app V)) (hV : IsAffineOpen V)
    (hU : IsAffineOpen (r ⁻¹ᵁ V ⊓ Um)) (s : Γ(X, D.W)) :
    ∃ Q : Polynomial Γ(Y, V), Q.eval₂ pb[r, V, D.W, D.le] D.u = s := by
  have key : ∀ (k : ℕ) (m : Γ(X, r ⁻¹ᵁ V ⊓ Um)) (s : Γ(X, D.W)),
      res[X, X.basicOpen_le D.u] s =
        res[X, D.basic_le] m * res[X, X.basicOpen_le D.u] D.u ^ k →
      ∃ Q : Polynomial Γ(Y, V), Q.eval₂ pb[r, V, D.W, D.le] D.u = s := by
    intro k
    induction k with
    | zero =>
      intro m s h
      rw [pow_zero, mul_one] at h
      obtain ⟨a, -, ha⟩ := D.exists_global hr m s h.symm
      exact ⟨C a, by rw [eval₂_C, ha]⟩
    | succ k ih =>
      intro m s h
      obtain ⟨P, hP⟩ := D.exists_eval_h hUm hr hV m
      have hsplit : m = pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] (P.coeff 0) +
          D.h * P.divX.eval₂ pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h := by
        conv_lhs => rw [← hP, ← X_mul_divX_add P]
        rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, add_comm]
      obtain ⟨Q, hQ⟩ := ih (P.divX.eval₂ pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h)
        (s - pb[r, V, D.W, D.le] (P.coeff 0) * D.u ^ (k + 1)) (by
          have hb : res[X, D.basic_le] (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] (P.coeff 0)) =
              res[X, X.basicOpen_le D.u] (pb[r, V, D.W, D.le] (P.coeff 0)) := by
            rw [functionRestrict_appLE, functionRestrict_appLE]
          rw [hsplit, map_add, map_mul, hb] at h
          rw [map_sub, map_mul, map_pow, h]
          linear_combination (res[X, D.basic_le]
            (P.divX.eval₂ pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h) *
              res[X, X.basicOpen_le D.u] D.u ^ k) * D.mul)
      exact ⟨Q + C (P.coeff 0) * Polynomial.X ^ (k + 1), by
        rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow, hQ, sub_add_cancel]⟩
  have hbh : X.basicOpen D.h ≤ X.basicOpen D.u := D.basic_h.le
  have := hU.isLocalization_basicOpen D.h
  obtain ⟨k, m, hm⟩ := IsLocalization.Away.surj (S := Γ(X, X.basicOpen D.h)) D.h
    (res[X, hbh.trans (X.basicOpen_le D.u)] s)
  have hm' : res[X, hbh.trans (X.basicOpen_le D.u)] s * res[X, X.basicOpen_le D.h] D.h ^ k =
      res[X, X.basicOpen_le D.h] m := hm
  have h2 := congrArg (res[X, D.basic_h.ge]) hm'
  rw [map_mul, map_pow, functionRestrict_restrict, functionRestrict_restrict,
    functionRestrict_restrict] at h2
  refine key k m s ?_
  have hone : res[X, D.basic_le] D.h ^ k * res[X, X.basicOpen_le D.u] D.u ^ k = 1 := by
    rw [← mul_pow, D.mul, one_pow]
  linear_combination (res[X, X.basicOpen_le D.u] D.u ^ k) * h2 -
    (res[X, X.basicOpen_le D.u] s) * hone

/-- The top coefficient of a polynomial relation satisfied by `h` vanishes on the marking. -/
theorem marking_app_coeff_eq_zero [IsClosedImmersion p] (D : PoleData r p Um V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (n : ℕ) (P : Polynomial Γ(Y, V))
    (hn : P.natDegree ≤ n + 1)
    (hP : P.eval₂ pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h = 0) :
    (p ≫ r).app V (P.coeff (n + 1)) = 0 := by
  set a := P.coeff (n + 1) with ha
  rw [← D.mem_span_iff hUm a]
  have hq : (reflect (n + 1) P).eval₂ pb[r, V, D.W, D.le] D.u = 0 := by
    apply D.eq_zero_of_restrict_eq_zero D.isAffine le_rfl
    have hle : D.W ⊓ Um ≤ X.basicOpen D.u := D.basic_u.ge
    have hZ : res[X, X.basicOpen_le D.u]
        ((reflect (n + 1) P).eval₂ pb[r, V, D.W, D.le] D.u) = 0 := by
      let : Invertible (res[X, D.basic_le] D.h) :=
        ⟨res[X, X.basicOpen_le D.u] D.u, (mul_comm _ _).trans D.mul, D.mul⟩
      have e := eval₂_reflect_mul_pow
        ((res[X, X.basicOpen_le D.u]).comp pb[r, V, D.W, D.le])
        (res[X, D.basic_le] D.h) (n + 1) P hn
      have einv : ⅟ (res[X, D.basic_le] D.h) = res[X, X.basicOpen_le D.u] D.u :=
        invOf_eq_right_inv D.mul
      have ecomp : (res[X, X.basicOpen_le D.u]).comp pb[r, V, D.W, D.le] =
          (res[X, D.basic_le]).comp pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] :=
        RingHom.ext fun x => by
          simp only [RingHom.comp_apply, functionRestrict_appLE]
      have e0 : P.eval₂ ((res[X, X.basicOpen_le D.u]).comp pb[r, V, D.W, D.le])
          (res[X, D.basic_le] D.h) = 0 := by
        rw [ecomp, ← hom_eval₂, hP, map_zero]
      rw [einv, e0] at e
      rw [hom_eval₂]
      exact (isUnit_of_invertible (res[X, D.basic_le] D.h)).pow (n + 1)
        |>.mul_left_eq_zero.mp e
    have := congrArg (res[X, hle]) hZ
    rwa [functionRestrict_restrict, map_zero] at this
  rw [← X_mul_divX_add (reflect (n + 1) P), eval₂_add, eval₂_mul, eval₂_X, eval₂_C,
    coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero, ← ha] at hq
  rw [Ideal.mem_span_singleton']
  exact ⟨-(divX (reflect (n + 1) P)).eval₂ pb[r, V, D.W, D.le] D.u,
    by linear_combination -hq⟩

end PoleData

section Two

variable {S Y X X' : Scheme.{u}} {r : X ⟶ Y} {p : S ⟶ X} {Um : X.Opens}
  {r' : X' ⟶ Y} {p' : S ⟶ X'} {Um' : X'.Opens} {V : Y.Opens}

/-- Two pole charts whose functions satisfy the same linear relations over the target satisfy
the same polynomial relations. -/
theorem poleData_eval_h_eq_zero [IsClosedImmersion p] [IsClosedImmersion p']
    (D : PoleData r p Um V) (D' : PoleData r' p' Um' V)
    (hUm' : ∀ x, x ∈ Um' ↔ x ∉ Set.range p') (hr' : ∀ V : Y.Opens, IsIso (r'.app V))
    (hpp : p ≫ r = p' ≫ r')
    (hrel : ∀ f : Γ(Y, V), (p ≫ r).app V f = 0 → ∃ c : Γ(Y, V),
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] f * D.h = pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] c ∧
      pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] f * D'.h =
        pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] c)
    (P : Polynomial Γ(Y, V))
    (hP : P.eval₂ pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] D'.h = 0) :
    P.eval₂ pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h = 0 := by
  have key : ∀ (n : ℕ) (P : Polynomial Γ(Y, V)), P.natDegree ≤ n →
      P.eval₂ pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] D'.h = 0 →
      P.eval₂ pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h = 0 := by
    intro n
    induction n with
    | zero =>
      intro P hn hP
      rw [eq_C_of_natDegree_le_zero hn] at hP ⊢
      rw [eval₂_C] at hP ⊢
      rw [D'.eq_zero_of_appLE_eq_zero hr' _ hP, map_zero]
    | succ n ih =>
      intro P hn hP
      set a := P.coeff (n + 1) with ha
      have h1 : (p' ≫ r').app V a = 0 := D'.marking_app_coeff_eq_zero hUm' n P hn hP
      have h0 : (p ≫ r).app V a = 0 := by
        have congr : ∀ g g' : S ⟶ Y, g = g' → g.app V a = 0 → g'.app V a = 0 := by
          rintro g g' rfl h
          exact h
        exact congr _ _ hpp.symm h1
      obtain ⟨c, hc, hc'⟩ := hrel a h0
      set P₂ := P - C a * Polynomial.X ^ (n + 1) + C c * Polynomial.X ^ n with hP₂
      have hdeg : P₂.natDegree ≤ n := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro m hm
        rw [hP₂, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
          ite_eq_right (show m ≠ n by omega), add_zero]
        split_ifs with h
        · rw [h, ← ha, sub_self]
        · rw [sub_zero]
          exact coeff_eq_zero_of_natDegree_lt (by omega)
      have e : ∀ {T : Type u} [CommRing T] (i : Γ(Y, V) →+* T) (x : T), i a * x = i c →
          P₂.eval₂ i x = P.eval₂ i x := by
        intro T _ i x h
        rw [hP₂, eval₂_add, eval₂_sub, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_X_pow,
          eval₂_X_pow, ← h, pow_succ]
        ring
      have := ih P₂ hdeg (by rw [e _ _ hc']; exact hP)
      rwa [e _ _ hc] at this
  exact key _ P le_rfl hP

/-- The same for the reciprocal functions on the neighbourhoods of the markings. -/
theorem poleData_eval_u_eq_zero [IsClosedImmersion p] [IsClosedImmersion p']
    (D : PoleData r p Um V) (D' : PoleData r' p' Um' V)
    (hU' : IsAffineOpen (r' ⁻¹ᵁ V ⊓ Um'))
    (hh : ∀ P : Polynomial Γ(Y, V),
      P.eval₂ pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] D'.h = 0 →
      P.eval₂ pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h = 0)
    (Q : Polynomial Γ(Y, V)) (hQ : Q.eval₂ pb[r', V, D'.W, D'.le] D'.u = 0) :
    Q.eval₂ pb[r, V, D.W, D.le] D.u = 0 := by
  have rv : ∀ {Z : Scheme.{u}} {s : Z ⟶ Y} {q : S ⟶ Z} {O : Z.Opens} (E : PoleData s q O V),
      (res[Z, E.basic_le] ((reflect Q.natDegree Q).eval₂ pb[s, V, s ⁻¹ᵁ V ⊓ O, inf_le_left] E.h))
        * res[Z, Z.basicOpen_le E.u] E.u ^ Q.natDegree =
      res[Z, Z.basicOpen_le E.u] (Q.eval₂ pb[s, V, E.W, E.le] E.u) := by
    intro Z s q O E
    let : Invertible (res[Z, Z.basicOpen_le E.u] E.u) :=
      ⟨res[Z, E.basic_le] E.h, E.mul, (mul_comm _ _).trans E.mul⟩
    have einv : ⅟ (res[Z, Z.basicOpen_le E.u] E.u) = res[Z, E.basic_le] E.h :=
      invOf_eq_right_inv ((mul_comm _ _).trans E.mul)
    have ecomp : (res[Z, E.basic_le]).comp pb[s, V, s ⁻¹ᵁ V ⊓ O, inf_le_left] =
        (res[Z, Z.basicOpen_le E.u]).comp pb[s, V, E.W, E.le] :=
      RingHom.ext fun x => by simp only [RingHom.comp_apply, functionRestrict_appLE]
    have e := eval₂_reflect_mul_pow ((res[Z, Z.basicOpen_le E.u]).comp pb[s, V, E.W, E.le])
      (res[Z, Z.basicOpen_le E.u] E.u) Q.natDegree Q le_rfl
    rw [einv] at e
    rw [hom_eval₂, hom_eval₂, ecomp]
    exact e
  have h1 : res[X', D'.basic_le]
      ((reflect Q.natDegree Q).eval₂ pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] D'.h) = 0 := by
    have e := rv D'
    rw [hQ, map_zero] at e
    exact (D'.isUnit_u.pow _).mul_left_eq_zero.mp e
  have h2 : res[X', X'.basicOpen_le D'.h]
      ((reflect Q.natDegree Q).eval₂ pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] D'.h) = 0 := by
    have := congrArg (res[X', D'.basic_h.le]) h1
    rwa [functionRestrict_restrict, map_zero] at this
  have := hU'.isLocalization_basicOpen D'.h
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers D'.h)
    Γ(X', X'.basicOpen D'.h) _).mp h2
  have h3 := hh (Polynomial.X ^ N * reflect Q.natDegree Q) (by
    rw [eval₂_mul, eval₂_X_pow]
    exact hN)
  rw [eval₂_mul, eval₂_X_pow] at h3
  have h4 : res[X, D.basic_le]
      ((reflect Q.natDegree Q).eval₂ pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h) = 0 := by
    have := congrArg (res[X, D.basic_le]) h3
    rw [map_mul, map_pow, map_zero] at this
    exact ((IsUnit.of_mul_eq_one _ D.mul).pow N).mul_right_eq_zero.mp this
  apply D.eq_zero_of_restrict_eq_zero D.isAffine le_rfl
  have e := rv D
  rw [h4, zero_mul] at e
  have := congrArg (res[X, D.basic_u.ge]) e.symm
  rwa [functionRestrict_restrict, map_zero] at this

end Two

end HodgeAtoms
