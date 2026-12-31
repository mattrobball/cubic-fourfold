module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import Mathlib.Tactic.Linarith

/-!
# Faces on one side of the vertical direction

A simplicial cone `η` in `E × ℝ` spanned by independent vectors `g k` whose span contains the
vertical vector `(0, 1) = ∑ sₖ gₖ` has a face `τ` on one side when the `sₖ` with `gₖ ∈ τ` are all
nonnegative or all nonpositive. For cones of a cobordism this is codefiniteness of `τ`
(Abramovich, Matsuki, Rashid, arXiv:math/9803126v2, Definition 5.3): the `sₖ` are, up to positive
factors, the coefficients of the relation of the circuit.
-/

public section

namespace HodgeAtoms

variable {E E' ι κ : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- `τ` is on one side in `η`: for every finite independent family spanning the cone `η` and every
expression of the vertical vector in it, the coefficients of the generators in `τ` have one weak
sign. -/
@[blueprint "cone_one_sided_face"]
def IsOneSided (η τ : PointedCone ℝ (E × ℝ)) : Prop :=
  ∀ (m : ℕ) (g : Fin m → E × ℝ) (s : Fin m → ℝ), LinearIndependent ℝ g →
    η = PointedCone.hull ℝ (Set.range g) → ∑ k, s k • g k = (0, 1) →
      (∀ k, g k ∈ τ → 0 ≤ s k) ∨ ∀ k, g k ∈ τ → s k ≤ 0

/-- The condition for a family indexed by any finite type. -/
theorem IsOneSided.sign [Fintype ι] {η τ : PointedCone ℝ (E × ℝ)} (h : IsOneSided η τ)
    {g : ι → E × ℝ} {s : ι → ℝ} (hg : LinearIndependent ℝ g)
    (hη : η = PointedCone.hull ℝ (Set.range g)) (hs : ∑ k, s k • g k = (0, 1)) :
    (∀ k, g k ∈ τ → 0 ≤ s k) ∨ ∀ k, g k ∈ τ → s k ≤ 0 := by
  let e := Fintype.equivFin ι
  have h1 := h (Fintype.card ι) (g ∘ e.symm) (s ∘ e.symm) (hg.comp _ e.symm.injective)
    (by rw [hη, e.symm.surjective.range_comp]) (by
      rw [← hs]
      exact e.symm.sum_comp fun k => s k • g k)
  refine h1.imp (fun h k hk => ?_) fun h k hk => ?_
  · simpa using h (e k) (by simpa using hk)
  · simpa using h (e k) (by simpa using hk)

/-- A smaller cone is still on one side. -/
theorem IsOneSided.mono {η τ τ' : PointedCone ℝ (E × ℝ)} (h : IsOneSided η τ) (hle : τ' ≤ τ) :
    IsOneSided η τ' := fun m g s hg hη hs =>
  (h m g s hg hη hs).imp (fun h k hk => h k (hle hk)) fun h k hk => h k (hle hk)

/-- A face which is not on one side contains a generator with positive and one with negative
coefficient. -/
theorem exists_of_not_isOneSided {η τ : PointedCone ℝ (E × ℝ)} (h : ¬ IsOneSided η τ) :
    ∃ (m : ℕ) (g : Fin m → E × ℝ) (s : Fin m → ℝ), LinearIndependent ℝ g ∧
      η = PointedCone.hull ℝ (Set.range g) ∧ ∑ k, s k • g k = (0, 1) ∧
      (∃ k, g k ∈ τ ∧ s k < 0) ∧ ∃ k, g k ∈ τ ∧ 0 < s k := by
  rw [IsOneSided] at h
  push Not at h
  obtain ⟨m, g, s, hg, hη, hs, ⟨k, hk, hk'⟩, l, hl, hl'⟩ := h
  exact ⟨m, g, s, hg, hη, hs, ⟨k, hk, hk'⟩, l, hl, hl'⟩

/-- Two independent families spanning the same cone agree up to order and positive factors. -/
theorem exists_smul_of_hull_range_eq [Fintype ι] [Fintype κ] {V : Type*} [AddCommGroup V]
    [Module ℝ V] {g : ι → V} {g' : κ → V} (hg : LinearIndependent ℝ g)
    (hg' : LinearIndependent ℝ g')
    (h : PointedCone.hull ℝ (Set.range g) = PointedCone.hull ℝ (Set.range g')) (a : κ) :
    ∃ b : ι, ∃ β : ℝ, 0 < β ∧ g b = β • g' a ∧
      ∀ (s : ι → ℝ) (s' : κ → ℝ), ∑ k, s k • g k = ∑ k, s' k • g' k → s' a = β * s b := by
  classical
  have hA : ∀ a : κ, ∃ c : ι → ℝ, (∀ k, 0 ≤ c k) ∧ ∑ k, c k • g k = g' a := by
    intro a
    have hmem : g' a ∈ PointedCone.hull ℝ (Set.range g) :=
      h ▸ PointedCone.subset_hull ⟨a, rfl⟩
    obtain ⟨c, -, hc, he⟩ := (PointedCone.mem_hull_image_iff_sum (v := g) (A := Set.univ)).1
      (by rwa [Set.image_univ])
    exact ⟨c, hc, he⟩
  have hB : ∀ b : ι, ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ ∑ k, c k • g' k = g b := by
    intro b
    have hmem : g b ∈ PointedCone.hull ℝ (Set.range g') :=
      h ▸ PointedCone.subset_hull ⟨b, rfl⟩
    obtain ⟨c, -, hc, he⟩ := (PointedCone.mem_hull_image_iff_sum (v := g') (A := Set.univ)).1
      (by rwa [Set.image_univ])
    exact ⟨c, hc, he⟩
  choose A hA0 hA using hA
  choose B hB0 hB using hB
  have hAB : ∀ a c : κ, ∑ b, A a b * B b c = if c = a then 1 else 0 := by
    intro a c
    have h1 : ∑ c, (∑ b, A a b * B b c) • g' c = ∑ c, (if c = a then (1 : ℝ) else 0) • g' c := by
      simp only [Finset.sum_smul, mul_smul, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, hB, hA]
    exact congrFun (hg'.fintypeLinearCombination_injective (by
      simpa only [Fintype.linearCombination_apply] using h1)) c
  obtain ⟨b, hb⟩ : ∃ b, A a b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := hA a
    simp only [hcon, zero_smul, Finset.sum_const_zero] at h1
    exact hg'.ne_zero a h1.symm
  have hb0 : 0 < A a b := lt_of_le_of_ne (hA0 a b) hb.symm
  -- the generator `g b` is a multiple of `g' a`
  have hBz : ∀ c, c ≠ a → B b c = 0 := by
    intro c hc
    have h1 := hAB a c
    rw [ite_eq_right hc] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hA0 a k) (hB0 k c)).1 h1 b
      (Finset.mem_univ b)
    exact (mul_eq_zero.1 h2).resolve_left hb
  have hgb : g b = B b a • g' a := by
    rw [← hB b]
    exact Finset.sum_eq_single a (fun c _ hc => by rw [hBz c hc, zero_smul])
      fun h => absurd (Finset.mem_univ a) h
  have hBa : 0 < B b a := by
    refine lt_of_le_of_ne (hB0 b a) fun h0 => hg.ne_zero b ?_
    rw [hgb, ← h0, zero_smul]
  refine ⟨b, B b a, hBa, hgb, fun s s' hss => ?_⟩
  -- no other `g k` involves `g' a`
  have hAz : ∀ k, k ≠ b → A a k = 0 := by
    intro k hk
    have h1 : ∑ j, A a j • g j = ∑ j, (if j = b then (B b a)⁻¹ else 0) • g j := by
      rw [hA a]
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hgb, inv_smul_smul₀ hBa.ne']
    have h2 := congrFun (hg.fintypeLinearCombination_injective (by
      simpa only [Fintype.linearCombination_apply] using h1)) k
    simpa [hk] using h2
  have hBk : ∀ k, k ≠ b → B k a = 0 := by
    intro k hk
    by_contra hne
    have hka : 0 < B k a := lt_of_le_of_ne (hB0 k a) (Ne.symm hne)
    -- `g' a` is a multiple of `g b`, so `g k` would dominate a multiple of `g b`
    have h1 : ∑ j, (if j = k then (1 : ℝ) else 0) • g j =
        ∑ j, (∑ c, B k c * A c j) • g j := by
      simp only [Finset.sum_smul, mul_smul, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, hA, hB]
    have h2 : (if b = k then (1 : ℝ) else 0) = ∑ c, B k c * A c b :=
      congrFun (hg.fintypeLinearCombination_injective (by
        simpa only [Fintype.linearCombination_apply] using h1)) b
    rw [ite_eq_right (Ne.symm hk)] at h2
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
      mul_nonneg (hB0 k c) (hA0 c b)).1 h2.symm a (Finset.mem_univ a)
    exact (mul_pos hka hb0).ne' h3
  have h1 : ∑ c, (∑ k, s k * B k c) • g' c = ∑ c, s' c • g' c := by
    rw [← hss]
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, hB]
  have h2 : ∑ k, s k * B k a = s' a := congrFun (hg'.fintypeLinearCombination_injective (by
    simpa only [Fintype.linearCombination_apply] using h1)) a
  rw [← h2, Finset.sum_eq_single b (fun k _ hk => by rw [hBk k hk, mul_zero])
    fun h => absurd (Finset.mem_univ b) h, mul_comm]

/-- One family with coefficients of one sign on `τ` is enough. -/
theorem isOneSided_of_sign [Fintype ι] {η τ : PointedCone ℝ (E × ℝ)} {g : ι → E × ℝ} {s : ι → ℝ}
    (hg : LinearIndependent ℝ g) (hη : η = PointedCone.hull ℝ (Set.range g))
    (hs : ∑ k, s k • g k = (0, 1))
    (hsign : (∀ k, g k ∈ τ → 0 ≤ s k) ∨ ∀ k, g k ∈ τ → s k ≤ 0) : IsOneSided η τ := by
  intro m g' s' hg' hη' hs'
  have key : ∀ a, g' a ∈ τ → ∃ b, g b ∈ τ ∧ ∃ β : ℝ, 0 < β ∧ s' a = β * s b := by
    intro a ha
    obtain ⟨b, β, hβ, hb, h⟩ := exists_smul_of_hull_range_eq hg hg' (hη.symm.trans hη') a
    exact ⟨b, hb ▸ τ.smul_mem hβ.le ha, β, hβ, h s s' (hs.trans hs'.symm)⟩
  refine hsign.imp (fun h a ha => ?_) fun h a ha => ?_
  · obtain ⟨b, hb, β, hβ, e⟩ := key a ha
    rw [e]; exact mul_nonneg hβ.le (h b hb)
  · obtain ⟨b, hb, β, hβ, e⟩ := key a ha
    rw [e]; exact mul_nonpos_of_nonneg_of_nonpos hβ.le (h b hb)

/-- The condition is unchanged under an injective linear map of the horizontal space. -/
theorem isOneSided_map_iff {j : E →ₗ[ℝ] E'} (hj : Function.Injective j)
    {η τ : PointedCone ℝ (E × ℝ)} :
    IsOneSided (η.map (j.prodMap LinearMap.id)) (τ.map (j.prodMap LinearMap.id)) ↔
      IsOneSided η τ := by
  have hJ : Function.Injective (j.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (hj h1) h2
  have hvert : j.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (0, 1) = (0, 1) :=
    Prod.ext (map_zero j) rfl
  have hmem : ∀ (σ : PointedCone ℝ (E × ℝ)) x,
      j.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) x ∈ σ.map (j.prodMap LinearMap.id) ↔ x ∈ σ := by
    intro σ x
    refine ⟨fun h => ?_, fun h => PointedCone.mem_map.2 ⟨x, h, rfl⟩⟩
    obtain ⟨y, hy, hyx⟩ := PointedCone.mem_map.1 h
    exact hJ hyx ▸ hy
  have hhull : ∀ {m : ℕ} (g : Fin m → E × ℝ),
      (PointedCone.hull ℝ (Set.range g)).map (j.prodMap LinearMap.id) =
        PointedCone.hull ℝ (Set.range fun k => j.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (g k)) := by
    intro m g
    refine le_antisymm (fun y hy => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨x, hx, rfl⟩ := PointedCone.mem_map.1 hy
      obtain ⟨c, -, hc, rfl⟩ := (PointedCone.mem_hull_image_iff_sum (v := g) (A := Set.univ)).1
        (by rwa [Set.image_univ])
      simp only [map_sum, map_smul]
      exact Submodule.sum_mem _ fun k _ =>
        PointedCone.smul_mem _ (hc k) (PointedCone.subset_hull ⟨k, rfl⟩)
    · rintro _ ⟨k, rfl⟩
      exact PointedCone.mem_map.2 ⟨g k, PointedCone.subset_hull ⟨k, rfl⟩, rfl⟩
  constructor
  · intro h m g s hg hη hs
    refine (h m (fun k => j.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (g k)) s
      (hg.map' _ (LinearMap.ker_eq_bot.2 hJ)) (by rw [hη, hhull]) ?_).imp
      (fun h k hk => h k ((hmem τ _).2 hk)) fun h k hk => h k ((hmem τ _).2 hk)
    simp only [← map_smul, ← map_sum, hs, hvert]
  · intro h m g' s hg' hη hs
    have hpre : ∀ k, ∃ x ∈ η, j.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) x = g' k := fun k =>
      PointedCone.mem_map.1 (hη ▸ PointedCone.subset_hull ⟨k, rfl⟩)
    choose g hgη hgg' using hpre
    obtain rfl : (fun k => j.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (g k)) = g' := funext hgg'
    have hη' : η = PointedCone.hull ℝ (Set.range g) := by
      have h1 := hη.trans (hhull g).symm
      ext x
      rw [← hmem η x, h1, hmem]
    refine (h m g s (LinearIndependent.of_comp _ hg') hη' (hJ ?_)).imp
      (fun h k hk => h k ((hmem τ _).1 hk)) fun h k hk => h k ((hmem τ _).1 hk)
    rw [hvert, ← hs]
    simp only [map_sum, map_smul]

/-- One-sidedness only depends on the part of `τ` inside `η`. -/
theorem isOneSided_inf_iff {η τ : PointedCone ℝ (E × ℝ)} :
    IsOneSided η (τ ⊓ η) ↔ IsOneSided η τ := by
  refine ⟨fun h m g s hg hη hs => ?_, fun h => h.mono inf_le_left⟩
  have hgη : ∀ k, g k ∈ η := fun k => hη ▸ PointedCone.subset_hull ⟨k, rfl⟩
  exact (h m g s hg hη hs).imp (fun h k hk => h k ⟨hk, hgη k⟩) fun h k hk => h k ⟨hk, hgη k⟩

/-- One-sidedness in the image of a cone under an injective map. -/
theorem isOneSided_map_left_iff {j : E →ₗ[ℝ] E'} (hj : Function.Injective j)
    {η : PointedCone ℝ (E × ℝ)} {τ : PointedCone ℝ (E' × ℝ)} :
    IsOneSided (η.map (j.prodMap LinearMap.id)) τ ↔
      IsOneSided η (τ.comap (j.prodMap LinearMap.id)) := by
  have h1 : τ ⊓ η.map (j.prodMap LinearMap.id) =
      (τ.comap (j.prodMap LinearMap.id) ⊓ η).map (j.prodMap LinearMap.id) := by
    refine SetLike.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩
    · obtain ⟨hw, hw'⟩ := Submodule.mem_inf.1 hw
      obtain ⟨p, hp, rfl⟩ := PointedCone.mem_map.1 hw'
      exact PointedCone.mem_map.2 ⟨p, ⟨hw, hp⟩, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := PointedCone.mem_map.1 hw
      obtain ⟨hp, hp'⟩ := Submodule.mem_inf.1 hp
      exact ⟨hp, PointedCone.mem_map.2 ⟨p, hp', rfl⟩⟩
  rw [← isOneSided_inf_iff, h1, isOneSided_map_iff hj, isOneSided_inf_iff]

/-- A cone on one side in a simplicial cone is on one side in every face of it. -/
theorem IsOneSided.of_isFaceOf {η δ τ : PointedCone ℝ (E × ℝ)} (h : IsOneSided η τ)
    {ι : Type*} [Fintype ι] {g : ι → E × ℝ} (hg : LinearIndependent ℝ g)
    (hη : η = PointedCone.hull ℝ (Set.range g)) (hδ : δ.IsFaceOf η) : IsOneSided δ τ := by
  classical
  intro m g' s hg' hδg' hs
  let S := {k : ι // g k ∈ δ}
  let gS : S → E × ℝ := fun k => g k.1
  have hgS : LinearIndependent ℝ gS := hg.comp _ Subtype.val_injective
  have hδS : δ = PointedCone.hull ℝ (Set.range gS) :=
    (PointedCone.Face.eq_hull_image ⟨δ, hδ⟩ hη).trans (congrArg _ (Set.image_eq_range _ _))
  have hspan : (0, 1) ∈ Submodule.span ℝ (Set.range gS) := by
    rw [← hs]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    exact PointedCone.hull_le_span ℝ _ (hδS ▸ hδg' ▸ PointedCone.subset_hull ⟨k, rfl⟩)
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hspan
  have hfull : ∑ k, Function.extend (Subtype.val : S → ι) t 0 k • g k = (0, 1) := by
    rw [← ht]
    refine (Fintype.sum_of_injective (Subtype.val : S → ι) Subtype.val_injective _ _
      (fun k hk => ?_) fun k => ?_).symm
    · rw [Function.extend_apply' t (0 : ι → ℝ) k hk, Pi.zero_apply, zero_smul]
    · rw [Subtype.val_injective.extend_apply t 0 k]
  have key : ∀ a, ∃ b : S, ∃ β : ℝ, 0 < β ∧ g b.1 = β • g' a ∧
      s a = β * Function.extend (Subtype.val : S → ι) t 0 b.1 := by
    intro a
    obtain ⟨b, β, hβ, hb, hc⟩ := exists_smul_of_hull_range_eq hgS hg' (hδS.symm.trans hδg') a
    exact ⟨b, β, hβ, hb, by rw [Subtype.val_injective.extend_apply t 0 b, hc t s (ht.trans hs.symm)]⟩
  refine (h.sign hg hη hfull).imp (fun h k hk => ?_) fun h k hk => ?_
  · obtain ⟨b, β, hβ, hb, hsk⟩ := key k
    rw [hsk]
    exact mul_nonneg hβ.le (h _ (hb ▸ τ.smul_mem hβ.le hk))
  · obtain ⟨b, β, hβ, hb, hsk⟩ := key k
    rw [hsk]
    exact mul_nonpos_of_nonneg_of_nonpos hβ.le (h _ (hb ▸ τ.smul_mem hβ.le hk))

end HodgeAtoms
