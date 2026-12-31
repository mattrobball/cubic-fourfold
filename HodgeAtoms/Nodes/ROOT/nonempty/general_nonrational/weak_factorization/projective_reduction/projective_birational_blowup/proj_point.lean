module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

public section

universe u

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

namespace HodgeAtoms

variable {A B : Type u} [CommRing A] [CommRing B] {σ τ : Type u} [SetLike σ A]
  [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  (ℬ : ℕ → τ) [GradedRing ℬ] {K : Type u} [Field K]

/-- The evaluation of the degree-zero fractions `a / fⁿ` at a ring map to a field that does not
vanish at `f`. -/
noncomputable def awayEval (E : A →+* K) (f : A) (hf : E f ≠ 0) : Away 𝒜 f →+* K :=
  (Localization.awayLift E f (IsUnit.mk0 _ hf)).comp
    (algebraMap (Away 𝒜 f) (Localization.Away f))

/-- The evaluation of `a / fⁿ` is `E a / E f ^ n`. -/
theorem awayEval_mk (E : A →+* K) {f : A} (hf : E f ≠ 0) {d : ℕ} (hd : f ∈ 𝒜 d) (n : ℕ) (a : A)
    (ha : a ∈ 𝒜 (n • d)) : awayEval 𝒜 E f hf (Away.mk 𝒜 hd n a ha) = E a / E f ^ n := by
  rw [awayEval, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    div_eq_mul_inv, ← inv_pow]
  exact Localization.awayLift_mk E f a (E f)⁻¹ (mul_inv_cancel₀ hf) n

/-- The point of `Proj` with values in a field given by a ring map that does not vanish at the
homogeneous element `f` of positive degree. -/
noncomputable def projPoint (E : A →+* K) {f : A} {d : ℕ} (hd : f ∈ 𝒜 d) (hd0 : 0 < d)
    (hf : E f ≠ 0) : Spec (.of K) ⟶ Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom (awayEval 𝒜 E f hf)) ≫ Proj.awayι 𝒜 f hd hd0

/-- The point factors through the chart of the element `f`. -/
theorem projPoint_def (E : A →+* K) {f : A} {d : ℕ} (hd : f ∈ 𝒜 d) (hd0 : 0 < d) (hf : E f ≠ 0) :
    projPoint 𝒜 E hd hd0 hf =
      Spec.map (CommRingCat.ofHom (awayEval 𝒜 E f hf)) ≫ Proj.awayι 𝒜 f hd hd0 := by
  rfl

/-- Passing to a multiple of the denominator does not change the point. -/
theorem projPoint_mul (E : A →+* K) {f g x : A} {d e : ℕ} (hd : f ∈ 𝒜 d) (hd0 : 0 < d)
    (he : g ∈ 𝒜 e) (hx : x = f * g) (hf : E f ≠ 0) (hx0 : E x ≠ 0) {k : ℕ} (hk : k = d + e)
    (hxk : x ∈ 𝒜 k) (hk0 : 0 < k) :
    projPoint 𝒜 E hd hd0 hf = projPoint 𝒜 E hxk hk0 hx0 := by
  subst hk
  have h : (awayEval 𝒜 E x hx0).comp (awayMap 𝒜 he hx) = awayEval 𝒜 E f hf := by
    refine RingHom.ext fun z => ?_
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hd z
    rw [RingHom.comp_apply, awayMap_mk, awayEval_mk, awayEval_mk]
    have hg : E g ≠ 0 := fun h0 => hx0 (by rw [hx, map_mul, h0, mul_zero])
    rw [hx, map_mul, map_mul, map_pow, mul_pow, mul_div_mul_right _ _ (pow_ne_zero _ hg)]
  rw [projPoint, projPoint, ← Proj.SpecMap_awayMap_awayι 𝒜 hd hd0 he hx, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

/-- The point does not depend on the homogeneous element used to define it. -/
theorem projPoint_eq (E : A →+* K) {f g : A} {d e : ℕ} (hd : f ∈ 𝒜 d) (hd0 : 0 < d)
    (hf : E f ≠ 0) (he : g ∈ 𝒜 e) (he0 : 0 < e) (hg : E g ≠ 0) :
    projPoint 𝒜 E hd hd0 hf = projPoint 𝒜 E he he0 hg := by
  have h0 : E (f * g) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hf hg
  have hm : f * g ∈ 𝒜 (d + e) := SetLike.mul_mem_graded hd he
  have hk0 : 0 < d + e := hd0.trans_le (d.le_add_right e)
  exact (projPoint_mul 𝒜 E hd hd0 he rfl hf h0 rfl hm hk0).trans
    (projPoint_mul 𝒜 E he he0 hd (mul_comm f g) hg h0 (add_comm d e) hm hk0).symm

/-- The morphism of `Proj` of a graded ring map sends the point of `E` to the point of the
composite. -/
theorem projPoint_comp_map (φ : 𝒜 →+*ᵍ ℬ)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    (E : B →+* K) (F : A →+* K) (hEF : ∀ a, F a = E (φ a)) {f : A} {d : ℕ} (hd : f ∈ 𝒜 d)
    (hd0 : 0 < d) (hf : F f ≠ 0) {g : B} (hg : φ f = g) (hgd : g ∈ ℬ d) (hf' : E g ≠ 0) :
    projPoint ℬ E hgd hd0 hf' ≫ Proj.map φ hφ = projPoint 𝒜 F hd hd0 hf := by
  subst hg
  have h : (awayEval ℬ E (φ f) hf').comp (Away.map φ f) = awayEval 𝒜 F f hf := by
    refine RingHom.ext fun z => ?_
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hd z
    rw [RingHom.comp_apply, Away.map_mk, awayEval_mk, awayEval_mk, hEF, hEF]
  rw [projPoint, projPoint, Category.assoc, Proj.awayι_comp_map φ hφ hd0 f hd, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

/-- Two equal points given by maps that do not vanish at the same element have the same values. -/
theorem awayEval_eq_of_projPoint_eq {E F : A →+* K} {f : A} {d : ℕ} (hd : f ∈ 𝒜 d) (hd0 : 0 < d)
    (hE : E f ≠ 0) (hF : F f ≠ 0) (h : projPoint 𝒜 E hd hd0 hE = projPoint 𝒜 F hd hd0 hF) :
    awayEval 𝒜 E f hE = awayEval 𝒜 F f hF := by
  rw [projPoint, projPoint, cancel_mono] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

/-- If no nonzero homogeneous element is killed by the ring map `E`, the point of `Proj` given by
`E` is dense. -/
theorem denseRange_projPoint (E : A →+* K) (hE : ∀ n, ∀ a ∈ 𝒜 n, E a = 0 → a = 0) {f : A} {d : ℕ}
    (hd : f ∈ 𝒜 d) (hd0 : 0 < d) (hf : E f ≠ 0) : DenseRange (projPoint 𝒜 E hd hd0 hf) := by
  have hchart : ∀ (g : A) (e : ℕ) (he : g ∈ 𝒜 e) (hg : E g ≠ 0),
      DenseRange (Spec.map (CommRingCat.ofHom (awayEval 𝒜 E g hg))) := by
    intro g e he hg
    have hinj : Function.Injective (awayEval 𝒜 E g hg) := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 he z
      rw [awayEval_mk, div_eq_zero_iff, or_iff_left (pow_ne_zero _ hg)] at hz
      obtain rfl := hE _ a ha hz
      refine HomogeneousLocalization.val_injective _ ?_
      rw [Away.val_mk, Localization.mk_zero, HomogeneousLocalization.val_zero]
    exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
      (((RingHom.injective_iff_ker_eq_bot _).mp hinj).le.trans bot_le)
  refine dense_iff_inter_open.mpr fun U hU ⟨x, hx⟩ => ?_
  obtain ⟨⟨⟨e, he0⟩, g, he⟩, y, rfl⟩ := (Proj.affineOpenCover 𝒜).openCover.exists_eq x
  have hg : E g ≠ 0 := by
    intro h0
    have hg0 : g = 0 := hE e g he h0
    have hy : (Proj.awayι 𝒜 g he he0) y ∈ Proj.basicOpen 𝒜 g :=
      (Proj.opensRange_awayι 𝒜 g he he0).le ⟨y, rfl⟩
    have h1 : Proj.basicOpen 𝒜 g = ⊥ := by rw [hg0, Proj.basicOpen_zero]
    exact h1.le hy
  obtain ⟨_, hz, t, rfl⟩ := (hchart g e he hg).inter_open_nonempty _
    (hU.preimage (Proj.awayι 𝒜 g he he0).continuous) ⟨y, hx⟩
  refine ⟨projPoint 𝒜 E hd hd0 hf t, ?_, t, rfl⟩
  have h := projPoint_eq 𝒜 E hd hd0 hf he he0 hg
  have h1 : projPoint 𝒜 E hd hd0 hf t = Proj.awayι 𝒜 g he he0
      (Spec.map (CommRingCat.ofHom (awayEval 𝒜 E g hg)) t) := by
    rw [h, ← Scheme.Hom.comp_apply]
    rfl
  rw [h1]
  exact hz

end HodgeAtoms
