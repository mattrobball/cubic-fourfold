module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.weight_support
public import Mathlib.AlgebraicGeometry.FunctionField
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.maximal_points
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Translates of a function along the boundary of a torus

Let a torus with coordinate ring `ℂ[G]` be an open subscheme of an integral noetherian scheme `X` to
which its translations extend. At a point `x` outside the torus whose local ring is a discrete
valuation ring, the quotient of a translate of a nonzero element of `ℂ[G]` by this element lies in
the local ring.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

/-- An automorphism of a discrete valuation ring multiplies nonzero elements by units. -/
private theorem exists_unit_mul_of_ringEquiv {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (e : O ≃+* O) {a : O} (ha : a ≠ 0) : ∃ u : Oˣ, e a = u * a := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  obtain ⟨v, hv⟩ := IsDiscreteValuationRing.associated_of_irreducible O hϖ
    ((MulEquiv.irreducible_iff e).2 hϖ)
  refine ⟨Units.map (e : O →* O) u * v ^ n * u⁻¹, ?_⟩
  rw [map_mul, map_pow, ← hv]
  have h1 : (u : O) * ((u⁻¹ : Oˣ) : O) = 1 := u.mul_inv
  rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]
  show _ = e (u : O) * (v : O) ^ n * ((u⁻¹ : Oˣ) : O) * ((u : O) * ϖ ^ n)
  calc e (u : O) * (ϖ * (v : O)) ^ n = e (u : O) * (v : O) ^ n * ϖ ^ n * 1 := by ring
    _ = e (u : O) * (v : O) ^ n * ((u⁻¹ : Oˣ) : O) * ((u : O) * ϖ ^ n) := by rw [← h1]; ring

/-- If an endomorphism of the fraction field of a discrete valuation ring restricts to an
automorphism of this ring, then it multiplies nonzero elements by units of the ring. -/
private theorem map_mul_inv_mem_range {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] (e : O ≃+* O)
    (θ : K →+* K) (hθ : ∀ a, θ (algebraMap O K a) = algebraMap O K (e a)) {z : K} (hz : z ≠ 0) :
    θ z * z⁻¹ ∈ (algebraMap O K).range := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) z
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hz
  obtain ⟨u, hu⟩ := exists_unit_mul_of_ringEquiv e ha0
  obtain ⟨v, hv⟩ := exists_unit_mul_of_ringEquiv e hb0
  have hinj := IsFractionRing.injective O K
  have ha1 : algebraMap O K a ≠ 0 := (map_ne_zero_iff _ hinj).2 ha0
  have hb1 : algebraMap O K b ≠ 0 := (map_ne_zero_iff _ hinj).2 hb0
  have hv1 : algebraMap O K v ≠ 0 := (map_ne_zero_iff _ hinj).2 v.ne_zero
  have hv2 : algebraMap O K v * algebraMap O K (v⁻¹ : Oˣ) = 1 := by
    rw [← map_mul, v.mul_inv, map_one]
  refine ⟨u * (v⁻¹ : Oˣ), ?_⟩
  rw [map_div₀, hθ, hθ, hu, hv, map_mul, map_mul, map_mul, eq_inv_of_mul_eq_one_right hv2]
  field_simp

/-- A morphism fixing a point induces an endomorphism of the local ring at this point. -/
theorem exists_stalk_hom {X : Scheme} (f : X ⟶ X) {x : X} (hx : f x = x) :
    ∃ θ : X.presheaf.stalk x ⟶ X.presheaf.stalk x,
      Spec.map θ ≫ X.fromSpecStalk x = X.fromSpecStalk x ≫ f := by
  refine ⟨X.presheaf.stalkSpecializes (specializes_of_eq hx) ≫ f.stalkMap x, ?_⟩
  rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- An automorphism fixing a point induces an automorphism of the local ring at this point. -/
private theorem exists_stalk_iso {X : Scheme} (f : X ≅ X) {x : X} (hx : f.hom x = x) :
    ∃ θ : X.presheaf.stalk x ≅ X.presheaf.stalk x,
      Spec.map θ.hom ≫ X.fromSpecStalk x = X.fromSpecStalk x ≫ f.hom := by
  have hx' : f.inv x = x := by
    conv_lhs => rw [← hx]
    exact congrArg (fun k : X ⟶ X => k x) f.hom_inv_id
  obtain ⟨θ, hθ⟩ := exists_stalk_hom f.hom hx
  obtain ⟨θ', hθ'⟩ := exists_stalk_hom f.inv hx'
  refine ⟨⟨θ, θ', ?_, ?_⟩, hθ⟩
  · apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk x), Spec.map_comp, Category.assoc, hθ, reassoc_of% hθ',
      f.inv_hom_id, Category.comp_id, Spec.map_id, Category.id_comp]
  · apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk x), Spec.map_comp, Category.assoc, hθ', reassoc_of% hθ,
      f.hom_inv_id, Category.comp_id, Spec.map_id, Category.id_comp]

/-- A point whose local ring is a discrete valuation ring has only two generizations. -/
theorem eq_or_eq_genericPoint_of_specializes {X : Scheme} [IsIntegral X] {x z : X}
    [IsDiscreteValuationRing (X.presheaf.stalk x)] (h : z ⤳ x) :
    z = x ∨ z = genericPoint X := by
  have h1 : z ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact h
  obtain ⟨p, rfl⟩ := h1
  have h2 : (genericPoint X) ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact (genericPoint_spec X).specializes trivial
  by_cases hp : p.asIdeal = ⊥
  · right
    obtain ⟨p', hp'⟩ := h2
    rw [← hp']
    have h3 : p ⤳ p' := by
      refine (PrimeSpectrum.le_iff_specializes _ _).1 ?_
      show p.asIdeal ≤ p'.asIdeal
      rw [hp]
      exact bot_le
    have h4 : (X.fromSpecStalk x) p ⤳ (X.fromSpecStalk x) p' :=
      h3.map (X.fromSpecStalk x).continuous
    refine (h4.antisymm ?_).eq
    rw [hp']
    exact (genericPoint_spec X).specializes trivial
  · left
    have h3 : p.asIdeal = IsLocalRing.maximalIdeal _ :=
      IsLocalRing.eq_maximalIdeal (p.isPrime.isMaximal hp)
    have h4 : p = IsLocalRing.closedPoint (X.presheaf.stalk x) := PrimeSpectrum.ext h3
    rw [h4]
    exact Scheme.fromSpecStalk_closedPoint

/-- Let a torus with coordinate ring `ℂ[G]` be an open subscheme of an integral noetherian scheme
`X` to which its translations extend, and let `x` be a point outside the torus whose local ring is a
discrete valuation ring. Then the quotient of a translate of a nonzero element of `ℂ[G]` by this
element lies in the local ring at `x`. -/
theorem torusTwist_mul_inv_mem_range_stalk {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
    {G : Type} [CommGroup G] [IsDomain (MonoidAlgebra ℂ G)]
    (hdiv : ∀ (t : G →* ℂˣ) (k : ℕ), 0 < k → ∃ s : G →* ℂˣ, s ^ k = t)
    (j : Spec (CommRingCat.of (MonoidAlgebra ℂ G)) ⟶ X) [IsOpenImmersion j]
    (τ : (G →* ℂˣ) →* Aut X)
    (hτ : ∀ t, Spec.map (CommRingCat.ofHom (torusTwist t).toRingHom) ≫ j = j ≫ (τ t).asIso.hom)
    (ι : MonoidAlgebra ℂ G →+* X.functionField) (hι0 : Function.Injective ι)
    (hι : Spec.map (CommRingCat.ofHom ι) ≫ j = X.fromSpecStalk (genericPoint X))
    (x : X) (hx : x ∉ Set.range j)
    [IsDiscreteValuationRing (X.presheaf.stalk x)]
    {b : MonoidAlgebra ℂ G} (hb : b ≠ 0) (t : G →* ℂˣ) :
    ι (torusTwist t b) * (ι b)⁻¹ ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  have hη : genericPoint X ∈ Set.range j :=
    ((genericPoint_spec X).mem_open_set_iff j.isOpenEmbedding.isOpen_range).2
      ⟨j (Classical.arbitrary _), trivial, Set.mem_range_self _⟩
  -- the permutation of the points given by a translation
  let P : Aut X →* Equiv.Perm X :=
    { toFun := fun f => ⟨f.asIso.hom, f.asIso.inv,
        fun y => congrArg (fun k : X ⟶ X => k y) f.asIso.hom_inv_id,
        fun y => congrArg (fun k : X ⟶ X => k y) f.asIso.inv_hom_id⟩
      map_one' := by ext y; rfl
      map_mul' := fun f g => by ext y; rfl }
  have hP : ∀ (f : Aut X) (y : X), P f y = f.asIso.hom y := fun _ _ => rfl
  have hstab : ∀ (s : G →* ℂˣ) (y : X), y ∈ Set.range j → P (τ s) y ∈ Set.range j := by
    rintro s _ ⟨w, rfl⟩
    exact ⟨_, congrArg (fun k : Spec (CommRingCat.of (MonoidAlgebra ℂ G)) ⟶ X => k w) (hτ s)⟩
  have hinv : ∀ (s : G →* ℂˣ) (y : X), P (τ s⁻¹) (P (τ s) y) = y := by
    intro s y
    have h1 : τ s⁻¹ * τ s = 1 := by
      rw [← map_mul]
      exact (congrArg τ (inv_mul_cancel s)).trans (map_one τ)
    rw [← Equiv.Perm.mul_apply, ← map_mul, h1, map_one]
    rfl
  have hstab' : ∀ (s : G →* ℂˣ) (y : X), P (τ s) y ∈ (Set.range j)ᶜ ↔ y ∈ (Set.range j)ᶜ := by
    intro s y
    refine not_congr ⟨fun h => ?_, hstab s y⟩
    have h1 := hstab s⁻¹ _ h
    rwa [hinv] at h1
  have hspec : ∀ (s : G →* ℂˣ) (y z : X), P (τ s) y ⤳ P (τ s) z ↔ y ⤳ z := by
    have h1 : ∀ (s : G →* ℂˣ) (y z : X), y ⤳ z → P (τ s) y ⤳ P (τ s) z :=
      fun s y z h => h.map (τ s).asIso.hom.continuous
    intro s y z
    refine ⟨fun h => ?_, h1 s y z⟩
    have h2 := h1 s⁻¹ _ _ h
    rwa [hinv, hinv] at h2
  -- translations fix `x`
  have hfix : (τ t).asIso.hom x = x := by
    obtain ⟨k, hk, h1⟩ := exists_pow_apply_eq (Z := (Set.range j)ᶜ)
      j.isOpenEmbedding.isOpen_range.isClosed_compl hx (fun z hz hzx =>
        (eq_or_eq_genericPoint_of_specializes hzx).resolve_right (fun h => hz (h ▸ hη)))
    obtain ⟨s, rfl⟩ := hdiv t k hk
    have h2 := h1 (P (τ s)) (hstab' s) (hspec s)
    rwa [← map_pow, ← map_pow] at h2
  have hfixη : (τ t).asIso.hom (genericPoint X) = genericPoint X :=
    genericPoint_eq_of_isOpenImmersion (τ t).asIso.hom
  obtain ⟨θx, hθx⟩ := exists_stalk_iso (τ t).asIso hfix
  obtain ⟨θ, hθ⟩ := exists_stalk_hom (τ t).asIso.hom hfixη
  have hsp : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  -- compatibility with the local ring at `x`
  have hcomp : θx.hom ≫ X.presheaf.stalkSpecializes hsp =
      X.presheaf.stalkSpecializes hsp ≫ θ := by
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk x), Spec.map_comp, Spec.map_comp, Category.assoc,
      Category.assoc, hθx, Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, hθ]
  -- compatibility with the coordinate ring of the torus
  have hcompι : CommRingCat.ofHom (torusTwist t).toRingHom ≫ CommRingCat.ofHom ι =
      CommRingCat.ofHom ι ≫ θ := by
    apply Spec.map_injective
    rw [← cancel_mono j, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hτ,
      reassoc_of% hι, hι, hθ]
  have h1 : ι (torusTwist t b) = θ.hom (ι b) :=
    congrArg (fun k : CommRingCat.of (MonoidAlgebra ℂ G) ⟶ X.functionField => k.hom b) hcompι
  rw [h1]
  refine map_mul_inv_mem_range (O := X.presheaf.stalk x) (K := X.functionField)
    θx.commRingCatIsoToRingEquiv θ.hom (fun a => ?_) ((map_ne_zero_iff ι hι0).2 hb)
  exact (congrArg (fun k : X.presheaf.stalk x ⟶ X.functionField => k.hom a) hcomp).symm

end HodgeAtoms
