module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.facet_dvd
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.lattice_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.flat_facets

public section

namespace HodgeAtoms

variable {K : Type*} [Field K] {n : ℕ}
  {J1 J2 : Type*} [Fintype J1] [DecidableEq J1] [Fintype J2] [DecidableEq J2]
  {l1 : J1 → (Fin n → ℤ) →+ ℤ} {l2 : J2 → (Fin n → ℤ) →+ ℤ}
  {S1 S2 : AddSubmonoid (Fin n → ℤ)} {sf1 xx1 : J1 → Fin n → ℤ} {sf2 xx2 : J2 → Fin n → ℤ}
  {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
  [IsIntegrallyClosed A]

/-- Two charts: flat monomial maps from two facet monoids to one local
integrally closed domain, whose monomials mutually divide (same boundary),
differ by an additive equivalence of `ℤ ^ n` preserving the monoids and a
monoid homomorphism from `Multiplicative (Fin n → ℤ)` to the units of `A`. -/
theorem exists_addEquiv_and_unitHom_of_two_charts
    [Algebra (AddMonoidAlgebra K S1) A] [Algebra (AddMonoidAlgebra K S2) A]
    [Module.Flat (AddMonoidAlgebra K S1) A] [Module.Flat (AddMonoidAlgebra K S2) A]
    (hS1 : ∀ x, x ∈ S1 ↔ ∀ j, 0 ≤ l1 j x)
    (hsfS1 : ∀ j, sf1 j ∈ S1) (hsf01 : ∀ j, l1 j (sf1 j) = 0)
    (hsfpos1 : ∀ j k, k ≠ j → 0 < l1 k (sf1 j)) (hxx1 : ∀ j, l1 j (xx1 j) = 1)
    (hS2 : ∀ x, x ∈ S2 ↔ ∀ j, 0 ≤ l2 j x)
    (hsfS2 : ∀ j, sf2 j ∈ S2) (hsf02 : ∀ j, l2 j (sf2 j) = 0)
    (hsfpos2 : ∀ j k, k ≠ j → 0 < l2 k (sf2 j)) (hxx2 : ∀ j, l2 j (xx2 j) = 1)
    (h𝔭1 : ∀ j, (facetPrimeIdeal (K := K) (l := l1) (S := S1) (A := A) j).IsPrime)
    (h𝔭2 : ∀ j, (facetPrimeIdeal (K := K) (l := l2) (S := S2) (A := A) j).IsPrime)
    (hdiv21 : ∀ y (hy : y ∈ S2), ∃ t, ∃ ht : t ∈ S1,
      algebraMap (AddMonoidAlgebra K S2) A
          (AddMonoidAlgebra.single ⟨y, hy⟩ (1 : K)) ∣
        algebraMap (AddMonoidAlgebra K S1) A
          (AddMonoidAlgebra.single ⟨t, ht⟩ (1 : K)))
    (hdiv12 : ∀ x (hx : x ∈ S1), ∃ t, ∃ ht : t ∈ S2,
      algebraMap (AddMonoidAlgebra K S1) A
          (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : K)) ∣
        algebraMap (AddMonoidAlgebra K S2) A
          (AddMonoidAlgebra.single ⟨t, ht⟩ (1 : K))) :
    ∃ th : (Fin n → ℤ) ≃+ (Fin n → ℤ), (∀ y, y ∈ S2 ↔ th y ∈ S1) ∧
      ∃ u : Multiplicative (Fin n → ℤ) →* Aˣ,
        ∀ y : S2, ∀ hty : th y.1 ∈ S1,
          algebraMap (AddMonoidAlgebra K S2) A
              (AddMonoidAlgebra.single y (1 : K)) =
            ((u (Multiplicative.ofAdd y.1) : Aˣ) : A) *
              algebraMap (AddMonoidAlgebra K S1) A
                (AddMonoidAlgebra.single ⟨th y.1, hty⟩ (1 : K)) := by
  classical
  let χ1 : S1 → A := fun x =>
    algebraMap (AddMonoidAlgebra K S1) A (AddMonoidAlgebra.single x (1 : K))
  let χ2 : S2 → A := fun x =>
    algebraMap (AddMonoidAlgebra K S2) A (AddMonoidAlgebra.single x (1 : K))
  have hχ1eq : ∀ x : S1, x = 0 → χ1 x = 1 := by
    intro x hx
    subst hx
    show algebraMap (AddMonoidAlgebra K S1) A
      (AddMonoidAlgebra.single (0 : S1) (1 : K)) = 1
    rw [single_zero_one_eq_one, map_one]
  have hχ2eq : ∀ x : S2, x = 0 → χ2 x = 1 := by
    intro x hx
    subst hx
    show algebraMap (AddMonoidAlgebra K S2) A
      (AddMonoidAlgebra.single (0 : S2) (1 : K)) = 1
    rw [single_zero_one_eq_one, map_one]
  have hχ1add : ∀ x y : S1, χ1 (x + y) = χ1 x * χ1 y := by
    intro x y
    show algebraMap (AddMonoidAlgebra K S1) A
        (AddMonoidAlgebra.single (x + y) (1 : K)) =
      algebraMap (AddMonoidAlgebra K S1) A (AddMonoidAlgebra.single x (1 : K)) *
        algebraMap (AddMonoidAlgebra K S1) A (AddMonoidAlgebra.single y (1 : K))
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
  have hχ2add : ∀ x y : S2, χ2 (x + y) = χ2 x * χ2 y := by
    intro x y
    show algebraMap (AddMonoidAlgebra K S2) A
        (AddMonoidAlgebra.single (x + y) (1 : K)) =
      algebraMap (AddMonoidAlgebra K S2) A (AddMonoidAlgebra.single x (1 : K)) *
        algebraMap (AddMonoidAlgebra K S2) A (AddMonoidAlgebra.single y (1 : K))
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
  have hχ1ne : ∀ x : S1, χ1 x ≠ 0 :=
    fun x => algebraMap_single_ne_zero (K := K) (A := A) x
  have hassoc1_of_eq : ∀ {x y : S1} {u : Aˣ}, χ1 x = (u : A) * χ1 y →
      ∀ j, l1 j x.1 = l1 j y.1 := by
    intro x y u hu j
    have hass : Associated (χ1 y) (χ1 x) := ⟨u, by rw [hu]; exact mul_comm _ _⟩
    have h := (associated_algebraMap_single_iff (K := K) (l := l1) (S := S1) (A := A)
      hS1 hsfS1 hsf01 hsfpos1 hxx1 x.2 y.2 h𝔭1).mp hass.symm j
    exact h
  have hassoc2_of_eq : ∀ {x y : S2} {u : Aˣ}, χ2 x = (u : A) * χ2 y →
      ∀ j, l2 j x.1 = l2 j y.1 := by
    intro x y u hu j
    have hass : Associated (χ2 y) (χ2 x) := ⟨u, by rw [hu]; exact mul_comm _ _⟩
    have h := (associated_algebraMap_single_iff (K := K) (l := l2) (S := S2) (A := A)
      hS2 hsfS2 hsf02 hsfpos2 hxx2 x.2 y.2 h𝔭2).mp hass.symm j
    exact h
  have hclass1_of_eq : ∀ {x y : S1}, (∀ j, l1 j x.1 = l1 j y.1) →
      (facetFaceSubgroup l1).mkQ x.1 = (facetFaceSubgroup l1).mkQ y.1 := by
    intro x y h
    apply (Submodule.Quotient.eq _).mpr
    apply mem_facetFaceSubgroup.mpr
    intro j
    rw [map_sub, h j, sub_self]
  have hassoc_transfer1 : ∀ {x : S1} {y : S2} {u : Aˣ}, χ2 y = (u : A) * χ1 x →
      Associated (χ2 y) (χ1 x) := by
    intro x y u hu
    refine ⟨u⁻¹, ?_⟩
    rw [hu, mul_comm ((u : A) * χ1 x) (((u⁻¹ : Aˣ)) : A), ← mul_assoc,
      Units.inv_mul, one_mul]
  have hassoc_transfer2 : ∀ {x : S2} {y : S1} {u : Aˣ}, χ1 y = (u : A) * χ2 x →
      Associated (χ1 y) (χ2 x) := by
    intro x y u hu
    refine ⟨u⁻¹, ?_⟩
    rw [hu, mul_comm ((u : A) * χ2 x) (((u⁻¹ : Aˣ)) : A), ← mul_assoc,
      Units.inv_mul, one_mul]
  have hjob1 : ∀ {t : S1} {f : A}, f ∣ χ1 t → ∃ x : S1, ∃ u : Aˣ, f = (u : A) * χ1 x := by
    intro t f hf
    obtain ⟨x, hx, u, hu⟩ := exists_unit_mul_monomial_of_flat (K := K) (l := l1) (S := S1)
      (sf := sf1) (xx := xx1) (A := A) hS1 hsfS1 hsf01 hsfpos1 hxx1 h𝔭1 t.2 hf
    exact ⟨⟨x, hx⟩, u, hu⟩
  have hjob2 : ∀ {t : S2} {f : A}, f ∣ χ2 t → ∃ x : S2, ∃ u : Aˣ, f = (u : A) * χ2 x := by
    intro t f hf
    obtain ⟨x, hx, u, hu⟩ := exists_unit_mul_monomial_of_flat (K := K) (l := l2) (S := S2)
      (sf := sf2) (xx := xx2) (A := A) hS2 hsfS2 hsf02 hsfpos2 hxx2 h𝔭2 t.2 hf
    exact ⟨⟨x, hx⟩, u, hu⟩
  have hex : ∀ y : S2, ∃ x : S1, ∃ u : Aˣ, χ2 y = (u : A) * χ1 x := by
    intro y
    obtain ⟨t, ht, hdvd⟩ := hdiv21 y.1 y.2
    have hdvd2 : χ2 y ∣ χ1 ⟨t, ht⟩ := hdvd
    obtain ⟨x, u, hu⟩ := hjob1 hdvd2
    exact ⟨x, u, hu⟩
  choose xf uf huf using hex
  obtain ⟨al, halapply⟩ : ∃ al : S2 →+ ((Fin n → ℤ) ⧸ (facetFaceSubgroup l1)),
      ∀ y, al y = (facetFaceSubgroup l1).mkQ (xf y).1 := by
    let al0 : S2 →+ ((Fin n → ℤ) ⧸ (facetFaceSubgroup l1)) :=
      { toFun := fun y => (facetFaceSubgroup l1).mkQ (xf y).1,
        map_zero' := by
          show (facetFaceSubgroup l1).mkQ (xf 0).1 = 0
          have h1 : χ1 (xf 0) = (((uf 0)⁻¹ : Aˣ) : A) * χ1 0 := by
            calc χ1 (xf 0) = (((uf 0)⁻¹ : Aˣ) : A) * (((uf 0 : Aˣ) : A) * χ1 (xf 0)) := by
                  rw [← mul_assoc, Units.inv_mul, one_mul]
              _ = (((uf 0)⁻¹ : Aˣ) : A) * χ2 0 := by rw [huf 0]
              _ = (((uf 0)⁻¹ : Aˣ) : A) * χ1 0 := by
                  rw [hχ2eq 0 rfl, hχ1eq 0 rfl]
          have h2 : ∀ j, l1 j (xf 0).1 = l1 j (0 : S1).1 := hassoc1_of_eq h1
          exact (Submodule.Quotient.eq _).mpr (mem_facetFaceSubgroup.mpr fun j => by
            simp [map_sub, h2 j]),
        map_add' := by
          intro y y'
          show (facetFaceSubgroup l1).mkQ (xf (y + y')).1 =
            (facetFaceSubgroup l1).mkQ (xf y).1 + (facetFaceSubgroup l1).mkQ (xf y').1
          have hχ : χ2 (y + y') = ((uf y * uf y' : Aˣ) : A) * χ1 (xf y + xf y') := by
            rw [hχ2add, huf y, huf y', hχ1add, Units.val_mul]; ring
          have hχ' : χ1 (xf (y + y')) =
              (((uf (y + y'))⁻¹ * (uf y * uf y') : Aˣ) : A) * χ1 (xf y + xf y') := by
            calc χ1 (xf (y + y')) =
                  (((uf (y + y'))⁻¹ : Aˣ) : A) * χ2 (y + y') := by
                  rw [huf (y + y'), ← mul_assoc, Units.inv_mul, one_mul]
              _ = (((uf (y + y'))⁻¹ * (uf y * uf y') : Aˣ) : A) *
                    χ1 (xf y + xf y') := by
                  rw [hχ]; simp only [Units.val_mul]; ring
          have h2 := hassoc1_of_eq hχ'
          have hclass : (facetFaceSubgroup l1).mkQ (xf (y + y')).1 =
              (facetFaceSubgroup l1).mkQ (xf y + xf y').1 :=
            hclass1_of_eq h2
          rw [hclass]
          exact map_add _ _ _ }
    exact ⟨al0, fun y => rfl⟩
  have hal_image1 : ∀ y : S2, ∃ x : S1, al y = (facetFaceSubgroup l1).mkQ x.1 :=
    fun y => ⟨xf y, halapply y⟩
  have hal_image2 : ∀ x : S1, ∃ y : S2, al y = (facetFaceSubgroup l1).mkQ x.1 := by
    intro x
    obtain ⟨t, ht, hdvd⟩ := hdiv12 x.1 x.2
    have hdvd2 : χ1 x ∣ χ2 ⟨t, ht⟩ := hdvd
    obtain ⟨y, u, hu⟩ := hjob2 hdvd2
    refine ⟨y, ?_⟩
    have hχ2y : χ2 y = (((u⁻¹ : Aˣ)) : A) * χ1 x := by
      calc χ2 y = (((u⁻¹ : Aˣ)) : A) * (((u : Aˣ) : A) * χ2 y) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (((u⁻¹ : Aˣ)) : A) * χ1 x := by rw [hu]
    have hχ1xf : χ1 (xf y) = (((uf y)⁻¹ * u⁻¹ : Aˣ) : A) * χ1 x := by
      calc χ1 (xf y) = (((uf y)⁻¹ : Aˣ) : A) * χ2 y := by
            rw [huf y, ← mul_assoc, Units.inv_mul, one_mul]
        _ = (((uf y)⁻¹ * u⁻¹ : Aˣ) : A) * χ1 x := by
            rw [hχ2y, Units.val_mul, mul_assoc]
    have h2 := hassoc1_of_eq hχ1xf
    rw [halapply]
    exact hclass1_of_eq h2
  have hker : ∀ y y' : S2, al y = al y' ↔ ∀ j, l2 j (y.1 - y'.1) = 0 := by
    intro y y'
    constructor
    · intro h
      rw [halapply, halapply] at h
      have hdiff : (xf y).1 - (xf y').1 ∈ facetFaceSubgroup l1 :=
        (Submodule.Quotient.eq _).mp h
      have hl1 : ∀ j, l1 j (xf y).1 = l1 j (xf y').1 := by
        intro j
        have h3 := mem_facetFaceSubgroup.mp hdiff j
        rw [map_sub] at h3
        omega
      have hass1 : Associated (χ1 (xf y)) (χ1 (xf y')) :=
        (associated_algebraMap_single_iff (K := K) (l := l1) (S := S1) (A := A)
          hS1 hsfS1 hsf01 hsfpos1 hxx1 (xf y).2 (xf y').2 h𝔭1).mpr hl1
      have hass2 : Associated (χ2 y) (χ2 y') :=
        ((hassoc_transfer1 (huf y)).trans hass1).trans (hassoc_transfer1 (huf y')).symm
      have hl2 := (associated_algebraMap_single_iff (K := K) (l := l2) (S := S2) (A := A)
        hS2 hsfS2 hsf02 hsfpos2 hxx2 y.2 y'.2 h𝔭2).mp hass2
      intro j
      rw [map_sub, hl2 j, sub_self]
    · intro h
      have hl2 : ∀ j, l2 j y.1 = l2 j y'.1 := by
        intro j
        have h3 := h j
        rw [map_sub] at h3
        omega
      have hass2 : Associated (χ2 y) (χ2 y') :=
        (associated_algebraMap_single_iff (K := K) (l := l2) (S := S2) (A := A)
          hS2 hsfS2 hsf02 hsfpos2 hxx2 y.2 y'.2 h𝔭2).mpr hl2
      have hass1 : Associated (χ1 (xf y)) (χ1 (xf y')) :=
        ((hassoc_transfer1 (huf y)).symm.trans hass2).trans (hassoc_transfer1 (huf y'))
      have hl1 := (associated_algebraMap_single_iff (K := K) (l := l1) (S := S1) (A := A)
        hS1 hsfS1 hsf01 hsfpos1 hxx1 (xf y).2 (xf y').2 h𝔭1).mp hass1
      rw [halapply, halapply]
      exact hclass1_of_eq hl1
  obtain ⟨th, hthiff, hthmk⟩ := exists_addEquiv_lift_al hS1 hsfS1 hsf01 hsfpos1 hxx1
    hS2 hsfS2 hsf02 hsfpos2 hxx2 al ⟨hal_image1, hal_image2⟩ hker
  have hexU : ∀ y : S2, ∃ u : Aˣ, χ2 y = (u : A) *
      χ1 ⟨th y.1, (hthiff y.1).mp y.2⟩ := by
    intro y
    have hclass : (facetFaceSubgroup l1).mkQ (th y.1) =
        (facetFaceSubgroup l1).mkQ (xf y).1 := by
      rw [hthmk y, halapply y]
    have hdiff : th y.1 - (xf y).1 ∈ facetFaceSubgroup l1 :=
      (Submodule.Quotient.eq _).mp hclass
    have hl1 : ∀ j, l1 j (th y.1) = l1 j (xf y).1 := by
      intro j
      have h3 := mem_facetFaceSubgroup.mp hdiff j
      rw [map_sub] at h3
      omega
    have hass : Associated (χ1 ⟨th y.1, (hthiff y.1).mp y.2⟩) (χ1 (xf y)) :=
      (associated_algebraMap_single_iff (K := K) (l := l1) (S := S1) (A := A)
        hS1 hsfS1 hsf01 hsfpos1 hxx1 ((hthiff y.1).mp y.2) (xf y).2 h𝔭1).mpr hl1
    obtain ⟨w, hw⟩ := hass
    refine ⟨uf y * w, ?_⟩
    rw [huf y, ← hw, Units.val_mul]; ring
  choose U hU using hexU
  have hU0 : U 0 = 1 := by
    have hth0 : th (0 : S2).1 = 0 := by
      show th 0 = 0
      exact map_zero th
    have hχth0 : χ1 ⟨th (0 : S2).1, (hthiff (0 : S2).1).mp (0 : S2).2⟩ = 1 :=
      hχ1eq _ (Subtype.ext hth0)
    have h := hU 0
    rw [hχ2eq 0 rfl, hχth0, mul_one] at h
    exact Units.ext h.symm
  obtain ⟨Uhom, hUhom⟩ : ∃ Uhom : Multiplicative S2 →* Aˣ,
      ∀ y : S2, Uhom (Multiplicative.ofAdd y) = U y := by
    let U0 : Multiplicative S2 →* Aˣ :=
      { toFun := fun y => U (Multiplicative.toAdd y),
        map_one' := by
          show U (Multiplicative.toAdd 1) = 1
          have e : Multiplicative.toAdd (1 : Multiplicative S2) = (0 : S2) := rfl
          rw [e]
          exact hU0,
        map_mul' := by
          intro a b
          show U (Multiplicative.toAdd (a * b)) =
            U (Multiplicative.toAdd a) * U (Multiplicative.toAdd b)
          rw [toAdd_mul]
          have hχ : χ2 (Multiplicative.toAdd a + Multiplicative.toAdd b) =
              ((U (Multiplicative.toAdd a) * U (Multiplicative.toAdd b) : Aˣ) : A) *
                χ1 ⟨th (Multiplicative.toAdd a + Multiplicative.toAdd b).1,
                  (hthiff _).mp (Multiplicative.toAdd a + Multiplicative.toAdd b).2⟩ := by
            have e1 : (Multiplicative.toAdd a + Multiplicative.toAdd b : S2).1 =
                (Multiplicative.toAdd a).1 + (Multiplicative.toAdd b).1 := rfl
            have e2 : th (Multiplicative.toAdd a + Multiplicative.toAdd b).1 =
                th (Multiplicative.toAdd a).1 + th (Multiplicative.toAdd b).1 := by
              rw [e1, map_add]
            have hsub : (⟨th (Multiplicative.toAdd a + Multiplicative.toAdd b).1,
                  (hthiff _).mp (Multiplicative.toAdd a + Multiplicative.toAdd b).2⟩ : S1) =
                ⟨th (Multiplicative.toAdd a).1,
                  (hthiff _).mp (Multiplicative.toAdd a).2⟩ +
                ⟨th (Multiplicative.toAdd b).1,
                  (hthiff _).mp (Multiplicative.toAdd b).2⟩ :=
              Subtype.ext e2
            rw [hχ2add, hU, hU, hsub, hχ1add, Units.val_mul]; ring
          have hχ' := hU (Multiplicative.toAdd a + Multiplicative.toAdd b)
          rw [hχ] at hχ'
          have hne : χ1 ⟨th (Multiplicative.toAdd a + Multiplicative.toAdd b).1,
              (hthiff _).mp (Multiplicative.toAdd a + Multiplicative.toAdd b).2⟩ ≠ 0 :=
            hχ1ne _
          have hcoe : ((U (Multiplicative.toAdd a + Multiplicative.toAdd b) : Aˣ) : A) =
              ((U (Multiplicative.toAdd a) * U (Multiplicative.toAdd b) : Aˣ) : A) :=
            mul_right_cancel₀ hne hχ'.symm
          exact Units.ext hcoe }
    exact ⟨U0, fun y => rfl⟩
  have hUadd : ∀ a b : S2, U (a + b) = U a * U b := by
    intro a b
    have h := Uhom.map_mul (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
    have e : Multiplicative.ofAdd a * Multiplicative.ofAdd b =
        Multiplicative.ofAdd (a + b) := rfl
    rw [e, hUhom, hUhom, hUhom] at h
    exact h
  have hgen2 : ∀ x : Fin n → ℤ, ∃ y, y ∈ S2 ∧ x + y ∈ S2 :=
    fun x => exists_mem_add_mem hS2 hsfS2 hsf02 hsfpos2 hxx2 x
  choose gg hggS hggx using hgen2
  let ũfun : (Fin n → ℤ) → Aˣ := fun z =>
    U ⟨z + gg z, hggx z⟩ * (U ⟨gg z, hggS z⟩)⁻¹
  have hũfun : ∀ z, ũfun z = U ⟨z + gg z, hggx z⟩ * (U ⟨gg z, hggS z⟩)⁻¹ :=
    fun z => rfl
  have hUshift : ∀ (z y : Fin n → ℤ) (hy : y ∈ S2) (hzy : z + y ∈ S2),
      U ⟨z + y, hzy⟩ * (U ⟨y, hy⟩)⁻¹ = ũfun z := by
    intro z y hy hzy
    have e1 : U ⟨z + y + gg z, add_mem hzy (hggS z)⟩ =
        U ⟨z + y, hzy⟩ * U ⟨gg z, hggS z⟩ := by
      have hsub : (⟨z + y + gg z, add_mem hzy (hggS z)⟩ : S2) =
          ⟨z + y, hzy⟩ + ⟨gg z, hggS z⟩ := Subtype.ext rfl
      rw [hsub, hUadd]
    have e2 : U ⟨z + y + gg z, add_mem hzy (hggS z)⟩ =
        U ⟨z + gg z, hggx z⟩ * U ⟨y, hy⟩ := by
      have hsub : (⟨z + y + gg z, add_mem hzy (hggS z)⟩ : S2) =
          ⟨z + gg z, hggx z⟩ + ⟨y, hy⟩ :=
        Subtype.ext (by show z + y + gg z = (z + gg z) + y; abel)
      rw [hsub, hUadd]
    have key : U ⟨z + y, hzy⟩ * U ⟨gg z, hggS z⟩ =
        U ⟨z + gg z, hggx z⟩ * U ⟨y, hy⟩ := by rw [← e1, e2]
    show U ⟨z + y, hzy⟩ * (U ⟨y, hy⟩)⁻¹ =
      U ⟨z + gg z, hggx z⟩ * (U ⟨gg z, hggS z⟩)⁻¹
    rw [mul_inv_eq_iff_eq_mul]
    apply mul_right_cancel (b := U ⟨gg z, hggS z⟩)
    rw [key, mul_assoc, mul_comm (U ⟨y, hy⟩) (U ⟨gg z, hggS z⟩), mul_assoc,
      ← mul_assoc ((U ⟨gg z, hggS z⟩)⁻¹) (U ⟨gg z, hggS z⟩) (U ⟨y, hy⟩),
      ← mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨ũ, hũapply⟩ : ∃ u : Multiplicative (Fin n → ℤ) →* Aˣ,
      ∀ z, u (Multiplicative.ofAdd z) = ũfun z := by
    let u0 : Multiplicative (Fin n → ℤ) →* Aˣ :=
      { toFun := fun z => ũfun (Multiplicative.toAdd z),
        map_one' := by
          show ũfun (Multiplicative.toAdd 1) = 1
          have e : Multiplicative.toAdd (1 : Multiplicative (Fin n → ℤ)) = 0 := rfl
          rw [e, hũfun]
          show U ⟨0 + gg 0, hggx 0⟩ * (U ⟨gg 0, hggS 0⟩)⁻¹ = 1
          have hsub : (⟨0 + gg 0, hggx 0⟩ : S2) = ⟨gg 0, hggS 0⟩ :=
            Subtype.ext (zero_add _)
          rw [hsub, mul_inv_cancel],
        map_mul' := by
          intro a b
          show ũfun (Multiplicative.toAdd (a * b)) =
            ũfun (Multiplicative.toAdd a) * ũfun (Multiplicative.toAdd b)
          rw [toAdd_mul]
          have hmem1 : (Multiplicative.toAdd a + Multiplicative.toAdd b) +
              (gg (Multiplicative.toAdd a) + gg (Multiplicative.toAdd b)) ∈ S2 := by
            have he : (Multiplicative.toAdd a + Multiplicative.toAdd b) +
                (gg (Multiplicative.toAdd a) + gg (Multiplicative.toAdd b)) =
                (Multiplicative.toAdd a + gg (Multiplicative.toAdd a)) +
                (Multiplicative.toAdd b + gg (Multiplicative.toAdd b)) := by abel
            rw [he]; exact add_mem (hggx _) (hggx _)
          have hid := hUshift (Multiplicative.toAdd a + Multiplicative.toAdd b)
            (gg (Multiplicative.toAdd a) + gg (Multiplicative.toAdd b))
            (add_mem (hggS _) (hggS _)) hmem1
          have e1 : U ⟨(Multiplicative.toAdd a + Multiplicative.toAdd b) +
                (gg (Multiplicative.toAdd a) + gg (Multiplicative.toAdd b)), hmem1⟩ =
              U ⟨Multiplicative.toAdd a + gg (Multiplicative.toAdd a), hggx _⟩ *
              U ⟨Multiplicative.toAdd b + gg (Multiplicative.toAdd b), hggx _⟩ := by
            have hsub : (⟨(Multiplicative.toAdd a + Multiplicative.toAdd b) +
                  (gg (Multiplicative.toAdd a) + gg (Multiplicative.toAdd b)), hmem1⟩ : S2) =
                ⟨Multiplicative.toAdd a + gg (Multiplicative.toAdd a), hggx _⟩ +
                ⟨Multiplicative.toAdd b + gg (Multiplicative.toAdd b), hggx _⟩ :=
              Subtype.ext (by
                show (Multiplicative.toAdd a + Multiplicative.toAdd b) +
                    (gg (Multiplicative.toAdd a) + gg (Multiplicative.toAdd b)) =
                  (Multiplicative.toAdd a + gg (Multiplicative.toAdd a)) +
                    (Multiplicative.toAdd b + gg (Multiplicative.toAdd b))
                abel)
            rw [hsub, hUadd]
          have e2 : U ⟨gg (Multiplicative.toAdd a) + gg (Multiplicative.toAdd b),
                add_mem (hggS _) (hggS _)⟩ =
              U ⟨gg (Multiplicative.toAdd a), hggS _⟩ *
              U ⟨gg (Multiplicative.toAdd b), hggS _⟩ := by
            have hsub : (⟨gg (Multiplicative.toAdd a) + gg (Multiplicative.toAdd b),
                  add_mem (hggS _) (hggS _)⟩ : S2) =
                ⟨gg (Multiplicative.toAdd a), hggS _⟩ +
                ⟨gg (Multiplicative.toAdd b), hggS _⟩ := Subtype.ext rfl
            rw [hsub, hUadd]
          rw [← hid, e1, e2, hũfun, hũfun, mul_inv_rev]
          ac_rfl }
    exact ⟨u0, fun z => rfl⟩
  refine ⟨th, hthiff, ũ, fun y hty => ?_⟩
  have hsub : (⟨th y.1, hty⟩ : S1) = ⟨th y.1, (hthiff y.1).mp y.2⟩ :=
    Subtype.ext rfl
  rw [hsub]
  have hũy : ũ (Multiplicative.ofAdd y.1) = U y := by
    rw [hũapply]
    have hymem : y.1 + 0 ∈ S2 := by rw [add_zero]; exact y.2
    have hid := hUshift y.1 0 (zero_mem S2) hymem
    rw [← hid]
    have e1 : (⟨y.1 + 0, hymem⟩ : S2) = y := Subtype.ext (add_zero _)
    have e0 : U (⟨0, zero_mem S2⟩ : S2) = 1 := hU0
    rw [e1, e0, inv_one, mul_one]
  rw [hũy]
  exact hU y

end HodgeAtoms
