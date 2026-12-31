module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import Mathlib.RingTheory.Etale.Field
import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

universe u

noncomputable section

private lemma isOpenImmersion_spec_map_of_isLocalizationAway
    {A B : Type u} [CommRing A] [CommRing B] (α : A →+* B) (e : A)
    (hu : IsUnit (α e)) (hsurj : Function.Surjective α)
    (hker : ∀ x : A, α x = 0 → e * x = 0) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom α)) := by
  let : Algebra A B := α.toAlgebra
  have : IsLocalization.Away e B := by
    refine IsLocalization.Away.mk e hu ?_ ?_
    · intro z
      obtain ⟨x, rfl⟩ := hsurj z
      exact ⟨0, x, by rw [pow_zero, mul_one]; rfl⟩
    · intro x y hxy
      have hsub : α (x - y) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr hxy
      refine ⟨1, ?_⟩
      rw [pow_one]
      have := hker (x - y) hsub
      rw [mul_sub, sub_eq_zero] at this
      exact this
  exact AlgebraicGeometry.IsOpenImmersion.of_isLocalization e

private lemma exists_splitting_idempotent
    (K : Type u) [Field K] [IsAlgClosed K]
    (R' : Type u) [CommRing R'] [Algebra K R'] [Algebra.Etale K R']
    (p₀ : PrimeSpectrum R') :
    ∃ (e₀ : R') (π₀ : R' →ₐ[K] K),
      e₀ ∉ p₀.asIdeal ∧
      π₀ e₀ = 1 ∧
      (∀ r : R', r * e₀ = algebraMap K R' (π₀ r) * e₀) ∧
      (∀ r ∈ p₀.asIdeal, π₀ r = 0) := by
  classical
  have : Module.Finite K R' := Algebra.FormallyUnramified.finite_of_free K R'
  have : IsArtinianRing R' := isArtinian_of_tower K inferInstance
  have : Finite (PrimeSpectrum R') := inferInstance
  let : Fintype (PrimeSpectrum R') := Fintype.ofFinite (PrimeSpectrum R')
  let e : R' ≃ₐ[K] (PrimeSpectrum R' → K) := Algebra.FormallyEtale.equivPiOfIsSepClosed K R'
  have h1_sum : ∑ i : PrimeSpectrum R', e.symm (Pi.single i (1 : K)) = 1 := by
    apply e.injective
    rw [map_sum, map_one]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : PrimeSpectrum R',
      e.symm (Pi.single i₀ (1 : K)) ∉ p₀.asIdeal := by
    by_contra hall
    push Not at hall
    have h1_mem : (1 : R') ∈ p₀.asIdeal := by
      rw [← h1_sum]
      exact Ideal.sum_mem _ fun i _ => hall i
    exact p₀.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
  let e₀ : R' := e.symm (Pi.single i₀ (1 : K))
  let π₀ : R' →ₐ[K] K := (Pi.evalAlgHom K (fun _ : PrimeSpectrum R' => K) i₀).comp e.toAlgHom
  have hmul_e₀ : ∀ r : R', r * e₀ = algebraMap K R' (π₀ r) * e₀ := by
    intro r
    apply e.injective
    ext j
    simp only [map_mul, AlgEquiv.commutes, Pi.mul_apply, e₀, AlgEquiv.apply_symm_apply,
      Pi.single_apply, π₀, AlgHom.comp_apply, Pi.evalAlgHom_apply, AlgEquiv.coe_toAlgHom]
    by_cases hj : j = i₀
    · subst hj
      simp
    · simp [hj]
  have hπ₀_e₀ : π₀ e₀ = 1 := by
    simp [π₀, e₀]
  have hπ₀_zero_of_mem : ∀ r ∈ p₀.asIdeal, π₀ r = 0 := by
    intro r hr
    by_contra hne
    have hinv : algebraMap K R' (π₀ r)⁻¹ * (r * e₀) = e₀ := by
      rw [hmul_e₀ r, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
    have he₀_mem : e₀ ∈ p₀.asIdeal := by
      rw [← hinv]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hr)
    exact hi₀ he₀_mem
  exact ⟨e₀, π₀, hi₀, hπ₀_e₀, hmul_e₀, hπ₀_zero_of_mem⟩

private lemma exists_node_projection
    (K : Type u) [Field K] (R' : Type u) [CommRing R'] [Algebra K R']
    (h e₀ : R') (π₀ : R' →ₐ[K] K)
    (hπ₀_e₀ : π₀ e₀ = 1) (hmul_e₀ : ∀ r : R', r * e₀ = algebraMap K R' (π₀ r) * e₀)
    (hπ₀_h : π₀ h = 0) :
    ∃ α : TauCeti.NodeAlgebra R' h →+* TauCeti.NodeAlgebra K 0,
      IsOpenImmersion (Spec.map (CommRingCat.ofHom α)) ∧
      (∀ r : R', α (algebraMap R' (TauCeti.NodeAlgebra R' h) r) =
        algebraMap K (TauCeti.NodeAlgebra K 0) (π₀ r)) ∧
      (∀ i : Fin 2, α (TauCeti.NodeAlgebra.coord h i) = TauCeti.NodeAlgebra.coord (0 : K) i) := by
  let : Algebra R' (TauCeti.NodeAlgebra K 0) :=
    ((algebraMap K (TauCeti.NodeAlgebra K 0)).comp π₀.toRingHom).toAlgebra
  have : IsScalarTower K R' (TauCeti.NodeAlgebra K 0) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap K (TauCeti.NodeAlgebra K 0) c =
        algebraMap K (TauCeti.NodeAlgebra K 0) (π₀ (algebraMap K R' c))
      rw [π₀.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  let α_alg : TauCeti.NodeAlgebra R' h →ₐ[R'] TauCeti.NodeAlgebra K 0 :=
    TauCeti.NodeAlgebra.lift h
      (TauCeti.NodeAlgebra.coord (0 : K) 0)
      (TauCeti.NodeAlgebra.coord (0 : K) 1)
      (by
        rw [TauCeti.NodeAlgebra.coord_zero_mul_coord_one]
        change algebraMap K (TauCeti.NodeAlgebra K 0) 0 =
          algebraMap K (TauCeti.NodeAlgebra K 0) (π₀ h)
        rw [hπ₀_h])
  let α : TauCeti.NodeAlgebra R' h →+* TauCeti.NodeAlgebra K 0 := α_alg.toRingHom
  let e₀_node : TauCeti.NodeAlgebra R' h := algebraMap R' (TauCeti.NodeAlgebra R' h) e₀
  have hα_e₀ : α e₀_node = 1 := by
    change α_alg (algebraMap R' (TauCeti.NodeAlgebra R' h) e₀) = 1
    rw [α_alg.commutes]
    change algebraMap K (TauCeti.NodeAlgebra K 0) (π₀ e₀) = 1
    rw [hπ₀_e₀, map_one]
  have hα_mk : ∀ p : MvPolynomial (Fin 2) R',
      α (TauCeti.NodeAlgebra.mk h p) =
        TauCeti.NodeAlgebra.mk (0 : K) (MvPolynomial.map π₀.toRingHom p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.map_C]
      change α_alg (TauCeti.NodeAlgebra.mk h (MvPolynomial.C r)) =
        TauCeti.NodeAlgebra.mk (0 : K) (MvPolynomial.C (π₀ r))
      rw [TauCeti.NodeAlgebra.lift_mk, MvPolynomial.aeval_C]
      change algebraMap K (TauCeti.NodeAlgebra K 0) (π₀ r) =
        TauCeti.NodeAlgebra.mk (0 : K) (algebraMap K (MvPolynomial (Fin 2) K) (π₀ r))
      rw [AlgHom.commutes]
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, hp₁, hp₂]
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.map_X, hp]
      congr 1
      rw [TauCeti.NodeAlgebra.mk_X, TauCeti.NodeAlgebra.mk_X]
      change α_alg (TauCeti.NodeAlgebra.coord h i) = TauCeti.NodeAlgebra.coord (0 : K) i
      fin_cases i <;> simp [α_alg]
  have hα_surj : Function.Surjective α := by
    intro z
    obtain ⟨q, rfl⟩ := TauCeti.NodeAlgebra.mk_surjective (0 : K) z
    refine ⟨TauCeti.NodeAlgebra.mk h (MvPolynomial.map (algebraMap K R') q), ?_⟩
    rw [hα_mk, MvPolynomial.map_map]
    have hcomp : π₀.toRingHom.comp (algebraMap K R') = RingHom.id K := by
      ext c
      exact π₀.commutes c
    rw [hcomp, MvPolynomial.map_id]
  have hα_ker : ∀ x : TauCeti.NodeAlgebra R' h, α x = 0 → e₀_node * x = 0 := by
    intro x hx
    obtain ⟨p, rfl⟩ := TauCeti.NodeAlgebra.mk_surjective h x
    rw [hα_mk] at hx
    have hmem : MvPolynomial.map π₀.toRingHom p ∈
        Ideal.span {MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C (0 : K)} := by
      rw [← TauCeti.NodeAlgebra.ker_mk (0 : K), RingHom.mem_ker]
      exact hx
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    let q' : MvPolynomial (Fin 2) R' := MvPolynomial.map (algebraMap K R') q
    let g : MvPolynomial (Fin 2) R' :=
      p - (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C h) * q'
    have hg_map : MvPolynomial.map π₀.toRingHom g = 0 := by
      simp only [g, map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.map_C, q',
        MvPolynomial.map_map]
      have hcomp : π₀.toRingHom.comp (algebraMap K R') = RingHom.id K := by
        ext c
        exact π₀.commutes c
      rw [hcomp, MvPolynomial.map_id, hq]
      change (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C 0) * q -
        (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (π₀ h)) * q = 0
      rw [hπ₀_h, sub_self]
    have hg_ann : MvPolynomial.C e₀ * g = 0 := by
      ext d
      rw [MvPolynomial.coeff_C_mul]
      have hcoeff : π₀ (g.coeff d) = 0 := by
        have := congrArg (fun u : MvPolynomial (Fin 2) K => u.coeff d) hg_map
        simpa [MvPolynomial.coeff_map] using this
      rw [mul_comm, hmul_e₀ (g.coeff d), hcoeff, map_zero, zero_mul]
      simp
    have hrel_zero : TauCeti.NodeAlgebra.mk h
        (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C h) = 0 := by
      rw [map_sub, map_mul, TauCeti.NodeAlgebra.mk_X, TauCeti.NodeAlgebra.mk_X,
        TauCeti.NodeAlgebra.coord_zero_mul_coord_one]
      simp [sub_self]
    have hmk_g : TauCeti.NodeAlgebra.mk h g = TauCeti.NodeAlgebra.mk h p := by
      simp [g, map_sub, map_mul, hrel_zero]
    have he₀_mk : e₀_node = TauCeti.NodeAlgebra.mk h (MvPolynomial.C e₀) := by
      change algebraMap R' (TauCeti.NodeAlgebra R' h) e₀ =
        TauCeti.NodeAlgebra.mk h (algebraMap R' (MvPolynomial (Fin 2) R') e₀)
      exact ((TauCeti.NodeAlgebra.mk h).commutes e₀).symm
    calc
      e₀_node * TauCeti.NodeAlgebra.mk h p
          = TauCeti.NodeAlgebra.mk h (MvPolynomial.C e₀) * TauCeti.NodeAlgebra.mk h g := by
            rw [hmk_g, he₀_mk]
      _ = TauCeti.NodeAlgebra.mk h (MvPolynomial.C e₀ * g) := (map_mul _ _ _).symm
      _ = 0 := by rw [hg_ann, map_zero]
  have hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom α)) :=
    isOpenImmersion_spec_map_of_isLocalizationAway α e₀_node
      (by rw [hα_e₀]; exact isUnit_one) hα_surj hα_ker
  refine ⟨α, hopen, ?_, ?_⟩
  · intro r
    exact α_alg.commutes r
  · intro i
    fin_cases i <;> simp [α, α_alg]

private lemma exists_node_lift
    (K : Type u) [Field K] (R' : Type u) [CommRing R'] [Algebra K R']
    (T₀ : Type u) [CommRing T₀] (h e₀ : R') (π₀ : R' →ₐ[K] K)
    (hmul_e₀ : ∀ r : R', r * e₀ = algebraMap K R' (π₀ r) * e₀)
    (hπ₀_h : π₀ h = 0)
    (α : TauCeti.NodeAlgebra R' h →+* TauCeti.NodeAlgebra K 0)
    (hα_alg : ∀ r : R', α (algebraMap R' (TauCeti.NodeAlgebra R' h) r) =
      algebraMap K (TauCeti.NodeAlgebra K 0) (π₀ r))
    (hα_coord : ∀ i : Fin 2, α (TauCeti.NodeAlgebra.coord h i) = TauCeti.NodeAlgebra.coord (0 : K) i)
    (φ_T₀ : TauCeti.NodeAlgebra R' h →+* T₀)
    (hu : IsUnit (φ_T₀ (algebraMap R' (TauCeti.NodeAlgebra R' h) e₀))) :
    ∃ f₀ : TauCeti.NodeAlgebra K 0 →+* T₀, f₀.comp α = φ_T₀ := by
  let : Algebra K T₀ := (φ_T₀.comp (algebraMap K (TauCeti.NodeAlgebra R' h))).toAlgebra
  have hprod_zero : φ_T₀ (TauCeti.NodeAlgebra.coord h 0) *
      φ_T₀ (TauCeti.NodeAlgebra.coord h 1) = algebraMap K T₀ 0 := by
    rw [map_zero, ← map_mul, TauCeti.NodeAlgebra.coord_zero_mul_coord_one]
    apply hu.mul_right_cancel
    rw [zero_mul, ← map_mul, ← map_mul, hmul_e₀ h, hπ₀_h, map_zero, zero_mul, map_zero, map_zero]
  let f₀_alg : TauCeti.NodeAlgebra K 0 →ₐ[K] T₀ :=
    TauCeti.NodeAlgebra.lift (0 : K)
      (φ_T₀ (TauCeti.NodeAlgebra.coord h 0))
      (φ_T₀ (TauCeti.NodeAlgebra.coord h 1))
      hprod_zero
  refine ⟨f₀_alg.toRingHom, ?_⟩
  ext x
  obtain ⟨p, rfl⟩ := TauCeti.NodeAlgebra.mk_surjective h x
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hC : TauCeti.NodeAlgebra.mk h (MvPolynomial.C r) =
        algebraMap R' (TauCeti.NodeAlgebra R' h) r :=
      (TauCeti.NodeAlgebra.mk h).commutes r
    rw [RingHom.comp_apply, hC, hα_alg r]
    change f₀_alg (algebraMap K (TauCeti.NodeAlgebra K 0) (π₀ r)) =
      φ_T₀ (algebraMap R' (TauCeti.NodeAlgebra R' h) r)
    rw [f₀_alg.commutes]
    change φ_T₀ (algebraMap K (TauCeti.NodeAlgebra R' h) (π₀ r)) =
      φ_T₀ (algebraMap R' (TauCeti.NodeAlgebra R' h) r)
    apply hu.mul_right_cancel
    rw [← map_mul, ← map_mul,
      IsScalarTower.algebraMap_apply K R' (TauCeti.NodeAlgebra R' h),
      ← map_mul, ← map_mul, hmul_e₀ r]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [RingHom.comp_apply, map_add] at hp₁ hp₂ ⊢
    rw [hp₁, hp₂]
  | mul_X p i hp =>
    simp only [RingHom.comp_apply, map_mul] at hp ⊢
    rw [hp, TauCeti.NodeAlgebra.mk_X]
    congr 1
    change f₀_alg (α (TauCeti.NodeAlgebra.coord h i)) =
      φ_T₀ (TauCeti.NodeAlgebra.coord h i)
    rw [hα_coord i]
    fin_cases i <;> simp [f₀_alg]

/-- From a chart over an étale base extension of an algebraically closed field, extract the
component through the point to get a chart over the field itself. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child4.local_chart.etale_node_chart_base_change"]
theorem etale_node_chart_base_change {X : Scheme.{u}} (K : Type u) [Field K]
    [IsAlgClosed K] (ρ : X ⟶ Spec (CommRingCat.of K)) {q : X}
    (R' : Type u) [CommRing R'] [Algebra K R'] [Algebra.Etale K R']
    (T : Type u) [CommRing T] (h : R')
    (g : Spec (CommRingCat.of T) ⟶ X)
    (ψ : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (TauCeti.NodeAlgebra R' h)))
    (y : Spec (CommRingCat.of T))
    (hg : Etale g) (hψ : Etale ψ) (hgy : g y = q)
    (hbase : g ≫ ρ =
      ψ ≫ Spec.algebraMap R' (TauCeti.NodeAlgebra R' h) ≫ Spec.algebraMap K R')
    (hcoord0 : TauCeti.NodeAlgebra.coord h 0 ∈ (ψ y).asIdeal)
    (hcoord1 : TauCeti.NodeAlgebra.coord h 1 ∈ (ψ y).asIdeal) :
    ∃ (T₀ : Type u) (_ : CommRing T₀) (g₀ : Spec (CommRingCat.of T₀) ⟶ X)
      (ψ₀ : Spec (CommRingCat.of T₀) ⟶ Spec (CommRingCat.of (TauCeti.NodeAlgebra K 0)))
      (y₀ : Spec (CommRingCat.of T₀))
      (e : Spec (CommRingCat.of T₀) ⟶ Spec (CommRingCat.of T)),
      Etale e ∧ e y₀ = y ∧ Etale g₀ ∧ Etale ψ₀ ∧ g₀ y₀ = q ∧
        g₀ ≫ ρ = ψ₀ ≫ Spec.algebraMap K (TauCeti.NodeAlgebra K 0) ∧
        TauCeti.NodeAlgebra.coord (0 : K) 0 ∈ (ψ₀ y₀).asIdeal ∧
        TauCeti.NodeAlgebra.coord (0 : K) 1 ∈ (ψ₀ y₀).asIdeal := by
  -- Step 1: Decompose the étale `K`-algebra `R'` at the image prime `p₀`.
  let p₀ : PrimeSpectrum R' :=
    (Spec.algebraMap R' (TauCeti.NodeAlgebra R' h)) (ψ y)
  obtain ⟨e₀, π₀, hi₀, hπ₀_e₀, hmul_e₀, hπ₀_zero_of_mem⟩ :=
    exists_splitting_idempotent K R' p₀
  have hh_mem : h ∈ p₀.asIdeal := by
    change algebraMap R' (TauCeti.NodeAlgebra R' h) h ∈ (ψ y).asIdeal
    rw [← TauCeti.NodeAlgebra.coord_zero_mul_coord_one h]
    exact Ideal.mul_mem_right _ _ hcoord0
  have hπ₀_h : π₀ h = 0 := hπ₀_zero_of_mem h hh_mem
  -- Step 2: Recover the ring hom `f : NodeAlgebra R' h →+* T` inducing `ψ`, and localize `T`
  -- at `t₀ = f (algebraMap R' _ e₀)`.
  obtain ⟨f_hom, hf_hom⟩ := Scheme.Spec.map_surjective ψ
  let f : TauCeti.NodeAlgebra R' h →+* T := f_hom.unop.hom
  have hψ_eq : ψ = Spec.map (CommRingCat.ofHom f) := hf_hom.symm
  let t₀ : T := f (algebraMap R' (TauCeti.NodeAlgebra R' h) e₀)
  have ht₀_not_mem : t₀ ∉ y.asIdeal := by
    intro ht
    apply hi₀
    have hmem_ψy : algebraMap R' (TauCeti.NodeAlgebra R' h) e₀ ∈ (ψ y).asIdeal := by
      rw [hψ_eq]
      exact ht
    exact hmem_ψy
  let T₀ : Type u := Localization.Away t₀
  let j : Spec (CommRingCat.of T₀) ⟶ Spec (CommRingCat.of T) :=
    Spec.map (CommRingCat.ofHom (algebraMap T T₀))
  have : IsOpenImmersion j :=
    AlgebraicGeometry.IsOpenImmersion.of_isLocalization t₀
  have hEtale_j : Etale j := inferInstance
  -- Lift `y` across the open immersion `j`.
  have hy_mem_range : y ∈ Set.range j := by
    change y ∈ Set.range (PrimeSpectrum.comap (algebraMap T T₀))
    rw [PrimeSpectrum.localization_away_comap_range T₀ t₀]
    exact ht₀_not_mem
  obtain ⟨y₀, hy₀⟩ := hy_mem_range
  -- Step 3: Build `α : NodeAlgebra R' h →+* NodeAlgebra K 0` as the localization away from `e₀`.
  obtain ⟨α, hα_open, hα_alg, hα_coord⟩ :=
    exists_node_projection K R' h e₀ π₀ hπ₀_e₀ hmul_e₀ hπ₀_h
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom α)) := hα_open
  have : Etale (Spec.map (CommRingCat.ofHom α)) := inferInstance
  -- Step 4: Construct `f₀ : NodeAlgebra K 0 →+* T₀` and `ψ₀ = Spec.map f₀`.
  let φ_T₀ : TauCeti.NodeAlgebra R' h →+* T₀ := (algebraMap T T₀).comp f
  have ht₀_unit : IsUnit (φ_T₀ (algebraMap R' (TauCeti.NodeAlgebra R' h) e₀)) :=
    IsLocalization.Away.algebraMap_isUnit t₀
  obtain ⟨f₀, hf₀_comp_α⟩ :=
    exists_node_lift K R' T₀ h e₀ π₀ hmul_e₀ hπ₀_h α hα_alg hα_coord φ_T₀ ht₀_unit
  let g₀ : Spec (CommRingCat.of T₀) ⟶ X := j ≫ g
  let ψ₀ : Spec (CommRingCat.of T₀) ⟶ Spec (CommRingCat.of (TauCeti.NodeAlgebra K 0)) :=
    Spec.map (CommRingCat.ofHom f₀)
  have hsq : ψ₀ ≫ Spec.map (CommRingCat.ofHom α) = j ≫ ψ := by
    change Spec.map (CommRingCat.ofHom f₀) ≫ Spec.map (CommRingCat.ofHom α) =
      Spec.map (CommRingCat.ofHom (algebraMap T T₀)) ≫ ψ
    rw [hψ_eq, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hf₀_comp_α]
  have : Etale g := hg
  have : Etale ψ := hψ
  have hEtale_g₀ : Etale g₀ := inferInstance
  have hEtale_ψ₀ : Etale ψ₀ := by
    have : Etale (ψ₀ ≫ Spec.map (CommRingCat.ofHom α)) := by
      rw [hsq]
      infer_instance
    exact Etale.of_comp ψ₀ (Spec.map (CommRingCat.ofHom α))
  have hg₀y₀ : g₀ y₀ = q := by
    change g (j y₀) = q
    rw [hy₀, hgy]
  have hbase₀ : g₀ ≫ ρ = ψ₀ ≫ Spec.algebraMap K (TauCeti.NodeAlgebra K 0) := by
    have hα_K_ring : α.comp ((algebraMap R' (TauCeti.NodeAlgebra R' h)).comp (algebraMap K R')) =
        algebraMap K (TauCeti.NodeAlgebra K 0) := by
      ext c
      change α (algebraMap R' (TauCeti.NodeAlgebra R' h) (algebraMap K R' c)) =
        algebraMap K (TauCeti.NodeAlgebra K 0) c
      rw [hα_alg (algebraMap K R' c), π₀.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    have hα_K : Spec.map (CommRingCat.ofHom α) ≫
        Spec.algebraMap R' (TauCeti.NodeAlgebra R' h) ≫ Spec.algebraMap K R' =
        Spec.algebraMap K (TauCeti.NodeAlgebra K 0) := by
      simp only [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hα_K_ring]
    calc
      g₀ ≫ ρ = j ≫ (g ≫ ρ) := Category.assoc _ _ _
      _ = j ≫ (ψ ≫ Spec.algebraMap R' (TauCeti.NodeAlgebra R' h) ≫ Spec.algebraMap K R') := by
        rw [hbase]
      _ = (j ≫ ψ) ≫ Spec.algebraMap R' (TauCeti.NodeAlgebra R' h) ≫ Spec.algebraMap K R' := by
        simp only [Category.assoc]
      _ = (ψ₀ ≫ Spec.map (CommRingCat.ofHom α)) ≫
            Spec.algebraMap R' (TauCeti.NodeAlgebra R' h) ≫ Spec.algebraMap K R' := by
        rw [hsq]
      _ = ψ₀ ≫ Spec.map (CommRingCat.ofHom α) ≫
            Spec.algebraMap R' (TauCeti.NodeAlgebra R' h) ≫ Spec.algebraMap K R' := by
        simp only [Category.assoc]
      _ = ψ₀ ≫ Spec.algebraMap K (TauCeti.NodeAlgebra K 0) := by rw [hα_K]
  have hψy_eq : (Spec.map (CommRingCat.ofHom α)) (ψ₀ y₀) = ψ y := by
    have h1 := congrArg (fun m => m y₀) hsq
    change (Spec.map (CommRingCat.ofHom α)) (ψ₀ y₀) = ψ (j y₀) at h1
    rw [hy₀] at h1
    exact h1
  have hcoord0' : TauCeti.NodeAlgebra.coord (0 : K) 0 ∈ (ψ₀ y₀).asIdeal := by
    rw [← hψy_eq] at hcoord0
    have hmem : α (TauCeti.NodeAlgebra.coord h 0) ∈ (ψ₀ y₀).asIdeal := hcoord0
    rw [hα_coord 0] at hmem
    exact hmem
  have hcoord1' : TauCeti.NodeAlgebra.coord (0 : K) 1 ∈ (ψ₀ y₀).asIdeal := by
    rw [← hψy_eq] at hcoord1
    have hmem : α (TauCeti.NodeAlgebra.coord h 1) ∈ (ψ₀ y₀).asIdeal := hcoord1
    rw [hα_coord 1] at hmem
    exact hmem
  exact ⟨T₀, inferInstance, g₀, ψ₀, y₀, j, hEtale_j, hy₀, hEtale_g₀, hEtale_ψ₀, hg₀y₀, hbase₀,
    hcoord0', hcoord1'⟩

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
