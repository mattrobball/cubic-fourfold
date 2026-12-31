module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.OpenImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-- Every affine point of projective space over `Spec R` is given locally on a standard Zariski
cover of `Spec A` by homogeneous coordinates generating the unit ideal. -/
@[blueprint "projective_local_coordinates"]
theorem projective_local_coordinates
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type} [Fintype ι]
    (p : Spec (CommRingCat.of A) ⟶ ProjectiveSpace.{u, 0} ι (Spec (CommRingCat.of R)))
    (hp : p ≫ ProjectiveSpace.toBase.{u, 0} ι (Spec (CommRingCat.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    ∃ s : Set A, Ideal.span s = ⊤ ∧
      ∀ r : s, ∃ (x : ι → Localization.Away r.val) (hx : Ideal.span (Set.range x) = ⊤),
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r.val))) ≫ p =
          projectiveCoordinatePoint (R := R) x hx := by
  classical
  let 𝒜 := homogeneousSubmodule ι (ULift.{u} ℤ)
  let p' : Spec (CommRingCat.of A) ⟶ Proj 𝒜 := p ≫ pullback.snd _ _
  have hiSup : ⨆ i : ι, Proj.basicOpen 𝒜 (X i) = ⊤ := by
    refine Proj.iSup_basicOpen_eq_top' 𝒜 (X : ι → MvPolynomial ι (ULift.{u} ℤ))
      (fun i => ⟨1, isHomogeneous_X _ i⟩) ?_
    rw [eq_top_iff]
    intro q _
    clear ‹q ∈ ⊤›
    induction q using MvPolynomial.induction_on with
    | C r =>
      have hmem : C r ∈ 𝒜 0 := isHomogeneous_C ι r
      exact Subalgebra.algebraMap_mem _ (⟨C r, hmem⟩ : 𝒜 0)
    | add p₁ p₂ hp₁ hp₂ => exact Subalgebra.add_mem _ hp₁ hp₂
    | mul_X p₁ i hp₁ => exact Subalgebra.mul_mem _ hp₁ (Algebra.subset_adjoin ⟨i, rfl⟩)
  let s : Set A :=
    {r : A | ∃ i : ι, PrimeSpectrum.basicOpen r ≤ p' ⁻¹ᵁ Proj.basicOpen 𝒜 (X i)}
  have hs : Ideal.span s = ⊤ := by
    by_contra hne
    obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal _ hne
    let q : PrimeSpectrum A := ⟨m, hm_max.isPrime⟩
    have hq_mem : p'.base q ∈ ⨆ i : ι, Proj.basicOpen 𝒜 (X i) := by
      rw [hiSup]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hq_mem
    have hopen : IsOpen ((p' ⁻¹ᵁ Proj.basicOpen 𝒜 (X i)).carrier : Set (PrimeSpectrum A)) :=
      (p' ⁻¹ᵁ Proj.basicOpen 𝒜 (X i)).isOpen
    obtain ⟨_, ⟨r, rfl⟩, hqr, hsub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hi hopen
    have hrs : r ∈ s := ⟨i, hsub⟩
    have hrm : r ∈ m := hle (Ideal.subset_span hrs)
    exact hqr hrm
  refine ⟨s, hs, fun r => ?_⟩
  obtain ⟨i, hi⟩ := r.property
  have hXi : (X i : MvPolynomial ι (ULift.{u} ℤ)) ∈ 𝒜 1 := isHomogeneous_X _ i
  let B := Localization.Away r.val
  let loc : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A B))
  have hrange : Set.range (loc ≫ p').base ⊆
      Set.range (Proj.awayι 𝒜 (X i) hXi Nat.zero_lt_one).base := by
    rintro _ ⟨q, rfl⟩
    have hq_range : loc.base q ∈ Set.range loc.base := ⟨q, rfl⟩
    have hloc_range : Set.range loc.base = (PrimeSpectrum.basicOpen r.val : Set (PrimeSpectrum A)) :=
      PrimeSpectrum.localization_away_comap_range B r.val
    rw [hloc_range] at hq_range
    have hmem : p'.base (loc.base q) ∈ Proj.basicOpen 𝒜 (X i) := hi hq_range
    rwa [← Proj.opensRange_awayι 𝒜 (X i) hXi Nat.zero_lt_one] at hmem
  let l : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of (Away 𝒜 (X i))) :=
    IsOpenImmersion.lift (Proj.awayι 𝒜 (X i) hXi Nat.zero_lt_one)
      (loc ≫ p') hrange
  have hl : l ≫ Proj.awayι 𝒜 (X i) hXi Nat.zero_lt_one = loc ≫ p' :=
    IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φ, hφ⟩ := Spec.map_surjective l
  have hXk (k : ι) : (X k : MvPolynomial ι (ULift.{u} ℤ)) ∈ 𝒜 (1 • 1) := by
    simpa [𝒜] using (isHomogeneous_X (ULift.{u} ℤ) k : (X k).IsHomogeneous 1)
  let x : ι → B := fun k =>
    φ.hom (Away.mk 𝒜 hXi 1 (X k) (hXk k))
  have hxi : x i = 1 := by
    have h1 : Away.mk 𝒜 hXi 1 (X i) (hXk i) = 1 := by
      apply HomogeneousLocalization.val_injective
      rw [Away.val_mk, HomogeneousLocalization.val_one]
      simp [pow_one]
    simp [x, h1]
  have hx : Ideal.span (Set.range x) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) (by rw [hxi]; exact isUnit_one)
  refine ⟨x, hx, ?_⟩
  apply pullback.hom_ext
  · dsimp only [projectiveCoordinatePoint, ProjectiveSpace]
    rw [pullback.lift_fst]
    refine (Category.assoc loc p (pullback.fst (terminal.from (Spec (CommRingCat.of R)))
      (terminal.from (Proj 𝒜)))).trans ?_
    have hfst : p ≫ pullback.fst (terminal.from (Spec (CommRingCat.of R)))
        (terminal.from (Proj 𝒜)) = Spec.map (CommRingCat.ofHom (algebraMap R A)) := hp
    rw [hfst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  · dsimp only [projectiveCoordinatePoint, ProjectiveSpace]
    rw [pullback.lift_snd]
    refine (Category.assoc loc p (pullback.snd (terminal.from (Spec (CommRingCat.of R)))
      (terminal.from (Proj 𝒜)))).trans ?_
    have hsnd : loc ≫ p ≫ pullback.snd (terminal.from (Spec (CommRingCat.of R)))
        (terminal.from (Proj 𝒜)) =
        Spec.map φ ≫ Proj.awayι 𝒜 (X i) hXi Nat.zero_lt_one := by
      rw [hφ, hl]
    rw [hsnd]
    let eB := Scheme.ΓSpecIso (CommRingCat.of B)
    let ev : MvPolynomial ι (ULift.{u} ℤ) →+* B :=
      eval₂Hom ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom) x
    let f_x : MvPolynomial ι (ULift.{u} ℤ) →+* Γ(Spec (CommRingCat.of B), ⊤) :=
      eB.inv.hom.comp ev
    have hfx : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f_x = ⊤ := by
      rw [eq_top_iff, ← Ideal.map_top eB.inv.hom, ← hx, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      have hX := Ideal.mem_map_of_mem f_x
        (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 Nat.zero_lt_one
          (isHomogeneous_X (ULift.{u} ℤ) k))
      simpa [f_x, ev] using hX
    have hfx_i : f_x (X i) = 1 := by
      simp [f_x, ev, hxi]
    have hfrom_gen : ∀ (S : Scheme.{u}) (f : MvPolynomial ι (ULift.{u} ℤ) →+* Γ(S, ⊤))
        (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
        (hfi : f (X i) = 1),
        Proj.fromOfGlobalSections 𝒜 f hf =
          S.toSpecΓ ≫
            Spec.map (CommRingCat.ofHom (Away.lift 𝒜 f (by rw [hfi]; exact isUnit_one))) ≫
            Proj.awayι 𝒜 (X i) hXi Nat.zero_lt_one := by
      intro S f hf hfi
      have hUtop : S.basicOpen (f (X i)) = ⊤ := by
        rw [hfi]
        exact Scheme.basicOpen_of_isUnit _ isUnit_one
      have hres_eq :=
        congrArg (· ≫ (Proj.basicOpen 𝒜 (X i)).ι)
          ((Proj.fromOfGlobalSections_resLE 𝒜 f hf Nat.zero_lt_one hXi).trans
            (TauCeti.ProjectiveSpectrum.toBasicOpenOfGlobalSections_eq 𝒜 f Nat.zero_lt_one hXi))
      simp only [Category.assoc, Scheme.Hom.resLE_comp_ι, Proj.basicOpenIsoSpec_inv_ι] at hres_eq
      have hsub : ∀ (U : S.Opens) (hU : U = ⊤) (hu : IsUnit ((S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom (f (X i)))),
          U.ι ≫ Proj.fromOfGlobalSections 𝒜 f hf =
            U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Away.lift 𝒜
              ((S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom.comp f) hu)) ≫
              Proj.awayι 𝒜 (X i) hXi Nat.zero_lt_one →
          Proj.fromOfGlobalSections 𝒜 f hf =
            S.toSpecΓ ≫
              Spec.map (CommRingCat.ofHom (Away.lift 𝒜 f (by rw [hfi]; exact isUnit_one))) ≫
              Proj.awayι 𝒜 (X i) hXi Nat.zero_lt_one := by
        intro U hU hu hEq
        subst hU
        have h1 := congrArg ((Scheme.topIso S).inv ≫ ·) hEq
        have hlhs : (Scheme.topIso S).inv ≫ (⊤ : S.Opens).ι ≫ Proj.fromOfGlobalSections 𝒜 f hf =
            Proj.fromOfGlobalSections 𝒜 f hf := by
          simp
        rw [hlhs] at h1
        rw [h1]
        have htop_toSpec : (Scheme.topIso S).inv ≫ (⊤ : S.Opens).toSpecΓ = S.toSpecΓ := by
          simp
        rw [← Category.assoc, htop_toSpec]
        congr 2
        congr 1
        apply CommRingCat.hom_ext
        simp only [CommRingCat.hom_ofHom]
        have hmap_id : (S.presheaf.map (homOfLE (le_refl (⊤ : S.Opens))).op).hom = RingHom.id _ := by
          have : S.presheaf.map (homOfLE (le_refl (⊤ : S.Opens))).op = 𝟙 _ :=
            S.presheaf.map_id _
          exact congrArg CommRingCat.Hom.hom this
        congr 1
        rw [hmap_id, RingHom.id_comp]
      exact hsub (S.basicOpen (f (X i))) hUtop _ hres_eq
    have hfrom_eq : Proj.fromOfGlobalSections 𝒜 f_x hfx =
        Spec.map (CommRingCat.ofHom (Away.lift 𝒜 ev (by simp [ev, hxi]))) ≫
          Proj.awayι 𝒜 (X i) hXi Nat.zero_lt_one := by
      rw [hfrom_gen (Spec (CommRingCat.of B)) f_x hfx hfx_i, ← Category.assoc]
      congr 1
      have htoSpec : (Spec (CommRingCat.of B)).toSpecΓ = Spec.map eB.hom := by
        rw [← Category.comp_id (Spec (CommRingCat.of B)).toSpecΓ,
          ← Spec.map_id, ← eB.hom_inv_id, Spec.map_comp,
          ← Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.id_comp]
      rw [htoSpec, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
      rw [RingHom.comp_homogeneousLocalizationAwayLift]
      congr 1
      apply RingHom.ext
      intro p_elem
      simp only [RingHom.comp_apply, f_x]
      exact ConcreteCategory.congr_hom eB.inv_hom_id (ev p_elem)
    rw [hfrom_eq]
    congr 2
    apply CommRingCat.hom_ext
    ext z
    change φ.hom z = Away.lift 𝒜 ev (by simp [ev, hxi]) z
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hXi z
    have ha_sum : a = ∑ d ∈ a.support, C (a.coeff d) * ∏ k ∈ d.support, (X k) ^ d k := by
      conv_lhs => rw [a.as_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.monomial_eq]
      rfl
    have hz_eq : Away.mk 𝒜 hXi n a ha =
        ∑ d ∈ a.support, ((a.coeff d).down : Away 𝒜 (X i)) *
          ∏ k ∈ d.support, (Away.mk 𝒜 hXi 1 (X k) (hXk k)) ^ d k := by
      apply HomogeneousLocalization.val_injective
      rw [← HomogeneousLocalization.algebraMap_apply,
        ← HomogeneousLocalization.algebraMap_apply]
      rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk, map_sum]
      conv_lhs => rw [ha_sum]
      rw [Localization.mk_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdeg : ∑ k ∈ d.support, d k = n := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using ha (MvPolynomial.mem_support_iff.mp hd)
      rw [map_mul, map_prod]
      simp_rw [HomogeneousLocalization.algebraMap_apply]
      rw [HomogeneousLocalization.val_intCast]
      have hprod_val :
          ∏ k ∈ d.support, ((Away.mk 𝒜 hXi 1 (X k) (hXk k)) ^ d k).val =
          Localization.mk (∏ k ∈ d.support, (X k : MvPolynomial ι (ULift.{u} ℤ)) ^ d k)
            (⟨(X i) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (X i : MvPolynomial ι (ULift.{u} ℤ))) := by
        have hterm (k : ι) :
            ((Away.mk 𝒜 hXi 1 (X k) (hXk k)) ^ d k).val =
            Localization.mk ((X k : MvPolynomial ι (ULift.{u} ℤ)) ^ d k)
              (⟨(X i) ^ d k, ⟨d k, rfl⟩⟩ : Submonoid.powers (X i : MvPolynomial ι (ULift.{u} ℤ))) := by
          rw [HomogeneousLocalization.val_pow, Away.val_mk, Localization.mk_pow]
          congr 1
          apply Subtype.ext
          simp
        simp_rw [hterm]
        rw [Localization.mk_prod]
        congr 1
        apply Subtype.ext
        simp [Finset.prod_pow_eq_pow_sum, hdeg]
      rw [hprod_val]
      have hint : ((a.coeff d).down : Localization (Submonoid.powers (X i : MvPolynomial ι (ULift.{u} ℤ)))) =
          Localization.mk (C (a.coeff d)) 1 := by
        have hC : C (a.coeff d) = ((a.coeff d).down : MvPolynomial ι (ULift.{u} ℤ)) := by
          rw [← map_intCast (C : ULift.{u} ℤ →+* MvPolynomial ι (ULift.{u} ℤ))]
          exact congrArg C
            (show a.coeff d = ((a.coeff d).down : ULift.{u} ℤ) from
              ULift.ext (by simp))
        rw [Localization.mk_one_eq_algebraMap, hC, map_intCast]
      rw [hint, Localization.mk_mul, one_mul]
    rw [hz_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_mul, map_prod, map_prod]
    have hcast_φ : φ.hom ((a.coeff d).down : Away 𝒜 (X i)) = ((a.coeff d).down : B) :=
      map_intCast φ.hom _
    have hcast_lift : Away.lift 𝒜 ev (by simp [ev, hxi]) ((a.coeff d).down : Away 𝒜 (X i)) =
        ((a.coeff d).down : B) :=
      map_intCast (Away.lift 𝒜 ev (by simp [ev, hxi])) _
    rw [hcast_φ, hcast_lift]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    have hpow_eq (u : Away 𝒜 (X i)) (m : ℕ) :
        φ.hom (u ^ m) = (φ.hom u) ^ m ∧
        Away.lift 𝒜 ev (by simp [ev, hxi]) (u ^ m) =
          (Away.lift 𝒜 ev (by simp [ev, hxi]) u) ^ m := by
      induction m with
      | zero =>
        have h0 : u ^ 0 = 1 := HomogeneousLocalization.val_injective _
          (by rw [HomogeneousLocalization.val_pow, pow_zero, HomogeneousLocalization.val_one])
        simp [h0]
      | succ m ih =>
        have hs : u ^ (m + 1) = u ^ m * u := HomogeneousLocalization.val_injective _
          (by rw [HomogeneousLocalization.val_pow, HomogeneousLocalization.val_mul,
            HomogeneousLocalization.val_pow, pow_succ])
        rw [hs, map_mul, map_mul, ih.1, ih.2, pow_succ, pow_succ]
        exact ⟨rfl, rfl⟩
    rw [(hpow_eq _ _).1, (hpow_eq _ _).2]
    refine congrArg (· ^ d k) ?_
    rw [Away.lift_mk]
    simp [x, ev, hxi]

end HodgeAtoms
