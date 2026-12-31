module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.coordinate_proportional

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-- An affine point of projective space over `Spec R` that lands entirely in the standard chart
`D₊(X_s)` is given by a unique family of homogeneous coordinates with value `1` at `s`. -/
@[blueprint "projective_chart_normalized_point"]
theorem projective_chart_normalized_point
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type} [Fintype ι] (s : ι)
    (p : Spec (CommRingCat.of A) ⟶ ProjectiveSpace.{u, 0} ι (Spec (CommRingCat.of R)))
    (hp : p ≫ ProjectiveSpace.toBase.{u, 0} ι (Spec (CommRingCat.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hD : (p ≫ pullback.snd (terminal.from (Spec (CommRingCat.of R)))
        (terminal.from (Proj (homogeneousSubmodule ι (ULift.{u} ℤ))))) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule ι (ULift.{u} ℤ)) (X s) = ⊤) :
    ∃ x : ι → A, x s = 1 ∧
      (∃ hx : Ideal.span (Set.range x) = ⊤,
        p = projectiveCoordinatePoint (R := R) x hx) ∧
      ∀ (x' : ι → A) (hx' : Ideal.span (Set.range x') = ⊤),
        x' s = 1 → p = projectiveCoordinatePoint (R := R) x' hx' → x' = x := by
  classical
  let 𝒜 := homogeneousSubmodule ι (ULift.{u} ℤ)
  let p' : Spec (CommRingCat.of A) ⟶ Proj 𝒜 := p ≫ pullback.snd _ _
  have hXs : (X s : MvPolynomial ι (ULift.{u} ℤ)) ∈ 𝒜 1 := isHomogeneous_X _ s
  have hrange : Set.range p'.base ⊆
      Set.range (Proj.awayι 𝒜 (X s) hXs Nat.zero_lt_one).base := by
    rintro _ ⟨q, rfl⟩
    have hmem : p'.base q ∈ Proj.basicOpen 𝒜 (X s) := by
      have hq : q ∈ (p' ⁻¹ᵁ Proj.basicOpen 𝒜 (X s) : Set _) := by
        rw [hD]
        exact Set.mem_univ q
      exact hq
    rwa [← Proj.opensRange_awayι 𝒜 (X s) hXs Nat.zero_lt_one] at hmem
  let l : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (Away 𝒜 (X s))) :=
    IsOpenImmersion.lift (Proj.awayι 𝒜 (X s) hXs Nat.zero_lt_one) p' hrange
  have hl : l ≫ Proj.awayι 𝒜 (X s) hXs Nat.zero_lt_one = p' :=
    IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φ, hφ⟩ := Spec.map_surjective l
  have hXk (k : ι) : (X k : MvPolynomial ι (ULift.{u} ℤ)) ∈ 𝒜 (1 • 1) := by
    simpa [𝒜] using (isHomogeneous_X (ULift.{u} ℤ) k : (X k).IsHomogeneous 1)
  let x : ι → A := fun k =>
    φ.hom (Away.mk 𝒜 hXs 1 (X k) (hXk k))
  have hxs : x s = 1 := by
    have h1 : Away.mk 𝒜 hXs 1 (X s) (hXk s) = 1 := by
      apply HomogeneousLocalization.val_injective
      rw [Away.val_mk, HomogeneousLocalization.val_one]
      simp [pow_one]
    simp [x, h1]
  have hx : Ideal.span (Set.range x) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨s, rfl⟩) (by rw [hxs]; exact isUnit_one)
  have hp_eq : p = projectiveCoordinatePoint (R := R) x hx := by
    apply pullback.hom_ext
    · exact hp.trans (projectiveCoordinatePoint_toBase (R := R) x hx).symm
    · obtain ⟨hfx, hproj⟩ := projectiveCoordinatePoint_snd (R := R) x hx
      refine Eq.trans ?_ hproj.symm
      change p' = _
      have hsnd : p' =
          Spec.map φ ≫ Proj.awayι 𝒜 (X s) hXs Nat.zero_lt_one := by
        rw [hφ, hl]
      rw [hsnd]
      let eB := Scheme.ΓSpecIso (CommRingCat.of A)
      let ev : MvPolynomial ι (ULift.{u} ℤ) →+* A :=
        eval₂Hom ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) x
      let f_x : MvPolynomial ι (ULift.{u} ℤ) →+* Γ(Spec (CommRingCat.of A), ⊤) :=
        eB.inv.hom.comp ev
      have hfx_s : f_x (X s) = 1 := by
        simp [f_x, ev, hxs]
      have hfrom_gen : ∀ (S : Scheme.{u}) (f : MvPolynomial ι (ULift.{u} ℤ) →+* Γ(S, ⊤))
          (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
          (hfs : f (X s) = 1),
          Proj.fromOfGlobalSections 𝒜 f hf =
            S.toSpecΓ ≫
              Spec.map (CommRingCat.ofHom (Away.lift 𝒜 f (by rw [hfs]; exact isUnit_one))) ≫
              Proj.awayι 𝒜 (X s) hXs Nat.zero_lt_one := by
        intro S f hf hfs
        have hUtop : S.basicOpen (f (X s)) = ⊤ := by
          rw [hfs]
          exact Scheme.basicOpen_of_isUnit _ isUnit_one
        have hres_eq :=
          congrArg (· ≫ (Proj.basicOpen 𝒜 (X s)).ι)
            ((Proj.fromOfGlobalSections_resLE 𝒜 f hf Nat.zero_lt_one hXs).trans
              (TauCeti.ProjectiveSpectrum.toBasicOpenOfGlobalSections_eq 𝒜 f Nat.zero_lt_one hXs))
        simp only [Category.assoc, Scheme.Hom.resLE_comp_ι, Proj.basicOpenIsoSpec_inv_ι] at hres_eq
        have hsub : ∀ (U : S.Opens) (hU : U = ⊤)
            (hu : IsUnit ((S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom (f (X s)))),
            U.ι ≫ Proj.fromOfGlobalSections 𝒜 f hf =
              U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Away.lift 𝒜
                ((S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom.comp f) hu)) ≫
                Proj.awayι 𝒜 (X s) hXs Nat.zero_lt_one →
            Proj.fromOfGlobalSections 𝒜 f hf =
              S.toSpecΓ ≫
                Spec.map (CommRingCat.ofHom (Away.lift 𝒜 f (by rw [hfs]; exact isUnit_one))) ≫
                Proj.awayι 𝒜 (X s) hXs Nat.zero_lt_one := by
          intro U hU hu hEq
          subst hU
          have h1 := congrArg ((Scheme.topIso S).inv ≫ ·) hEq
          have hlhs : (Scheme.topIso S).inv ≫ (⊤ : S.Opens).ι ≫
              Proj.fromOfGlobalSections 𝒜 f hf =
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
          have hmap_id : (S.presheaf.map (homOfLE (le_refl (⊤ : S.Opens))).op).hom =
              RingHom.id _ := by
            have : S.presheaf.map (homOfLE (le_refl (⊤ : S.Opens))).op = 𝟙 _ :=
              S.presheaf.map_id _
            exact congrArg CommRingCat.Hom.hom this
          congr 1
          rw [hmap_id, RingHom.id_comp]
        exact hsub (S.basicOpen (f (X s))) hUtop _ hres_eq
      have hfrom_eq : Proj.fromOfGlobalSections 𝒜 f_x hfx =
          Spec.map (CommRingCat.ofHom (Away.lift 𝒜 ev (by simp [ev, hxs]))) ≫
            Proj.awayι 𝒜 (X s) hXs Nat.zero_lt_one := by
        rw [hfrom_gen (Spec (CommRingCat.of A)) f_x hfx hfx_s, ← Category.assoc]
        congr 1
        have htoSpec : (Spec (CommRingCat.of A)).toSpecΓ = Spec.map eB.hom := by
          rw [← Category.comp_id (Spec (CommRingCat.of A)).toSpecΓ,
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
      change φ.hom z = Away.lift 𝒜 ev (by simp [ev, hxs]) z
      obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hXs z
      have ha_sum : a = ∑ d ∈ a.support, C (a.coeff d) * ∏ k ∈ d.support, (X k) ^ d k := by
        conv_lhs => rw [a.as_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MvPolynomial.monomial_eq]
        rfl
      have hz_eq : Away.mk 𝒜 hXs n a ha =
          ∑ d ∈ a.support, ((a.coeff d).down : Away 𝒜 (X s)) *
            ∏ k ∈ d.support, (Away.mk 𝒜 hXs 1 (X k) (hXk k)) ^ d k := by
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
            ∏ k ∈ d.support, ((Away.mk 𝒜 hXs 1 (X k) (hXk k)) ^ d k).val =
            Localization.mk (∏ k ∈ d.support, (X k : MvPolynomial ι (ULift.{u} ℤ)) ^ d k)
              (⟨(X s) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (X s : MvPolynomial ι (ULift.{u} ℤ))) := by
          have hterm (k : ι) :
              ((Away.mk 𝒜 hXs 1 (X k) (hXk k)) ^ d k).val =
              Localization.mk ((X k : MvPolynomial ι (ULift.{u} ℤ)) ^ d k)
                (⟨(X s) ^ d k, ⟨d k, rfl⟩⟩ :
                  Submonoid.powers (X s : MvPolynomial ι (ULift.{u} ℤ))) := by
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
        have hint : ((a.coeff d).down : Localization
            (Submonoid.powers (X s : MvPolynomial ι (ULift.{u} ℤ)))) =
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
      have hcast_φ : φ.hom ((a.coeff d).down : Away 𝒜 (X s)) = ((a.coeff d).down : A) :=
        map_intCast φ.hom _
      have hcast_lift : Away.lift 𝒜 ev (by simp [ev, hxs]) ((a.coeff d).down : Away 𝒜 (X s)) =
          ((a.coeff d).down : A) :=
        map_intCast (Away.lift 𝒜 ev (by simp [ev, hxs])) _
      rw [hcast_φ, hcast_lift]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      have hpow_eq (u : Away 𝒜 (X s)) (m : ℕ) :
          φ.hom (u ^ m) = (φ.hom u) ^ m ∧
          Away.lift 𝒜 ev (by simp [ev, hxs]) (u ^ m) =
            (Away.lift 𝒜 ev (by simp [ev, hxs]) u) ^ m := by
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
      simp [x, ev]
  refine ⟨x, hxs, ⟨hx, hp_eq⟩, ?_⟩
  intro x' hx' hxs' hp'
  obtain ⟨u, hu⟩ :=
    projective_coordinate_proportional (R := R) x x' hx hx' (hp_eq.symm.trans hp')
  have hu1 : (u : A) = 1 := by
    have h := hu s
    rw [hxs', hxs, mul_one] at h
    exact h.symm
  ext k
  rw [hu k, hu1, one_mul]

end HodgeAtoms
