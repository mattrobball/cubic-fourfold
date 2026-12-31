module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.bihomogeneous_caps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_divisor_public.inc_locallyOfFiniteType_aux
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_divisor_public.isOpenImmersion_away_chartInc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_inc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.cut2_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.generic_point
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.KrullDimension.PID
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.Topology.Sheaves.Presheaf


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

attribute [local instance] MvPolynomial.gradedAlgebra

lemma localization_quotient_equiv {S T : Type} [CommRing S] [CommRing T]
    (π : S →+* T) (hSurj : Function.Surjective π)
    (q : Ideal S) [q.IsPrime] (qT : Ideal T) [qT.IsPrime]
    (hComap : qT.comap π = q) (a₁ a₀ : S) (hKer : RingHom.ker π = Ideal.span ({a₁, a₀} : Set S)) :
    Nonempty ((Localization.AtPrime q ⧸
        Ideal.span ({Localization.mk a₁ (1 : q.primeCompl), Localization.mk a₀ (1 : q.primeCompl)} :
          Set (Localization.AtPrime q))) ≃+*
      Localization.AtPrime qT) := by
  let J : Ideal S := Ideal.span ({a₁, a₀} : Set S)
  let toLoc : Localization.AtPrime q →+* Localization.AtPrime qT :=
    IsLocalization.lift (M := q.primeCompl)
      (g := (algebraMap T (Localization.AtPrime qT)).comp π)
      (fun ⟨a, ha⟩ => by
        have hnot : π a ∈ qT.primeCompl := fun h => ha (hComap ▸ h)
        exact IsLocalization.map_units (Localization.AtPrime qT) ⟨π a, hnot⟩)
  have hToLoc_surj : Function.Surjective toLoc := by
    intro z
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hz⟩ := IsLocalization.surj qT.primeCompl z
    obtain ⟨a', rfl⟩ := hSurj a
    obtain ⟨b', rfl⟩ := hSurj b
    have hb' : b' ∈ q.primeCompl := fun h => hb (by rw [← hComap] at h; exact h)
    refine ⟨IsLocalization.mk' (Localization.AtPrime q) a' ⟨b', hb'⟩, ?_⟩
    have hu : IsUnit (algebraMap T (Localization.AtPrime qT) (π b')) :=
      IsLocalization.map_units _ ⟨π b', hb⟩
    apply hu.mul_right_cancel
    have hspec : toLoc (IsLocalization.mk' (Localization.AtPrime q) a' ⟨b', hb'⟩) *
        algebraMap T (Localization.AtPrime qT) (π b') =
        algebraMap T (Localization.AtPrime qT) (π a') := by
      have hb_eq : toLoc (algebraMap S (Localization.AtPrime q) b') =
          algebraMap T (Localization.AtPrime qT) (π b') :=
        IsLocalization.lift_eq (M := q.primeCompl) _ b'
      have ha_eq : toLoc (algebraMap S (Localization.AtPrime q) a') =
          algebraMap T (Localization.AtPrime qT) (π a') :=
        IsLocalization.lift_eq (M := q.primeCompl) _ a'
      rw [← hb_eq, ← map_mul, mul_comm,
        IsLocalization.mk'_spec' (Localization.AtPrime q) a' ⟨b', hb'⟩, ha_eq]
    exact hspec.trans hz.symm
  have hToLoc_ker : RingHom.ker toLoc =
      Ideal.span ({Localization.mk a₁ (1 : q.primeCompl), Localization.mk a₀ (1 : q.primeCompl)} :
        Set (Localization.AtPrime q)) := by
    have hMapJ : J.map (algebraMap S (Localization.AtPrime q)) =
        Ideal.span ({Localization.mk a₁ (1 : q.primeCompl), Localization.mk a₀ (1 : q.primeCompl)} :
          Set (Localization.AtPrime q)) := by
      dsimp only [J]; rw [Ideal.map_span]; simp [Set.image_pair]; rfl
    rw [← hMapJ]
    apply le_antisymm
    · intro z hz
      obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj q.primeCompl z
      have h0 : algebraMap T (Localization.AtPrime qT) (π a) = 0 := by
        have := congrArg toLoc hab
        rw [map_mul, hz, zero_mul, IsLocalization.lift_eq] at this
        exact this.symm
      obtain ⟨⟨c, hc⟩, hca⟩ := (IsLocalization.map_eq_zero_iff qT.primeCompl _ _).mp h0
      obtain ⟨c', rfl⟩ := hSurj c
      have hc' : c' ∈ q.primeCompl := fun h => hc (by rw [← hComap] at h; exact h)
      have hmemJ : c' * a ∈ J := by
        dsimp only [J]; rw [← hKer]; change π (c' * a) = 0; rw [map_mul]; exact hca
      have hInMap : algebraMap S (Localization.AtPrime q) (c' * a) ∈
          J.map (algebraMap S (Localization.AtPrime q)) := Ideal.mem_map_of_mem _ hmemJ
      rw [map_mul, ← hab, ← mul_assoc, mul_comm (algebraMap S _ c') z, mul_assoc] at hInMap
      have hU : IsUnit (algebraMap S (Localization.AtPrime q) (c' * b)) :=
        IsLocalization.map_units (Localization.AtPrime q)
          (⟨c' * b, (inferInstance : q.IsPrime).mul_notMem hc' hb⟩ : q.primeCompl)
      rw [map_mul] at hU
      obtain ⟨u, hu⟩ := hU
      have hzEq : z = z * (algebraMap S _ c' * algebraMap S _ b) *
          ((u⁻¹ : (Localization.AtPrime q)ˣ) : Localization.AtPrime q) := by
        rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [hzEq]; exact Ideal.mul_mem_right _ _ hInMap
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change toLoc (algebraMap S (Localization.AtPrime q) a) = 0
      rw [IsLocalization.lift_eq, RingHom.comp_apply]
      have : π a = 0 := by dsimp only [J] at ha; rw [← hKer] at ha; exact ha
      rw [this, map_zero]
  exact ⟨(Ideal.quotEquivOfEq hToLoc_ker.symm).trans
    (RingHom.quotientKerEquivOfSurjective hToLoc_surj)⟩

lemma chartW2_build
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
    let diagP5 : P5 ⟶ Prod := pullback.diagonal toBaseP5
    let UopenP5 : Prod.Opens := ⟨(Set.range diagP5)ᶜ,
      isOpen_compl_iff.mpr diagP5.isClosedEmbedding.isClosed_range⟩
    let Inc : Scheme.{0} := UopenP5.toScheme
    let openImmP5 : Inc ⟶ Prod := UopenP5.ι
    letI : Inc.Over (Spec (CommRingCat.of ℂ)) :=
      ⟨openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5⟩
    haveI : LocallyOfFiniteType (Inc ↘ Spec (CommRingCat.of ℂ)) := inc_locallyOfFiniteType_aux
    haveI : IsLocallyNoetherian Inc :=
      LocallyOfFiniteType.isLocallyNoetherian (Inc ↘ Spec (CommRingCat.of ℂ))
    let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := fun k =>
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
          Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X)
        F).coeff k
    ∀ (I : Inc.IdealSheafData)
      (_hI : ∀ (r s a b : Fin 6) (hAff : IsAffineOpen (chartInc r s a b).opensRange),
        let R := Localization.Away (chartMinor r s a b)
        let eΓ : Γ(Inc, (chartInc r s a b).opensRange) →+* R :=
          ((chartInc r s a b).appLE (chartInc r s a b).opensRange ⊤ (fun q _ => ⟨q, rfl⟩) ≫
            (Scheme.ΓSpecIso (.of R)).hom).hom
        (I.ideal ⟨(chartInc r s a b).opensRange, hAff⟩).map eΓ =
          Ideal.span (Set.range (fun k : Fin 4 =>
            algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff k)))))
      (x₂ : Inc)
      (_hW2Charts : ∀ (r s a b : Fin 6) (hab : a ≠ b),
        let R := Localization.Away (chartMinor r s a b)
        let f₃ : R := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff 3))
        let f₂ : R := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff 2))
        let g : Fin 5 → R := fun i =>
          algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
            (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove i) F)))
        (∀ (q : Spec (CommRingCat.of R)),
          chartInc r s a b q ∈ closure ({x₂} : Set Inc) ↔ f₃ ∈ q.asIdeal ∧ f₂ ∈ q.asIdeal) ∧
        (∀ (i : Fin 5),
          let Ri := Localization.Away (g i)
          let φi : Spec (CommRingCat.of Ri) ⟶ Inc :=
            Spec.map (CommRingCat.ofHom (algebraMap R Ri)) ≫ chartInc r s a b
          letI : IsOpenImmersion φi := isOpenImmersion_away_chartInc (g i)
          ∀ (hAff : IsAffineOpen φi.opensRange),
            let eΓ : Γ(Inc, φi.opensRange) →+* Ri :=
              (φi.appLE φi.opensRange ⊤ (fun q _ => ⟨q, rfl⟩) ≫ (Scheme.ΓSpecIso (.of Ri)).hom).hom
            ((Scheme.IdealSheafData.vanishingIdeal ⟨closure {x₂}, isClosed_closure⟩).ideal
              ⟨φi.opensRange, hAff⟩).map eΓ =
              Ideal.span {algebraMap R Ri f₃, algebraMap R Ri f₂}))
      (r s a b : Fin 6) (hab : a ≠ b) (i : Fin 5),
      let W₂ := cycleComponent Inc x₂
      let ι₂ : W₂ ⟶ Inc := cycleComponentι Inc x₂
      let R := Localization.Away (chartMinor r s a b)
      let g : R := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
        (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove i) F)))
      let Ri := Localization.Away g
      let φi : Spec (CommRingCat.of Ri) ⟶ Inc :=
        Spec.map (CommRingCat.ofHom (algebraMap R Ri)) ≫ chartInc r s a b
      let fRi (k : Fin 4) : Ri :=
        algebraMap R Ri (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff k)))
      let J2 : Ideal Ri := Ideal.span {fRi 3, fRi 2}
      let S := Ri ⧸ J2
      ∃ (φW2 : Spec (CommRingCat.of S) ⟶ W₂) (hOpen : IsOpenImmersion φW2),
        φW2 ≫ ι₂ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J2)) ≫ φi ∧
        (haveI : IsOpenImmersion φW2 := hOpen; φW2.opensRange = ι₂ ⁻¹ᵁ φi.opensRange) ∧
        IsDomain S ∧ IsNoetherianRing S ∧
        (∀ q : Spec (CommRingCat.of S),
          ι₂ (φW2 q) ∈ Set.range I.subschemeι ↔
            Ideal.Quotient.mk J2 (fRi 1) ∈ q.asIdeal ∧ Ideal.Quotient.mk J2 (fRi 0) ∈ q.asIdeal) ∧
        (∀ (q : Spec (CommRingCat.of S)) (ξI : I.subscheme),
          ι₂ (φW2 q) = I.subschemeι ξI →
          letI : (q.asIdeal : Ideal S).IsPrime := q.isPrime
          let A := @Localization.AtPrime S _ (q.asIdeal : Ideal S) q.isPrime
          let f1A : A := Localization.mk (Ideal.Quotient.mk J2 (fRi 1)) 1
          let f0A : A := Localization.mk (Ideal.Quotient.mk J2 (fRi 0)) 1
          Nonempty ((A ⧸ Ideal.span ({f1A, f0A} : Set A)) ≃+* I.subscheme.presheaf.stalk ξI)) := by
  classical
  intro P5 toBaseP5 Prod diagP5 UopenP5 Inc openImmP5 coeff I hI x₂ hW2Charts
    r s a b hab i W₂ ι₂ R g Ri φi fRi J2 S
  have hc3 : coeff 3 = MvPolynomial.rename Sum.inr F := (coeff_formulas F hhom).2.2.1
  have hc2 : coeff 2 = ∑ k : Fin 6, MvPolynomial.X (Sum.inl k) * MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F) :=
    (coeff_formulas F hhom).2.2.2
  haveI : IsOpenImmersion (chartInc r s a b) := (chartInc_properties F).1 r s a b
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R Ri))) :=
    IsOpenImmersion.of_isLocalization g
  haveI : IsOpenImmersion φi := inferInstance
  have hAffi : IsAffineOpen φi.opensRange := isAffineOpen_opensRange φi
  have hJ2Eq := (hW2Charts r s a b hab).2 i hAffi
  obtain ⟨φW2, hOpen, hComp, hRange⟩ := subscheme_chart_of_ideal_eq
    (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x₂}, isClosed_closure⟩) φi hAffi J2 hJ2Eq
  haveI : IsOpenImmersion φW2 := hOpen
  haveI : IsNoetherianRing R := IsLocalization.isNoetherianRing (Submonoid.powers (chartMinor r s a b)) R inferInstance
  haveI : IsNoetherianRing Ri := IsLocalization.isNoetherianRing (Submonoid.powers g) Ri inferInstance
  have hNoethS : IsNoetherianRing S := Ideal.Quotient.isNoetherianRing _
  have hDomS : IsDomain S := by
    have hSNonempty : Nonempty (Spec (CommRingCat.of S)) := by
      obtain ⟨x₀, y₀, hyNe, hdNe, hyF, hTan0, hxNe, hMinNe⟩ :=
        exists_smooth_cubic_generic_point F hF hhom hSmooth
      let ev0 : MvPolynomial (Fin 5 ⊕ Fin 5) ℂ →ₐ[ℂ] ℂ :=
        MvPolynomial.aeval (Sum.elim (fun m => x₀ (r.succAbove m) / x₀ r) (fun m => y₀ (s.succAbove m) / y₀ s))
      have hev_u : ∀ k, ev0 (uCoord r k) = x₀ k / x₀ r := fun k => by
        obtain hkr | ⟨m, rfl⟩ := Fin.eq_self_or_eq_succAbove r k
        · rw [hkr]; simp [ev0, uCoord, Fin.insertNth_apply_same, div_self (hxNe r)]
        · simp [ev0, uCoord, Fin.insertNth_apply_succAbove]
      have hev_v : ∀ k, ev0 (vCoord s k) = y₀ k / y₀ s := fun k => by
        obtain hks | ⟨m, rfl⟩ := Fin.eq_self_or_eq_succAbove s k
        · rw [hks]; simp [ev0, vCoord, Fin.insertNth_apply_same, div_self (hyNe s)]
        · simp [ev0, vCoord, Fin.insertNth_apply_succAbove]
      have hMin : ev0 (chartMinor r s a b) ≠ 0 := by
        dsimp only [chartMinor]; rw [map_sub, map_mul, map_mul, hev_u, hev_v, hev_u, hev_v]
        have hfac : x₀ a / x₀ r * (y₀ b / y₀ s) - x₀ b / x₀ r * (y₀ a / y₀ s) =
            (x₀ a * y₀ b - x₀ b * y₀ a) / (x₀ r * y₀ s) := by ring
        rw [hfac]; exact div_ne_zero (hMinNe a b hab) (mul_ne_zero (hxNe r) (hyNe s))
      let evR : R →+* ℂ := IsLocalization.Away.lift (chartMinor r s a b) (isUnit_iff_ne_zero.mpr hMin)
      have hG : evR g ≠ 0 := by
        dsimp only [g, evR]; rw [IsLocalization.Away.lift_eq]
        have hComp' : ev0.comp ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr)) =
            MvPolynomial.aeval (fun k => y₀ k / y₀ s) := by
          apply MvPolynomial.algHom_ext; intro k; simp [dehomog2, hev_v]
        change (ev0.comp ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr))) _ ≠ 0
        rw [hComp']
        have hhomD : (MvPolynomial.pderiv (r.succAbove i) F).IsHomogeneous 2 := by
          have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
          intro d hd; rw [MvPolynomial.coeff_pderiv] at hd
          have hd' : F.coeff (d + Finsupp.single (r.succAbove i) 1) ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at hd; exact hd rfl
          have h3 := hhomF hd'
          have h1 : Finsupp.weight (1 : Fin 6 → ℕ) (Finsupp.single (r.succAbove i) 1) = 1 := by
            simp [Finsupp.weight_apply]
          rw [map_add, h1] at h3; omega
        have hEq : (fun k => y₀ k / y₀ s) = (y₀ s)⁻¹ • y₀ := by funext k; simp [div_eq_inv_mul]
        change MvPolynomial.eval (fun k => y₀ k / y₀ s) _ ≠ 0
        rw [hEq, hhomD.eval_smul]
        exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hyNe s))) (hdNe _)
      let evRi : Ri →+* ℂ := IsLocalization.Away.lift g (isUnit_iff_ne_zero.mpr hG)
      have hF30 : evRi (fRi 3) = 0 := by
        dsimp only [fRi, evRi, evR]; rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, hc3]
        have hComp' : ev0.comp ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr)) =
            MvPolynomial.aeval (fun k => y₀ k / y₀ s) := by
          apply MvPolynomial.algHom_ext; intro k; simp [dehomog2, hev_v]
        change (ev0.comp ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr))) F = 0
        rw [hComp']
        have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
        have hEq : (fun k => y₀ k / y₀ s) = (y₀ s)⁻¹ • y₀ := by funext k; simp [div_eq_inv_mul]
        change MvPolynomial.eval (fun k => y₀ k / y₀ s) F = 0
        rw [hEq, hhomF.eval_smul, hyF, mul_zero]
      have hF20 : evRi (fRi 2) = 0 := by
        dsimp only [fRi, evRi, evR]; rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
          hc2, map_sum, map_sum]
        have hterm : ∀ k : Fin 6, ev0 (dehomog2 r s (MvPolynomial.X (Sum.inl k) *
            MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F))) =
            (x₀ r)⁻¹ * (y₀ s)⁻¹ ^ 2 * (x₀ k * MvPolynomial.eval y₀ (MvPolynomial.pderiv k F)) := fun k => by
          rw [map_mul, map_mul]
          have hu : ev0 (dehomog2 r s (MvPolynomial.X (Sum.inl k))) = (x₀ r)⁻¹ * x₀ k := by
            simpa [dehomog2, div_eq_inv_mul, mul_comm] using hev_u k
          have hd : ev0 (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F))) =
              (y₀ s)⁻¹ ^ 2 * MvPolynomial.eval y₀ (MvPolynomial.pderiv k F) := by
            have hComp' : ev0.comp ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr)) =
                MvPolynomial.aeval (fun m => y₀ m / y₀ s) := by
              apply MvPolynomial.algHom_ext; intro m; simp [dehomog2, hev_v]
            change (ev0.comp ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr))) _ = _
            rw [hComp']
            have hhomD : (MvPolynomial.pderiv k F).IsHomogeneous 2 := by
              have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
              intro d hd; rw [MvPolynomial.coeff_pderiv] at hd
              have hd' : F.coeff (d + Finsupp.single k 1) ≠ 0 := fun h0 => by
                rw [h0, zero_mul] at hd; exact hd rfl
              have h3 := hhomF hd'
              have h1 : Finsupp.weight (1 : Fin 6 → ℕ) (Finsupp.single k 1) = 1 := by
                simp [Finsupp.weight_apply]
              rw [map_add, h1] at h3; omega
            have hEq : (fun m => y₀ m / y₀ s) = (y₀ s)⁻¹ • y₀ := by funext m; simp [div_eq_inv_mul]
            change MvPolynomial.eval (fun m => y₀ m / y₀ s) _ = _
            rw [hEq, hhomD.eval_smul]
          rw [hu, hd]; ring
        rw [show (∑ k : Fin 6, ev0.toRingHom ((dehomog2 r s) (MvPolynomial.X (Sum.inl k) *
            MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F)))) =
            ∑ k : Fin 6, (x₀ r)⁻¹ * (y₀ s)⁻¹ ^ 2 * (x₀ k * MvPolynomial.eval y₀ (MvPolynomial.pderiv k F)) from
          Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum, hTan0, mul_zero]
      let evS : S →+* ℂ := Ideal.Quotient.lift J2 evRi (by
        intro z hz
        have hle : J2 ≤ RingHom.ker evRi := Ideal.span_le.mpr (by
          rintro _ (rfl | rfl)
          · exact hF30
          · exact hF20)
        exact hle hz)
      exact ⟨Spec.map (CommRingCat.ofHom evS) ⟨⊥, Ideal.isPrime_bot⟩⟩
    haveI : Nonempty (Spec (CommRingCat.of S)) := hSNonempty
    haveI : PreirreducibleSpace (Spec (CommRingCat.of S)) := ⟨fun u v hu hv hun hvn => by
      obtain ⟨_, ⟨_, ⟨a', ha', rfl⟩, ⟨b', hb', hab'⟩⟩⟩ :=
        (PreirreducibleSpace.isPreirreducible_univ (X := W₂)) _ _
          (φW2.isOpenEmbedding.isOpenMap u hu) (φW2.isOpenEmbedding.isOpenMap v hv)
          ⟨φW2 hun.some, trivial, hun.some, hun.some_mem.2, rfl⟩
          ⟨φW2 hvn.some, trivial, hvn.some, hvn.some_mem.2, rfl⟩
      exact ⟨a', trivial, ha', (φW2.isOpenEmbedding.injective hab') ▸ hb'⟩⟩
    haveI : IrreducibleSpace (Spec (CommRingCat.of S)) :=
      { isPreirreducible_univ := PreirreducibleSpace.isPreirreducible_univ, toNonempty := hSNonempty }
    haveI : IsReduced (Spec (CommRingCat.of S)) := isReduced_of_isOpenImmersion φW2
    haveI : IsIntegral (Spec (CommRingCat.of S)) :=
      isIntegral_of_irreducibleSpace_of_isReduced _
    exact (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv.isDomain_iff.mp
      (inferInstance : IsDomain Γ(Spec (.of S), ⊤))
  have hI_on_φi : (I.ideal ⟨φi.opensRange, hAffi⟩).map
      ((φi.appLE φi.opensRange ⊤ (by simp) ≫ (Scheme.ΓSpecIso (.of Ri)).hom).hom) =
      Ideal.span (Set.range fRi) := by
    have hAffR := isAffineOpen_opensRange (chartInc r s a b)
    have hIR := hI r s a b hAffR
    have hLeInc : φi.opensRange ≤ (chartInc r s a b).opensRange := by
      rintro _ ⟨q, rfl⟩; dsimp only [φi]; rw [Scheme.Hom.comp_apply]; exact Set.mem_range_self _
    have hMapRes := I.map_ideal (U := ⟨φi.opensRange, hAffi⟩) (V := ⟨(chartInc r s a b).opensRange, hAffR⟩) hLeInc
    let eΓR : Γ(Inc, (chartInc r s a b).opensRange) →+* R :=
      ((chartInc r s a b).appLE (chartInc r s a b).opensRange ⊤ (by simp) ≫
        (Scheme.ΓSpecIso (.of R)).hom).hom
    let eΓi : Γ(Inc, φi.opensRange) →+* Ri :=
      (φi.appLE φi.opensRange ⊤ (by simp) ≫ (Scheme.ΓSpecIso (.of Ri)).hom).hom
    have hComm : eΓi.comp (Inc.presheaf.map (homOfLE hLeInc).op).hom = (algebraMap R Ri).comp eΓR := by
      ext x
      change (Scheme.ΓSpecIso (.of Ri)).hom
        ((Inc.presheaf.map (homOfLE hLeInc).op ≫ φi.appLE φi.opensRange ⊤ (by simp)) x) = algebraMap R Ri (eΓR x)
      rw [Scheme.Hom.map_appLE]
      have hCompLE : φi.appLE (chartInc r s a b).opensRange ⊤ (by
            intro q _; change (Spec.map (CommRingCat.ofHom (algebraMap R Ri)) ≫ chartInc r s a b) q ∈
              (chartInc r s a b).opensRange
            rw [Scheme.Hom.comp_apply]; exact Set.mem_range_self _) =
          (chartInc r s a b).appLE (chartInc r s a b).opensRange ⊤ (by simp) ≫
            (Spec.map (CommRingCat.ofHom (algebraMap R Ri))).appLE ⊤ ⊤ le_rfl :=
        Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom (algebraMap R Ri))) (chartInc r s a b)
          (chartInc r s a b).opensRange ⊤ ⊤ (by simp) le_rfl
      rw [hCompLE]
      change (Scheme.ΓSpecIso (.of Ri)).hom
        ((Spec.map (CommRingCat.ofHom (algebraMap R Ri))).appLE ⊤ ⊤ le_rfl
          ((chartInc r s a b).appLE (chartInc r s a b).opensRange ⊤ (by simp) x)) = _
      have hInv : (chartInc r s a b).appLE (chartInc r s a b).opensRange ⊤ (by simp) x =
          (Scheme.ΓSpecIso (.of R)).inv (eΓR x) :=
        (congrArg (fun ψ => ψ ((chartInc r s a b).appLE (chartInc r s a b).opensRange ⊤ (by simp) x))
          (Scheme.ΓSpecIso (.of R)).hom_inv_id).symm
      rw [hInv]
      have hAppTop : (Spec.map (CommRingCat.ofHom (algebraMap R Ri))).appLE ⊤ ⊤ le_rfl
          ((Scheme.ΓSpecIso (.of R)).inv (eΓR x)) =
          (Spec.map (CommRingCat.ofHom (algebraMap R Ri))).appTop
            ((Scheme.ΓSpecIso (.of R)).inv (eΓR x)) := by
        simp [Scheme.Hom.appLE, Scheme.Hom.appTop]; rfl
      rw [hAppTop]
      have hNat := congrArg (fun ψ => ψ (eΓR x))
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R Ri)))
      change (Scheme.ΓSpecIso (.of Ri)).hom
        (((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom (algebraMap R Ri))).appTop) (eΓR x)) = _
      rw [← hNat]
      exact congrArg (fun ψ => ψ (algebraMap R Ri (eΓR x))) (Scheme.ΓSpecIso (.of Ri)).inv_hom_id
    change (I.ideal ⟨φi.opensRange, hAffi⟩).map eΓi = Ideal.span (Set.range fRi)
    rw [← hMapRes, Ideal.map_map]
    trans (I.ideal ⟨(chartInc r s a b).opensRange, hAffR⟩).map ((algebraMap R Ri).comp eΓR)
    · exact congrArg (fun f => (I.ideal ⟨(chartInc r s a b).opensRange, hAffR⟩).map f) hComm
    · rw [← Ideal.map_map, hIR, Ideal.map_span]
      congr 1; ext y; simp only [Set.mem_image, Set.mem_range, fRi, coeff]
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩; exact ⟨_, ⟨k, rfl⟩, rfl⟩
  obtain ⟨φI, hφI_open, hφI_comp, hφI_range⟩ :=
    subscheme_chart_of_ideal_eq I φi hAffi (Ideal.span (Set.range fRi)) hI_on_φi
  have hSpanEq : Ideal.span (Set.range fRi) =
      J2 ⊔ Ideal.span {fRi 1, fRi 0} := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      · exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _))
      · exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      · exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))
    · refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rintro _ (rfl | rfl) <;> exact Ideal.subset_span ⟨_, rfl⟩
      · rintro _ (rfl | rfl) <;> exact Ideal.subset_span ⟨_, rfl⟩
  let JI_S : Ideal S := Ideal.span {Ideal.Quotient.mk J2 (fRi 1), Ideal.Quotient.mk J2 (fRi 0)}
  have hComapJI : JI_S.comap (Ideal.Quotient.mk J2) = Ideal.span (Set.range fRi) := by
    rw [hSpanEq]
    dsimp only [JI_S]
    have hMap : (Ideal.span ({fRi 1, fRi 0} : Set Ri)).map (Ideal.Quotient.mk J2) =
        Ideal.span {Ideal.Quotient.mk J2 (fRi 1), Ideal.Quotient.mk J2 (fRi 0)} := by
      rw [Ideal.map_span]; simp [Set.image_pair]
    rw [← hMap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]
  refine ⟨φW2, hOpen, hComp, hRange, hDomS, hNoethS, fun q => ?_, fun q ξI hξI => ?_⟩
  · let qRi : Spec (CommRingCat.of Ri) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J2)) q
    have hPt : ι₂ (φW2 q) = φi qRi :=
      (Scheme.Hom.comp_apply φW2 ι₂ q).symm.trans
        ((congrArg (fun f => f q) hComp).trans (Scheme.Hom.comp_apply _ φi q))
    change ι₂ (φW2 q) ∈ Set.range I.subschemeι ↔ _
    rw [hPt]
    constructor
    · rintro ⟨ξI, hξI⟩
      have hMem : ξI ∈ φI.opensRange := by
        rw [hφI_range]; change I.subschemeι ξI ∈ φi.opensRange; rw [hξI]; exact Set.mem_range_self qRi
      obtain ⟨qI, rfl⟩ := hMem
      have hqRi : qRi = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range fRi)))) qI := by
        apply φi.isOpenEmbedding.injective
        rw [← hξI, ← Scheme.Hom.comp_apply, hφI_comp, Scheme.Hom.comp_apply]
      have hLeSpan : Ideal.span (Set.range fRi) ≤ qRi.asIdeal := by
        rw [hqRi]
        intro x hx
        change Ideal.Quotient.mk (Ideal.span (Set.range fRi)) x ∈ qI.asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact zero_mem _
      exact ⟨hLeSpan (Ideal.subset_span ⟨1, rfl⟩), hLeSpan (Ideal.subset_span ⟨0, rfl⟩)⟩
    · rintro ⟨hf1, hf0⟩
      have hLeSpan : Ideal.span (Set.range fRi) ≤ qRi.asIdeal := by
        rw [← hComapJI]; intro x hx
        have hJI_le : JI_S ≤ q.asIdeal := Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption)
        exact hJI_le hx
      let qI : Spec (CommRingCat.of (Ri ⧸ Ideal.span (Set.range fRi))) :=
        ⟨qRi.asIdeal.map (Ideal.Quotient.mk (Ideal.span (Set.range fRi))),
          Ideal.map_isPrime_of_surjective (H := qRi.isPrime) Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hLeSpan)⟩
      refine ⟨φI qI, ?_⟩
      rw [← Scheme.Hom.comp_apply, hφI_comp, Scheme.Hom.comp_apply]
      congr 1; apply PrimeSpectrum.ext
      change (qRi.asIdeal.map (Ideal.Quotient.mk _)).comap (Ideal.Quotient.mk _) = qRi.asIdeal
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
      exact sup_eq_left.mpr hLeSpan
  · haveI : q.asIdeal.IsPrime := q.isPrime
    let qRi : Spec (CommRingCat.of Ri) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J2)) q
    have hPt : I.subschemeι ξI = φi qRi := by
      rw [← hξI]
      exact (Scheme.Hom.comp_apply φW2 ι₂ q).symm.trans
        ((congrArg (fun f => f q) hComp).trans (Scheme.Hom.comp_apply _ φi q))
    have hMem : ξI ∈ φI.opensRange := by
      rw [hφI_range]; change I.subschemeι ξI ∈ φi.opensRange; rw [hPt]; exact Set.mem_range_self qRi
    obtain ⟨qI, rfl⟩ := hMem
    haveI : IsOpenImmersion φI := hφI_open
    haveI : qI.asIdeal.IsPrime := qI.isPrime
    let eStalk1 : Localization.AtPrime qI.asIdeal ≃+* I.subscheme.presheaf.stalk (φI qI) :=
      ((Spec.stalkIso (.of (Ri ⧸ Ideal.span (Set.range fRi))) qI).symm ≪≫
        (asIso (φI.stalkMap qI)).symm).commRingCatIsoToRingEquiv
    have hqRi : qRi = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range fRi)))) qI := by
      apply φi.isOpenEmbedding.injective
      rw [← hPt, ← Scheme.Hom.comp_apply, hφI_comp, Scheme.Hom.comp_apply]
    let πSI : S →+* (Ri ⧸ Ideal.span (Set.range fRi)) :=
      Ideal.Quotient.lift J2 (Ideal.Quotient.mk (Ideal.span (Set.range fRi))) (by
        intro x hx; rw [Ideal.Quotient.eq_zero_iff_mem, hSpanEq]; exact Ideal.mem_sup_left hx)
    have hπSI_surj : Function.Surjective πSI := fun y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk J2 x, rfl⟩
    have hπSI_ker : RingHom.ker πSI = JI_S := by
      ext y; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk (Ideal.span (Set.range fRi)) x = 0 ↔ Ideal.Quotient.mk J2 x ∈ JI_S
      rw [Ideal.Quotient.eq_zero_iff_mem, ← hComapJI]; rfl
    have hπSI_comap : (qI.asIdeal : Ideal (Ri ⧸ Ideal.span (Set.range fRi))).comap πSI = (q.asIdeal : Ideal S) := by
      ext y; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have h := congrArg (fun p => x ∈ p.asIdeal) hqRi
      exact iff_of_eq h.symm
    obtain ⟨eLoc⟩ := localization_quotient_equiv πSI hπSI_surj
      (q.asIdeal : Ideal S) (qI.asIdeal : Ideal (Ri ⧸ Ideal.span (Set.range fRi))) hπSI_comap
      (Ideal.Quotient.mk J2 (fRi 1)) (Ideal.Quotient.mk J2 (fRi 0)) hπSI_ker
    exact ⟨eLoc.trans eStalk1⟩

lemma w2_cov
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
    let diagP5 : P5 ⟶ Prod := pullback.diagonal toBaseP5
    let UopenP5 : Prod.Opens := ⟨(Set.range diagP5)ᶜ,
      isOpen_compl_iff.mpr diagP5.isClosedEmbedding.isClosed_range⟩
    let Inc : Scheme.{0} := UopenP5.toScheme
    let openImmP5 : Inc ⟶ Prod := UopenP5.ι
    letI : Inc.Over (Spec (CommRingCat.of ℂ)) :=
      ⟨openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5⟩
    haveI : LocallyOfFiniteType (Inc ↘ Spec (CommRingCat.of ℂ)) := inc_locallyOfFiniteType_aux
    haveI : IsLocallyNoetherian Inc :=
      LocallyOfFiniteType.isLocallyNoetherian (Inc ↘ Spec (CommRingCat.of ℂ))
    let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := fun k =>
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
          Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X)
        F).coeff k
    ∀ (x₂ : Inc)
      (_hW2Charts : ∀ (r s a b : Fin 6) (hab : a ≠ b),
        let R := Localization.Away (chartMinor r s a b)
        let f₃ : R := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff 3))
        let f₂ : R := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff 2))
        (∀ (q : Spec (CommRingCat.of R)),
          chartInc r s a b q ∈ closure ({x₂} : Set Inc) ↔ f₃ ∈ q.asIdeal ∧ f₂ ∈ q.asIdeal))
      (z : cycleComponent Inc x₂),
      ∃ (r s a b : Fin 6) (hab : a ≠ b) (i : Fin 5),
        let R := Localization.Away (chartMinor r s a b)
        let g : R := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
          (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove i) F)))
        let Ri := Localization.Away g
        cycleComponentι Inc x₂ z ∈
          (Spec.map (CommRingCat.ofHom (algebraMap R Ri)) ≫ chartInc r s a b).opensRange := by
  classical
  intro P5 toBaseP5 Prod diagP5 UopenP5 Inc openImmP5 coeff x₂ hW2Clos z
  have hc3 : coeff 3 = MvPolynomial.rename Sum.inr F := (coeff_formulas F hhom).2.2.1
  have hc2 : coeff 2 = ∑ k : Fin 6, MvPolynomial.X (Sum.inl k) * MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F) :=
    (coeff_formulas F hhom).2.2.2
  obtain ⟨r, s, a, b, hmem⟩ := (chartInc_properties F).2.2.2.1 (cycleComponentι Inc x₂ z)
  have hab : a ≠ b := by
    rintro rfl; obtain ⟨q, -⟩ := hmem
    have h0 : chartMinor r s a a = 0 := by simp [chartMinor]
    have hUnit : IsUnit (0 : Localization.Away (chartMinor r s a a)) := by
      have h1 := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (chartMinor r s a a)) (chartMinor r s a a)
      have h2 : algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (Localization.Away (chartMinor r s a a)) (chartMinor r s a a) = 0 := by
        rw [h0, map_zero]
      exact h2 ▸ h1
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (zero_mem _) hUnit)
  obtain ⟨q, hq⟩ := hmem
  have hClos : chartInc r s a b q ∈ closure ({x₂} : Set Inc) := by
    rw [hq]; exact (mem_cycleComponent_support_iff Inc x₂ (cycleComponentι Inc x₂ z)).mp z.2
  obtain ⟨hf3, hf2⟩ := (hW2Clos r s a b hab q).mp hClos
  have hex : ∃ i : Fin 5,
      algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (Localization.Away (chartMinor r s a b))
        (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove i) F))) ∉ q.asIdeal :=
    exists_pderiv_notMem_of_f3_f2 F hF hhom hSmooth r s a b
      (RingHom.id _) q.asIdeal q.isPrime (hc3 ▸ hf3) (hc2 ▸ hf2)
  obtain ⟨i, hi⟩ := hex
  let R := Localization.Away (chartMinor r s a b)
  let g : R := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
    (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove i) F)))
  obtain ⟨q', hq'⟩ := mem_range_specMap_away g q hi
  exact ⟨r, s, a, b, hab, i, q', by rw [Scheme.Hom.comp_apply, hq', hq]⟩

end HodgeAtoms.IncidenceChowClass
end
end
