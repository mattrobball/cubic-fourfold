module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.localization_dual_partial
import all HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.localization_dual_partial

public section

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The localized dual-number map extends the polynomial map. -/
theorem localizationDualPartial_algebraMap
    (x : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)) (k : Fin 6)
    (b : MvPolynomial (Fin 6) ℂ) :
    let L := Localization x.asHomogeneousIdeal.toIdeal.primeCompl
    localizationDualPartial x k (algebraMap _ L b) =
      TrivSqZeroExt.inl (algebraMap _ L b) +
        TrivSqZeroExt.inr (algebraMap _ L (MvPolynomial.pderiv k b)) := by
  let _ := x.isPrime
  simp [localizationDualPartial, IsLocalization.lift_eq]

/-- The infinitesimal coefficient on a fraction is its partial derivative by the quotient rule. -/
theorem localizationDualPartial_mk_snd
    (x : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)) (k : Fin 6)
    (b t : MvPolynomial (Fin 6) ℂ) (ht : t ∈ x.asHomogeneousIdeal.toIdeal.primeCompl) :
    let s : x.asHomogeneousIdeal.toIdeal.primeCompl := ⟨t, ht⟩
    (localizationDualPartial x k (Localization.mk b s)).snd =
      Localization.mk (t * MvPolynomial.pderiv k b - b * MvPolynomial.pderiv k t) (s * s) := by
  let _ := x.isPrime
  let s : x.asHomogeneousIdeal.toIdeal.primeCompl := ⟨t, ht⟩
  let L := Localization x.asHomogeneousIdeal.toIdeal.primeCompl
  let numerator := t * MvPolynomial.pderiv k b - b * MvPolynomial.pderiv k t
  change (localizationDualPartial x k (Localization.mk b s)).snd =
    Localization.mk numerator (s * s)
  let frac : TrivSqZeroExt L L :=
    ⟨Localization.mk b s, Localization.mk numerator (s * s)⟩
  suffices heq : localizationDualPartial x k (Localization.mk b s) = frac by
    exact congrArg TrivSqZeroExt.snd heq
  delta localizationDualPartial
  conv_lhs => rw [Localization.mk_eq_mk'_apply]
  dsimp only
  apply (IsLocalization.lift_mk'_spec (S := L) _ b _ s).2
  let a := algebraMap (MvPolynomial (Fin 6) ℂ) L
  have hbs : Localization.mk b s * a t = a b := by
    rw [Localization.mk_eq_mk'_apply]
    exact IsLocalization.mk'_spec L b s
  have dual_pair (p q : L) :
      (TrivSqZeroExt.inl p + TrivSqZeroExt.inr q : TrivSqZeroExt L L) = ⟨p, q⟩ :=
    TrivSqZeroExt.inl_fst_add_inr_snd_eq ⟨p, q⟩
  change (TrivSqZeroExt.inl (a b) + TrivSqZeroExt.inr (a (MvPolynomial.pderiv k b)) :
    TrivSqZeroExt L L) =
    (TrivSqZeroExt.inl (a t) + TrivSqZeroExt.inr (a (MvPolynomial.pderiv k t)) :
      TrivSqZeroExt L L) * frac
  erw [dual_pair (a b), dual_pair (a t)]
  apply TrivSqZeroExt.ext
  · change a b = a t * Localization.mk b s
    rw [mul_comm, hbs]
  · change a (MvPolynomial.pderiv k b) =
      a t * Localization.mk numerator (s * s) +
        a (MvPolynomial.pderiv k t) * Localization.mk b s
    have htsq : a t * a t * Localization.mk numerator (s * s) = a numerator := by
      rw [← map_mul, Localization.mk_eq_mk'_apply]
      exact IsLocalization.mk'_spec' L numerator (s * s)
    apply (IsLocalization.map_units L s).mul_right_cancel
    change _ * a t = _ * a t
    rw [add_mul, mul_right_comm (a t), mul_assoc (a (MvPolynomial.pderiv k t)), hbs, htsq]
    simp only [numerator, map_sub, map_mul]
    ring
