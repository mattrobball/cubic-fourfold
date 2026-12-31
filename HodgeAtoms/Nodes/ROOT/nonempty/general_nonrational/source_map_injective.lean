module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.pushforward_exceptional_pair_determines_class
public import Hironaka.Scheme.Smooth.BlowUpSmooth
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.exists_fibre_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fixed_degree_determines_exceptional_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Hironaka.Scheme.BlowUp.Glue.Global
public import HodgeAtoms.Nodes.Concepts.SmoothConnectedClosedSubvariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import Hironaka.Algebra.Local.PowerSeriesRegular
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

open Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The source coefficient substitution on a blowup is an injective ring homomorphism.
The variables in `x` index the unit and higher-degree coordinates, and `Fin m` indexes
the divisor coordinates. Each `pairing i` evaluates the corresponding rational divisor
class on effective numerical curve classes.

The Laurent uniformizer is `𝔮⁻¹⸍ᴺ`, so `𝔮 ^ (-D · β)` has uniformizer exponent
`N * (D · β)`. The factorial product gives the divisor exponential's coefficient at
multidegree `v`. The formula is imposed on every series in the restricted ring. -/
@[blueprint "ROOT.nonempty.general_nonrational.source_map_injective"]
theorem sourceMapInjective
    (Y : SmoothProjectiveComplexVariety) (n r : ℕ)
    [SmoothOfRelativeDimension n Y.structureMap]
    (I : Y.scheme.IdealSheafData)
    (_hZ : SmoothConnectedClosedSubvariety Y.structureMap I.subschemeι
      (I.subschemeι ≫ Y.structureMap))
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.structureMap)]
    (_hr : 2 ≤ r) (hrn : r ≤ n)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (LBl : TauCeti.AlgebraicGeometry.InvertibleSheaf I.blowUp)
    (_hL : IsAmple Y.scheme L) (hLBl : IsAmple I.blowUp LBl)
    (m s : ℕ) (hms : m ≤ s)
    (k : {i : Fin (s + 1) // m < i.val} → ℕ) (hk : ∀ i, 2 ≤ k i)
    (N : ℕ) (_hN : 0 < N)
    (_hdiv : (if Even r then r - 1 else 2 * (r - 1)) ∣ N) :
    let φ := I.blowUpπ
    letI : IsProper φ := by
      let := LocallyOfFiniteType.isLocallyNoetherian Y.structureMap
      exact Scheme.IdealSheafData.blowUp.isProper_π I
    let fBl := φ ≫ Y.structureMap
    letI : IsProper fBl := by
      change IsProper (φ ≫ Y.structureMap)
      infer_instance
    letI : I.blowUp.Over (Spec (.of ℂ)) := OverClass.ofHom fBl
    letI : IsProper (I.blowUp ↘ Spec (.of ℂ)) := ‹IsProper fBl›
    letI : SmoothOfRelativeDimension n (I.blowUp ↘ Spec (.of ℂ)) :=
      smoothOfRelativeDimension_blowUpπ_comp Y.structureMap n r I hrn
    let D := I.exceptionalDivisor
    let hD : D.IsEffectiveCartierIdeal :=
      (Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible D).mpr
        (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I)
    let O_D :=
      «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
        D hD
    let push := properNumericalCurvePushforward (v := fBl) (w := Y.structureMap) φ rfl
    let degree := degreeOnNumericalQuotient fBl O_D
    let MBl := ↥(effectiveNumericalCurveClasses fBl)
    let M := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let x := Option {i : Fin (s + 1) // m < i.val}
    let R := ↥(coefficientRings (F := ℂ) I.blowUp n LBl hLBl ℂ m s hms k hk).finiteHomogeneous
    let K := LaurentSeries ℂ
    let B := TauCeti.NovikovSeries K M (energyOnEffectiveNumericalClasses Y.structureMap L)
    let S := MvPowerSeries (x ⊕ Fin m) B
    ∀ (pairing : Fin m → MBl →+ ℚ),
      ∃ ψ : R →+* S, Function.Injective ψ ∧
        ∀ (a : R) (α : M) (u : x →₀ ℕ) (v : Fin m →₀ ℕ),
          let support : Set MBl :=
            {β | push β.val = α.val ∧ MvPowerSeries.coeff u (a.val.coeff β) ≠ 0}
          support.Finite ∧
            (MvPowerSeries.coeff
              (u.embDomain Function.Embedding.inl + v.embDomain Function.Embedding.inr)
              (ψ a)).coeff α =
              ∑ᶠ β ∈ support, HahnSeries.single ((N : ℤ) * degree β.val)
                (MvPowerSeries.coeff u (a.val.coeff β) *
                  ∏ i : Fin m, (pairing i β : ℂ) ^ v i / ((v i).factorial : ℂ)) := by
  intro φ fBl D hD O_D push degree MBl M x R K B S pairing
  classical
  let : IsProper φ := by
    let := LocallyOfFiniteType.isLocallyNoetherian Y.structureMap
    exact Scheme.IdealSheafData.blowUp.isProper_π I
  let : IsProper fBl := by
    change IsProper (φ ≫ Y.structureMap)
    infer_instance
  let : I.blowUp.Over (Spec (.of ℂ)) := OverClass.ofHom fBl
  let : IsProper (I.blowUp ↘ Spec (.of ℂ)) := ‹IsProper fBl›
  let : SmoothOfRelativeDimension n (I.blowUp ↘ Spec (.of ℂ)) :=
    smoothOfRelativeDimension_blowUpπ_comp Y.structureMap n r I hrn
  have hP := smoothProjectiveComplexVariety_isGrothendieckProjective Y
  let : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  let eG := energyOnEffectiveNumericalClasses Y.structureMap L
  have henergy (d : M) : 0 ≤ eG d := by
    by_cases hd : d = 0
    · rw [hd, map_zero]
    · exact (positiveEnergyOnEffectiveNumericalClasses Y L hP _hL d hd).le
  have hfinite (E : ℝ) : {d : M | eG d ≤ E}.Finite :=
    (boundedDegreeFiniteness Y hP n L _hL E).1
  have hG (C : ℝ) : {d : M | eG d < C}.Finite :=
    (hfinite C).subset fun d h => show eG d ≤ C from le_of_lt (show eG d < C from h)
  have hanti (α : M) : {q : M × M | q.1 + q.2 = α}.Finite := by
    refine ((hfinite (eG α)).prod (hfinite (eG α))).subset ?_
    rintro ⟨a, b⟩ hq
    have hq' : a + b = α := hq
    have hsum : eG a + eG b = eG α := by rw [← map_add, hq']
    have ha := henergy a
    have hb := henergy b
    exact ⟨show eG a ≤ eG α by linarith, show eG b ≤ eG α by linarith⟩
  let pM : MBl →+ M := AddMonoidHom.codRestrict
    (push.comp (effectiveNumericalCurveClasses fBl).subtype)
    (effectiveNumericalCurveClasses Y.structureMap)
    (fun β => SourceMapInjective.properPushforward_mem_effective φ rfl β.2)
  let dM : MBl →+ ℤ := degree.comp (effectiveNumericalCurveClasses fBl).subtype
  have hpair := pushforwardExceptionalPairDeterminesClass Y n r I _hZ _hr hrn
  have hinj : Function.Injective fun β : MBl => (pM β, dM β) := by
    intro β γ h
    apply Subtype.ext
    apply hpair
    have h' : (pM β, dM β) = (pM γ, dM γ) := h
    have h1 : pM β = pM γ := congrArg Prod.fst h'
    have h2 : dM β = dM γ := congrArg Prod.snd h'
    exact Prod.ext (congrArg Subtype.val h1) h2
  let rings := coefficientRings (F := ℂ) I.blowUp n LBl hLBl ℂ m s hms k hk
  have hR : ∀ a ∈ rings.finiteHomogeneous,
      ∀ (α : M) (u : x →₀ ℕ),
        {β : MBl | pM β = α ∧ MvPowerSeries.coeff u (a.coeff β) ≠ 0}.Finite := by
    intro a ha α u
    let curveDegree : MBl →+ ℤ :=
      2 • numericalTangentFirstChernDegree (k := ℂ) (X := I.blowUp) n
    let variableWeight : x → ℤ := fun
      | none => 2
      | some i => 2 - 2 * (k i : ℤ)
    obtain ⟨t, b, w, hb, rfl⟩ := (rings.finiteHomogeneous_mem_iff a).mp ha
    let grade := Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials.gradingOfCurveMonomials
      (k := ℂ) (X := I.blowUp) n 0
    have hgrade : ∀ β : MBl, grade (β.val, 0) = curveDegree β := by
      intro β
      have h : grade (β.val, 0) =
          2 * numericalTangentFirstChernDegree (k := ℂ) (X := I.blowUp) n β +
            4 * 0 + 2 * 0 * 0 + 2 * 0 := rfl
      change _ = 2 • numericalTangentFirstChernDegree (k := ℂ) (X := I.blowUp) n β
      rw [h, nsmul_eq_mul]
      simp
    have hdeg : ∀ (β : MBl) (c : ℤ),
        curveDegree β + u.sum (fun v e => (e : ℤ) * variableWeight v) = c →
        c = grade (β.val, 0) + Finsupp.weight variableWeight u := by
      intro β c h
      rw [hgrade, Finsupp.weight_apply, ← h]
      simp
    have hsub : ∀ j, {β : MBl | pM β = α ∧
        MvPowerSeries.coeff u ((b j).coeff β) ≠ 0}.Subsingleton := by
      intro j β₁ hβ₁ β₂ hβ₂
      have hfixed := (Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fixedDegreeDeterminesExceptionalIntersection
        Y n r I _hZ _hr hrn hms k hk u (w j)).2 β₁ β₂ α.1
        (congrArg Subtype.val hβ₁.1) (congrArg Subtype.val hβ₂.1)
        (hdeg β₁ _ ((hb j).2 β₁ u hβ₁.2)) (hdeg β₂ _ ((hb j).2 β₂ u hβ₂.2))
      exact hinj (Prod.ext (hβ₁.1.trans hβ₂.1.symm) hfixed)
    refine (Set.finite_iUnion fun j => (hsub j).finite).subset ?_
    intro β hβ
    have hne := hβ.2
    erw [TauCeti.NovikovSeries.coeff_sum, map_sum] at hne
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact Set.mem_iUnion.mpr ⟨j, hβ.1, hj⟩
  obtain ⟨ψ, hψ, hform⟩ := SourceMapInjective.exists_fibre_substitution (X := x) (eG := eG)
    N _hN dM pairing pM hinj hanti hG
    rings.finiteHomogeneous hR
  refine ⟨ψ, hψ, fun a α u v => ?_⟩
  intro support
  have hset : {β : MBl | pM β = α ∧ MvPowerSeries.coeff u (a.1.coeff β) ≠ 0} = support := by
    ext β
    exact and_congr_left' Subtype.ext_iff
  refine ⟨hset ▸ hR a.1 a.2 α u, ?_⟩
  have h := hform a α u v
  rw [hset] at h
  exact h

end HodgeAtoms
