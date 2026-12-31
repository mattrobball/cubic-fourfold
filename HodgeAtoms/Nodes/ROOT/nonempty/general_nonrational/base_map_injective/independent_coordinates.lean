module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.compose_recentered_and_submersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.translated_map_of_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.divisor_character.formal_exp.novikov_exp
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

/-! # The base pullback given by independent coordinates

For a smooth projective variety `Y`, coordinates `τ` in a power series ring over the Novikov series
of `Y` whose linear parts are independent give an injective ring map on the polynomial coefficient
ring of `Y`, by the divisor formula. -/

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators
open scoped MvPowerSeries.WithPiTopology

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

/-- Let `Y` be a smooth projective variety with an ample line bundle, and let `D j` be classes in
`H²(Y, ℂ)`. Let `τ` be `s + 1` power series over the Laurent-coefficient Novikov series of `Y` whose
linear parts at `Q = 0` are independent, such that the constant term of the divisor coordinate
`τ (j + 1)` at `Q = 0` is a complex number. Then the divisor formula with these coordinates and the
pairings `D j · β` defines an injective ring map on the polynomial coefficient ring of `Y`. -/
theorem exists_translatedEulerCoefficientMap_of_linearIndependent
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (hn : SmoothOfRelativeDimension n Y.over.hom)
    (AY : InvertibleSheaf Y.scheme) (hAY : IsAmple Y.scheme AY)
    (m s : ℕ) (hms : m ≤ s) (k : {i : Fin (s + 1) // m < i.val} → ℕ) (hk : ∀ i, 2 ≤ k i)
    (V : Type) [Fintype V]
    (divisor : Fin m → (TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (hfin : ∀ E : ℝ, {β : ↥(effectiveNumericalCurveClasses Y.structureMap) |
      energyOnEffectiveNumericalClasses Y.structureMap AY β ≤ E}.Finite)
    (τS : Fin (s + 1) → MvPowerSeries V (TauCeti.NovikovSeries (LaurentSeries ℂ)
      ↥(effectiveNumericalCurveClasses Y.structureMap)
      (energyOnEffectiveNumericalClasses Y.structureMap AY)))
    (a_div : Fin m → ℂ)
    (ha_div : ∀ j : Fin m,
      (MvPowerSeries.coeff (0 : V →₀ ℕ) (τS ⟨j.1 + 1, by omega⟩)).coeff 0 =
        algebraMap ℂ (LaurentSeries ℂ) (a_div j))
    (hrank : LinearIndependent (LaurentSeries ℂ) (fun i : Fin (s + 1) => fun α : V =>
      (MvPowerSeries.coeff (Finsupp.single α 1) (τS i)).coeff 0)) :
    letI : Y.scheme.Over (Spec (.of ℂ)) := OverClass.ofHom Y.structureMap
    letI : LocallyOfFiniteType (Y.scheme ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    letI : IsLocallyNoetherian Y.over.left :=
      @LocallyOfFiniteType.isLocallyNoetherian _ _ Y.over.hom
        (inferInstanceAs (LocallyOfFiniteType Y.structureMap))
        (inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ))))
    letI : IsProper (Y.scheme ↘ Spec (.of ℂ)) := IsProjective.isProper (f := Y.structureMap)
    letI : SmoothOfRelativeDimension n (Y.scheme ↘ Spec (.of ℂ)) := hn
    let MY := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let energy := energyOnEffectiveNumericalClasses Y.structureMap AY
    let IY := Option {i : Fin (s + 1) // m < i.val}
    let rings := coefficientRings (F := ℂ) Y.scheme n AY hAY ℂ m s hms k hk
    let CY := ↥rings.polynomial
    let K := LaurentSeries ℂ
    let B := TauCeti.NovikovSeries K MY energy
    let S := MvPowerSeries V B
    let x_idx : IY → Fin (s + 1) := fun
      | none => 0
      | some i => i.1
    let d_idx : Fin m → Fin (s + 1) := fun j => ⟨j.1 + 1, by omega⟩
    let T := TopCat.of (ComplexPoint Y.over)
    let chow := (TauCeti.AlgebraicGeometry.Chow.cycleClass (X := Y.scheme) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup Y.scheme ≤
        TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Y.scheme 1 from fun _ hz =>
          TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff.mpr fun x hx =>
            TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr
              ⟨1, hz x hx, rfl⟩))
    let cl : oneCycleGroup Y.scheme →+ Singular.Homology ℚ T 2 :=
      (projectiveCycleClass Y.over 1).toAddMonoidHom.comp
      ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp chow)
    ∃ (pairing : Fin m → MY →+ ℂ) (ψ : CY →+* S),
      (∀ (j : Fin m) (β : MY) (c : oneCycleGroup Y.scheme),
        QuotientAddGroup.mk c = β.1 →
          pairing j β = mixedKroneckerPairing ℂ T 2 (divisor j) (cl c)) ∧
      Function.Injective ψ ∧
      Function.Injective (ψ.comp (Subring.inclusion rings.finiteHomogeneous_le_polynomial)) ∧
      IsTranslatedEulerCoefficientMap energy energy rings.polynomial
        (AddMonoidHom.id MY) (0 : MY →+ ℤ) pairing
        (fun v => τS (x_idx v)) (fun j => τS (d_idx j)) a_div ψ := by
  intro MY energy IY rings CY K B S x_idx d_idx T chow cl
  have : LocallyOfFiniteType (Y.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  have : IsLocallyNoetherian Y.over.left :=
    @LocallyOfFiniteType.isLocallyNoetherian _ _ Y.over.hom
      (inferInstanceAs (LocallyOfFiniteType Y.structureMap))
      (inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ))))
  have : SmoothOfRelativeDimension n Y.over.hom := hn
  have : T2Space (ComplexPoint Y.over) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen Y.over (fun x y =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (IsProjective.nonempty_presentation (f := Y.over.hom))) x y)
  have : SecondCountableTopology (ComplexPoint Y.over) := ComplexPoint.secondCountableTopology Y.over
  obtain ⟨p, hp, _⟩ := (numericalPairing Y.over n).2
  let pairing (j : Fin m) : MY →+ ℂ :=
    (p (divisor j)).comp (effectiveNumericalCurveClasses Y.structureMap).subtype
  have hpair (j : Fin m) (β : MY) (c : oneCycleGroup Y.scheme)
      (hc : QuotientAddGroup.mk c = β.1) :
      pairing j β = mixedKroneckerPairing ℂ T 2 (divisor j) (cl c) := by
    change p (divisor j) β.1 = _
    rw [← hc]
    exact hp _ c
  have hpos : ∀ β : MY, β ≠ 0 → 0 < energy β :=
    positiveEnergyOnEffectiveNumericalClasses Y AY
      (smoothProjectiveComplexVariety_isGrothendieckProjective Y) hAY
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
  have hExp := (novikovFormalExp_spec (σ := V) (K := K) energy hpos).1
  obtain ⟨ψ, hψ_inj, hψ_res_inj, hψ_formula⟩ :=
    composeRecenteredAndSubmersion energy hpos hfin m s hms V τS a_div ha_div hrank pairing
      rings.polynomial rings.finiteHomogeneous rings.polynomial_mem_iff
      rings.finiteHomogeneous_le_polynomial NormedSpace.exp hExp
  exact ⟨pairing, ψ, hpair, hψ_inj, hψ_res_inj,
    isTranslatedEulerCoefficientMap_of_formula energy hpos rings.polynomial
      (fun f hf β => (rings.polynomial_mem_iff f).1 hf β) pairing
      (fun v => τS (x_idx v)) (fun j => τS (d_idx j)) a_div
      (fun j => (congrArg (fun c : B => c.coeff 0)
        (MvPowerSeries.coeff_zero_eq_constantCoeff_apply _).symm).trans (ha_div j))
      ψ hψ_formula⟩

end HodgeAtoms
