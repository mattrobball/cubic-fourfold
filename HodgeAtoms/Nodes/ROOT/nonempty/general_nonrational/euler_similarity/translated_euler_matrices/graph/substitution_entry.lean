module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.ambient_matrix_chosen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.pair_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.euler_entry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.filtered_pair.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
  (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
  (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
    (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
  (ℓX : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓX x)
  (hiX : ℓX ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
  (ℓXt : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
  (hiXt : ℓXt ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

set_option cleanup.letToHave false in
/-- An admissible substitution transports Euler entries through the graph
when the curve monomials and parameter coordinates have the prescribed images. -/
theorem novikovGraph_substitutionEntry
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    (W : SmoothProjectiveComplexVariety)
    (AW : TauCeti.AlgebraicGeometry.InvertibleSheaf W.scheme)
    (hAW : IsAmple W.scheme AW) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces W).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree W p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients W.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of W.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of W.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (φQ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint W.over)) n))
    (eQ : Fin (L + 1) → ℕ)
    (hQ : ∀ i, ∃ a, φQ i = DirectSum.of _ (eQ i) a)
    (hunitQ : φQ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint W.over))))
    (ret : Fin (s + 1) ↪ Fin (L + 1))
    (hret0 : ret 0 = 0)
    (hretDeg : ∀ i, eQ (ret i) = deg i)
    (hretPhi : ∀ i, (quantumPoincareBasis W φQ).1 (ret i) =
      complexPointULiftToBetti W.over (φ i).val)
    {Fc : actualZBulkSeriesRing W AW hAW L φQ eQ hQ hunitQ →+* 𝔸}
    {hFc : IsLaurentCoefficientMap X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      W AW hAW L φQ eQ hQ hunitQ Fc}
    (p : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F hFc)
    (pairing : Fin m → ↥(effectiveNumericalCurveClasses W.structureMap) →+ ℂ)
    (hPairing :
    let divIdx (i : Fin m) : Fin (s + 1) := ⟨i.val + 1, Nat.succ_lt_succ (i.isLt.trans_le hms)⟩
    let T := TopCat.of (ComplexPoint W.over)
    let divisor (i : Fin m) := rationalToComplexCohomology T 2
      ((cochainModelComparison ℚ T 2).hom
        ((φQ (ret (divIdx i))) 2))
    let cycle : oneCycleGroup W.scheme →+ Singular.Homology ℚ T 2 :=
      let chow := (cycleClass (X := W.scheme) (k := 1)).comp
        (AddSubgroup.inclusion (show oneCycleGroup W.scheme ≤ cyclesOfDimension W.scheme 1
          from fun _ h => mem_cyclesOfDimension_iff.mpr
            (fun x hx => mem_pointsOfDimension.mpr ⟨1, h x hx, rfl⟩)))
      letI : LocallyOfFiniteType (W.over.left ↘ Base) :=
        show LocallyOfFiniteType W.structureMap from inferInstance
      letI : IsLocallyNoetherian W.over.left :=
        LocallyOfFiniteType.isLocallyNoetherian W.over.hom
      (projectiveCycleClass W.over 1).toAddMonoidHom.comp
        ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp chow)
    (∀ i (β : ↥(effectiveNumericalCurveClasses W.structureMap)) (u : oneCycleGroup W.scheme),
        QuotientAddGroup.mk u = β.1 →
          pairing i β = mixedKroneckerPairing ℂ T 2 (divisor i) (cycle u)))
    {MY : Type} [AddCommMonoid MY] (energy : MY →+ ℝ)
    (hpos : ∀ β : MY, β ≠ 0 → 0 < energy β)
    {σ : Type}
    (G : Subalgebra ℂ
      (𝔸 × MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)))
    (hK : ∀ (I : σ →₀ ℕ) (β : MY), ∃ m₀ : ℕ, ∀ x s, (x, s) ∈ G → x ∈ F m₀ →
        (MvPowerSeries.coeff I s).coeff β = 0)
    (hL : ∀ x s, (∀ (m : ℕ) (I : σ →₀ ℕ) (β : MY), ∃ x' s', (x', s') ∈ G ∧ x - x' ∈ F m ∧
        (MvPowerSeries.coeff I s').coeff β = (MvPowerSeries.coeff I s).coeff β) →
      (x, s) ∈ G)
    (push : ↥(effectiveNumericalCurveClasses W.structureMap) →+ MY)
    (exponent : ↥(effectiveNumericalCurveClasses W.structureMap) →+ ℤ)
    (cy : Fin m → ℂ)
    (tt : Fin (s + 1) → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (ψ : let d := TopologicalSpace.dim W.scheme
      letI : IsProper (W.over.left ↘ Spec (.of ℂ)) := by
        change IsProper W.structureMap
        exact IsProjective.isProper (f := W.structureMap)
      letI : SmoothOfRelativeDimension d (W.over.left ↘ Spec (.of ℂ)) := by
        change SmoothOfRelativeDimension d W.structureMap
        infer_instance
      (coefficientRings (F := ℂ) W.over.left d AW hAW ℂ m s hms
        (fun i => (hdeg i.1 i.2).choose) (fun i => (hdeg i.1 i.2).choose_spec.1)).finiteHomogeneous
      →+* MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (hCoeff : let d := TopologicalSpace.dim W.scheme
      letI : IsProper (W.over.left ↘ Spec (.of ℂ)) := by
        change IsProper W.structureMap
        exact IsProjective.isProper (f := W.structureMap)
      letI : SmoothOfRelativeDimension d (W.over.left ↘ Spec (.of ℂ)) := by
        change SmoothOfRelativeDimension d W.structureMap
        infer_instance
      IsTranslatedEulerCoefficientMap (energyOnEffectiveNumericalClasses W.structureMap AW) energy
        (coefficientRings (F := ℂ) W.over.left d AW hAW ℂ m s hms
          (fun i => (hdeg i.1 i.2).choose) (fun i => (hdeg i.1 i.2).choose_spec.1)).finiteHomogeneous
        push exponent pairing (tt ∘ (fun i : Option {i : Fin (s + 1) // m < i.val} => Option.elim' 0 Subtype.val i)) (tt ∘ (fun j : Fin m => ⟨j.val + 1, Nat.succ_lt_succ (j.isLt.trans_le hms)⟩)) cy ψ)
    (hu1 : ∀ i : Fin (s + 1), (p.1.1 (ret i), tt i) ∈ G)
    (hu2 : ∀ l : Fin (L + 1), l ∉ Set.range ret → (p.1.1 l, 0) ∈ G)
    (hq : ∀ δ : ↥(effectiveNumericalCurveClasses W.structureMap),
        (Fc (actualZBulkCurveMonomial W AW hAW L φQ eQ hQ hunitQ δ),
          MvPowerSeries.C (TauCeti.NovikovSeries.single (push δ)
            (HahnSeries.single (exponent δ) 1))) ∈ G) :
    let e := (quantumPoincareBasis W φQ).1
    let c₁ := DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) n)
      2 (complexifiedTangentChernClass W)
    let M := translatedEulerAmbientMatrixChosen W AW hAW s m hms φ deg hφ hunit hdeg2 hdeg L φQ eQ hQ
    ∀ l j, ((e.baseChange 𝔸).repr
      (p.1.2 (TensorProduct.comm ℂ _ 𝔸 (pullbackEulerField 𝔸 c₁ e eQ p.1.1)) ((1 : 𝔸) ⊗ₜ[ℂ] e j)) l,
        ψ (M l j)) ∈ G := by
    let : IsLocallyNoetherian W.over.left := inferInstanceAs (IsLocallyNoetherian W.scheme)
    let : LocallyOfFiniteType (W.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType W.structureMap)
    let : SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left) W.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left) W.over.hom)
    let : T2Space (ComplexPoint W.over) :=
      ComplexPoint.t2Space_of_pair_mem_affineOpen W.over (fun z w =>
        ProjectiveSpace.Presentation.pair_mem_affineOpen
          (Classical.choice
            (AlgebraicGeometry.IsProjective.nonempty_presentation (f := W.over.hom))) z w)
    let : SecondCountableTopology (ComplexPoint W.over) :=
      ComplexPoint.secondCountableTopology W.over
    obtain ⟨P, dec, extPair, h, v, u', expV, cEval, pair, cY, red, hfil, hpair, hc, hred⟩ :=
      ParameterSubstitutionData.filtered_values_with_pair X Z I eZ r hr hcodim g ω N hN
        ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F p
    refine novikovGraph_eulerEntry W AW hAW s m hms φ deg hφ hunit hdeg2 hdeg L φQ eQ hQ hunitQ
      ret hret0 hretDeg hretPhi 𝔸 grading 𝒜 F P dec extPair pair cY red p.1.1 h v u' expV cEval
      p.1.2 hfil pairing ?_ hred energy hpos G hK hL push exponent cy tt ψ hCoeff hu1 hu2 ?_
    · intro l j c hl
      obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd c).1
      refine (hpair l c).trans (Eq.trans ?_ (hPairing j (Multiplicative.toAdd c) a ha).symm)
      rw [hl, ← ha]
      exact admissibleDivisorPairing_eq_mixed W.over (TopologicalSpace.dim W.over.left)
        ((cochainModelComparison ℚ (TopCat.of (ComplexPoint W.over)) 2).hom
          ((φQ (ret ⟨j.val + 1, Nat.succ_lt_succ (j.isLt.trans_le hms)⟩)) 2)) a
    · intro δ
      rw [hc]
      exact hq δ

end
end HodgeAtoms
