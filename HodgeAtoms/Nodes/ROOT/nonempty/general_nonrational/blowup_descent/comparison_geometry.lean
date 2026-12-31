module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup

import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.center_dimensions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_identification.normal_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_not_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.center_laurent_operators_presented.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_interior_dual_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_interior_dual_weights.degeneration_ample_sheaves
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import TauCeti.CategoryTheory.Monoidal.Grp.Over
public import TauCeti.Topology.Separation.Sigma

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

local notation "Acoef[" X "," I "," r "," hr "," hc "," g "," ω "," l "," hl "," lt "," hlt "," d "]" =>
  (blowupCoefficientRings (K := ℂ) ℂ (X).over I r hr hc
    (standardProjectiveLineScalingAction Base) g ω l hl lt hlt d).2.2.2.1

local notation "Blowup[" X "," I "," r "," hr "," hc "]" => smoothCenterBlowupVariety X I r hr hc

-- The family consists of the blowup, the base, and the center, in that order.
local notation "Varieties[" X "," Z "," I "," r "," hr "," hc "]" =>
  (fun w : Fin 3 => if w = 0 then Blowup[X,I,r,hr,hc] else if w = 1 then X else Z)

local notation "BettiQ[" W "]" =>
  (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint (W).over)) n)


/-- The diagonal matrix that is `1` at indices in a subset `S` and `0` elsewhere (its nonzero
entries have equal row and column indices, so it preserves every degree function on the
labels) gives the linear substitution of bulk coordinates that sends the coordinate at a
label of an index outside `S` to zero and fixes every other bulk coordinate. -/
theorem bulkLinearSubstitution_diagonal_of_subset {T : Type*} [AddCommMonoid T] [Module ℂ T]
    {L : ℕ} (b : {k : ℕ // 0 < k} → T) (j : Fin (L + 1) → {k : ℕ // 0 < k})
    (hj : Function.Injective j) (S : Finset (Fin (L + 1))) :
    bulkLinearSubstitution b j
        (Matrix.of fun β α => if β ∈ S ∧ β = α then (1 : ℂ) else 0)
      = fun k => if ∃ α ∉ S, j α = k then 0 else b k := by
  funext k
  by_cases hk : ∃ idx, j idx = k
  · obtain ⟨idx, rfl⟩ := hk
    rw [bulkLinearSubstitution_apply_of_mem b j _ hj idx]
    by_cases hidx : idx ∈ S
    · have hne : ¬ ∃ α ∉ S, j α = j idx := by
        rintro ⟨α, hα, hja⟩
        have hαidx : α = idx := hj hja
        subst hαidx
        exact hα hidx
      rw [Finset.sum_eq_single idx]
      · simp [hidx, hne]
      · intro β _ hβ
        simp [show idx ≠ β from fun h => hβ h.symm]
      · simp
    · have hex : ∃ α ∉ S, j α = j idx := ⟨idx, hidx, rfl⟩
      rw [if_pos hex]
      apply Finset.sum_eq_zero
      intro β _
      simp [hidx]
  · rw [bulkLinearSubstitution_apply_of_not_mem b j _ k hk]
    have hne : ¬ ∃ α ∉ S, j α = k := by
      rintro ⟨α, -, hα⟩
      exact hk ⟨α, hα⟩
    rw [if_neg hne]

set_option cleanup.letToHave false in
/-- The actual geometric and graded coefficient data used to apply Iritani's theorem. The
topology, coordinates and coefficient operators presenting the center extension on the
constructed completed coefficient algebra are those supplied by
`HodgeAtoms.centerLaurentOperators_exists`, and the bulk-free substitution is the one
supplied by `HodgeAtoms.isBulkFreeSubstitution_linear_exists` for the diagonal
degree-preserving matrix of `bulkLinearSubstitution_diagonal_of_subset`: continuous, fixing
the coefficient elements and every element killed by all bulk derivatives. -/
@[blueprint "blowup_euler_comparison_geometry"]
theorem withBlowupEulerComparisonGeometry
    (Y Z : SmoothProjectiveComplexVariety)
    [ConnectedSpace Y.scheme] [ConnectedSpace Z.scheme]
    (I : Y.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ Y.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))

    (A : ∀ w, InvertibleSheaf (Varieties[Y,Z,I,r,hr,hcodim] w).scheme)
    (hA : ∀ w, IsAmple (Varieties[Y,Z,I,r,hr,hcodim] w).scheme (A w))
    (L : Fin 3 → ℕ) (φQ : ∀ w, Module.Basis (Fin (L w + 1)) ℚ BettiQ[Varieties[Y,Z,I,r,hr,hcodim] w])
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ Y.over.hom))
    (n : ℕ) (hn : SmoothOfRelativeDimension n Y.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom)) (hrn : r ≤ n)
    (eQ : ∀ w, Fin (L w + 1) → ℕ)
    (hQ : ∀ w i, ∃ a, φQ w i = DirectSum.of _ (eQ w i) a)
    (hunitQ : ∀ w, φQ w 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint (Varieties[Y,Z,I,r,hr,hcodim] w).over))))
    (db : {a : ℕ // 0 < a} → ℕ)
    (jQ : ∀ w, Fin (L w + 1) → {a : ℕ // 0 < a})
    (hjQ : ∀ w, StrictMono (jQ w))
    (hjdeg : ∀ w i, db (jQ w i) = eQ w i)
    (sourceHodge : Finset (Fin (L 0 + 1)))
    {P : Prop}
    (consume :
      ∀ (gKir : degenerationGeometry Y.over I
            ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
        (hKir : DegenerationHyperplaneClasses gKir)
      (g : degenerationGeometry Y.over I)
        (hg : g = masterDegenerationGeometryStandard gKir)
        (ω : AmpleRealDivisorClass DeformationCenter[Y.over,I].blowUp)
        (NZ : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
        (hNZ : Nonempty (NZ.1.obj ≅ SheafOfModules.dual
          (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
        (ℓY : ((oneCycleGroup Y.over.left ⧸
          (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
            (Fin 3 → ℤ)) →+ ℝ)
        (hℓY : ∀ x ∈ (equivariantCurveLattice ℂ Y.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓY x)
        (hiY : ℓY ∈ @interior _
          (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
          {f | ∀ c : (equivariantCurveLattice ℂ Y.over I r hr hcodim
            (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
        (ℓYt : ((oneCycleGroup Y.over.left ⧸
          (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
            (Fin 3 → ℤ)) →+ ℝ)
        (hℓYt : ∀ x ∈ (equivariantCurveLattice ℂ Y.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓYt x)
        (hiYt : ℓYt ∈ @interior _
          (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
          {f | ∀ c : (equivariantCurveLattice ℂ Y.over I r hr hcodim
            (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
      (grading : ℤ × ZMod 2 → Submodule ℂ Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]) [GradedRing grading]
        [SupercommutativeAlgebra Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] grading]
        (𝒜 : ZMod 2 → Submodule ℂ Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]) [GradedAlgebra 𝒜]
        (F : ℕ → Ideal Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
      (τA : TopologicalSpace Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]) (z a : Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
        (Q : (equivariantCurveLattice ℂ Y.over I r hr hcodim
            (standardProjectiveLineScalingAction Base) g).2.1.1 → Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
        (b : {i : ℕ // 0 < i} → Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
        (hpres : CenterLaurentOperatorsPresented Y Z I eZ r hr hcodim
            (standardProjectiveLineScalingAction Base) g ω NZ hNZ (A 2) (hA 2)
            (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) db (jQ 2) (hjQ 2).injective (hjdeg 2)
            ℓY hℓY ℓYt hℓYt τA z a Q b)
        (ops : @LaurentConeBulkOperators Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] _ _ τA _ _ db z a Q b)
        (hb : ∀ i, b i ∈ grading (2 - (db i : ℤ), (db i : ZMod 2)))
      (hstruct : IsActualConeBulkStructure
          (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
            (standardProjectiveLineScalingAction Base) g ω db).2.2.2
          ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
            (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
              (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)))
          grading 𝒜 F)
        (σ₀ : Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] →ₐ[ℂ]
          Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
        (hσ : @IsBulkFreeSubstitution Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
          _ _ τA _ _ db z a Q b ops σ₀ (fun k => if ∃ α ∉ sourceHodge, jQ 0 α = k then 0 else b k))
        (hσcont : @Continuous _ _ τA τA σ₀)
        (hσcoef : σ₀ z = z ∧ σ₀ a = a ∧ ∀ c, σ₀ (Q c) = Q c)
        (hσker : ∀ x : Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db],
          (∀ k, ops.bulkDerivative k x = 0) → σ₀ x = x)
        (N : ℕ) (hN : 0 < N) (hdiv : (if Even r then r - 1 else 2 * (r - 1)) ∣ N)
        (hdivRam : ramificationIndex (r : ℤ) (by exact_mod_cast hr) ∣ N),
        P) : P := by
  classical
  let eZscheme : Z.scheme ≅ I.subscheme := asIso eZ.hom.left
  let eZhomeo : Z.scheme ≃ₜ I.subscheme := eZscheme.schemeIsoToHomeo
  letI : ConnectedSpace I.subscheme := (eZhomeo.connectedSpace_iff).mp inferInstance
  obtain ⟨gKir, ⟨hKir⟩⟩ :=
    exceptionalHyperplaneClasses Y.over
      (show «def.projective_variety» Y.over.left Y.over.hom from ⟨inferInstance, inferInstance⟩)
      I r hr hcodim
  let g : degenerationGeometry Y.over I := masterDegenerationGeometryStandard gKir
  have hg : g = masterDegenerationGeometryStandard gKir := rfl
  obtain ⟨H, hH⟩ :=
    (BlowupCoefficientRings.degenerationAmpleSheaves_exists
      (K := ℂ) Y.over (masterBlowupCentre Y.over I)).2
  let ω : AmpleRealDivisorClass (masterBlowupCentre Y.over I).blowUp :=
    ⟨1, Nat.one_pos, fun _ => H, fun _ => hH, fun _ => 1, fun _ => one_pos⟩
  obtain ⟨ℓY, hℓY, hiY, ℓYt, hℓYt, hiYt⟩ :=
    BlowupCoefficientRings.blowupInteriorDualWeights_exists ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g
  letI : SmoothOfRelativeDimension n Y.over.hom := hn
  letI : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom) := hnZ
  obtain ⟨hYdim, hIdim, -⟩ :=
    smooth_center_pure_dimensions_and_codimension Y.over.hom n r I hrn
  have hZdim : TauCeti.IsPureDimensional (n - r) Z.scheme :=
    (eZhomeo.isPureDimensional_iff).mpr hIdim
  have hiComp : (eZ.hom.left ≫ I.subschemeι) ≫ Y.over.hom = Z.over.hom := by
    simpa only [Category.assoc, CategoryTheory.Over.mk_hom] using CategoryTheory.Over.w eZ.hom
  obtain ⟨-, -, -, -, hD, qD, hqDfree, hqDidx, -⟩ :=
    normal_rank Y.scheme Z.scheme (eZ.hom.left ≫ I.subschemeι) (n - r) r
      Y.over.hom Z.over.hom hiComp hr hYdim hZdim
  let D : FiniteLocallyFreeSheaf Z.scheme :=
    ⟨SheafOfModules.dual (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj, hD⟩
  have hDrank : ∀ x : Z.scheme,
      FiniteLocallyFreeSheaf.rank D x = r := by
    intro x
    obtain ⟨j, hj⟩ := ((Opens.coversTop_iff _ _).1 qD.coversTop).exists_mem x
    have hπ : IsIso (qD.generators j).π := hqDfree.isIso j
    obtain ⟨e⟩ := hqDidx j
    have hcard : Nat.card (qD.generators j).I = r := by
      rw [Nat.card_congr e, Nat.card_fin]
    refine Eq.trans ?_ hcard
    letI : IsIso (qD.generators j).π := hπ
    exact FiniteLocallyFreeSheaf.rank_apply_eq_natCard
      (E := D) (hx := hj) (σ := qD.generators j)
  let NZ : FiniteLocallyFreeSheaf.FixedRank Z.scheme r :=
    ⟨D, (FiniteLocallyFreeSheaf.isConstantRank_iff D r).mpr hDrank⟩
  have hNZ : Nonempty (NZ.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj) :=
    ⟨Iso.refl _⟩
  let d : ℕ := if Even r then r - 1 else 2 * (r - 1)
  let e : ℕ := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  have hd : 0 < d := by
    dsimp [d]
    split <;> omega
  have he : 0 < e := by
    exact ramificationIndex_pos (r : ℤ) (by exact_mod_cast hr)
  have hN : 0 < d * e := Nat.mul_pos hd he
  have hdiv : d ∣ d * e := dvd_mul_right d e
  have hdivRam : e ∣ d * e := dvd_mul_left e d
  obtain ⟨⟨τA, z, a, Q, b, ops⟩, hpres⟩ :=
    centerLaurentOperators_exists Y Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω NZ hNZ
      (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2)
      db (jQ 2) (hjQ 2).injective (hjdeg 2)
      ℓY hℓY ℓYt hℓYt
  letI : TopologicalSpace
    Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] := τA
  let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db
  let eAlg :
      Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] ≃ₐ[ℂ]
        coneBulkCompletedAlgebra tc.2.2.2 :=
    (fun {A B : AlgCat ℂ} (i : A ≅ B) =>
      (i.toAlgEquiv : A ≃ₐ[ℂ] B))
      (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω
        ℓY hℓY ℓYt hℓYt db))
  obtain ⟨st, _hFtwo, hactual, hbraw⟩ :=
    BlowupCoefficientRings.actualConeBulkSuperGrading_exists tc.2.2.2 eAlg
  letI : GradedRing st.1 := st.2.1
  letI : SupercommutativeAlgebra
    Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] st.1 := st.2.2.1
  letI : GradedAlgebra st.2.2.2.1 := st.2.2.2.2.1
  have hcoord := centerLaurentPresentedBulkCoordinate_eq
    Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY ℓYt hℓYt db
    (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2)
    (jQ 2) (hjQ 2).injective (hjdeg 2) τA z a Q b hpres
  have hb : ∀ i, b i ∈ st.1 (2 - (db i : ℤ), (db i : ZMod 2)) := by
    intro i
    apply hbraw i (b i)
    simpa only [tc, eAlg,
      BlowupCoefficientRings.ConeBulkCompletionData.quotientData] using hcoord i
  have hstruct : IsActualConeBulkStructure
      (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      ((fun {A B : AlgCat ℂ} (i : A ≅ B) =>
        (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω
          ℓY hℓY ℓYt hℓYt db)))
      st.1 st.2.2.2.1 st.2.2.2.2.2 := by
    simpa only [tc, eAlg] using hactual
  let M : Matrix (Fin (L 0 + 1)) (Fin (L 0 + 1)) ℂ :=
    Matrix.of fun β α =>
      if β ∈ sourceHodge ∧ β = α then (1 : ℂ) else 0
  have hM : ∀ β α, M β α ≠ 0 →
      db (jQ 0 β) = db (jQ 0 α) := by
    intro β α hβα
    by_cases h : β ∈ sourceHodge ∧ β = α
    · rw [h.2]
    · exact (hβα (by simp [M, h])).elim
  obtain ⟨σ₀, hσ⟩ :=
    isBulkFreeSubstitution_linear_exists ops (jQ 0)
      (hjQ 0).injective M hM
  have himage : bulkLinearSubstitution b (jQ 0) M =
      (fun k => if ∃ α ∉ sourceHodge, jQ 0 α = k then 0 else b k) := by
    simpa only [M] using
      (bulkLinearSubstitution_diagonal_of_subset b (jQ 0)
        (hjQ 0).injective sourceHodge)
  rw [himage] at hσ
  have hσcont : @Continuous _ _ τA τA σ₀ := hσ.1.1
  have hσcoef : σ₀ z = z ∧ σ₀ a = a ∧ ∀ c, σ₀ (Q c) = Q c :=
    ⟨hσ.1.2.1, hσ.1.2.2.1, hσ.1.2.2.2.1⟩
  have hσker : ∀ x :
      Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db],
      (∀ k, ops.bulkDerivative k x = 0) → σ₀ x = x :=
    hσ.2
  exact consume gKir hKir g hg ω NZ hNZ
    ℓY hℓY hiY ℓYt hℓYt hiYt
    st.1 st.2.2.2.1 st.2.2.2.2.2
    τA z a Q b hpres ops hb hstruct
    σ₀ hσ hσcont hσcoef hσker
    (d * e) hN (by simpa only [d] using hdiv)
    (by simpa only [d, e] using hdivRam)

end

end HodgeAtoms
