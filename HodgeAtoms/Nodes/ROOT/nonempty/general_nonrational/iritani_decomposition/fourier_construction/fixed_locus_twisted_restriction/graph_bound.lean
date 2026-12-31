module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.center_normal_chern_class

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.negative_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixedEulerJTerm_finite_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_moments
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJFixedExpansionStages.stage_zero_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.jump_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restrict_coordinates
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_lower_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.selected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.labelled_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.labelled_term.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graph_bound_shape
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.psi_bound
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

open Finset
open scoped Classical
/-- Uniform finite support for the formal ordered terms at a fixed degree and arity. The branch table can be arbitrary. -/
theorem bigJFixed_graph_bound :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
      ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F))
        (deg : ν → ℕ), (∀ j, φ j ∈ DirectSum.summand ℂ (cohomologyPart F) (deg j)) →
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
        let H := CohomologyRing F
        ∀ (heq : ∀ (t : ℂˣ) (q : ComplexPoint F.over),
            Point.continuousMap i (t • q) = t • Point.continuousMap i q)
          {N : ℕ},
        let M := BorelCohomologyRing (ComplexPoint Y.over) ℂ
        letI : Module (Polynomial ℂ) M := Module.compHom M (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
        ∀ (b : Module.Basis (Fin N) (Polynomial ℂ) M) (δ : Fin N → ℕ) (bd : Fin N → M),
        (∀ i k, k ≠ δ i → (b i) k = 0) →
        (∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
          (if i = j then 1 else 0)) →
        let Γ := effectiveNumericalCurveClasses Y.over.hom
        ∀ (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ),
        let E := borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
        let emb := numericalInclusionPushforward (Z := F) (Y := Y) i.left (Over.w i)
        ∀ j : ℕ,
        let res := fun x : M => E.symm (borelCohomologyRingPullback (R := ℂ)
          (Point.continuousMap i) heq x)
        ∀ (c : Fin N → Polynomial ℂ) (m₀ : ℕ) (d₀ : Γ),
        let Centre := effectiveNumericalCurveClasses F.over.hom
        let coord := fun (x : M) (r : ν) => TensorProduct.rid ℂ (LaurentPolynomial ℂ)
          ((φ.coord r).lTensor (LaurentPolynomial ℂ)
            (TauCeti.toLaurentTensor ℂ (CohomologyRing F) (res x)))
        let summand := bigJFixed_labelledTerm (Γ := ↥Γ) (Centre := ↥Centre) (ν := ν) (N := N) emb δ
          (fun l => coord (b l)) (fun l => coord (bd l)) (coord (∑ l, c l • b l)) D
          (fun s d u => eulerNormalizationTwistedCorrelator F hw V s d (fun i => φ (u i)))
          m₀ d₀ j
        ∃ L : Finset (Σ s : ℕ, Centre × (Fin s → ℕ) × (Fin m₀ → Fin s) × (Fin s → Γ)),
          (∀ w k graph, graph ∉ L → summand w k graph = 0) := by
  refine fun Y _ F i _ _ Wt hw V _ ν _ _ φ deg _ heq N b δ bd _ _ D j c m₀ d₀ => ?_
  dsimp only
  have hZfin := bigJFixed_graph_shape_finite Y F i m₀ d₀
  set Zset : Set (Σ s : ℕ, effectiveNumericalCurveClasses F.structureMap ×
      (Fin m₀ → Fin s) × (Fin s → effectiveNumericalCurveClasses Y.structureMap)) :=
    {g | numericalInclusionPushforward i.left (Over.w i) g.2.1 +
        ∑ k, g.2.2.2 k = d₀ ∧ ∀ k, g.2.2.2 k = 0 → ∃ a, g.2.2.1 a = k} with hZdef
  set Bnd : (Σ s : ℕ, effectiveNumericalCurveClasses F.structureMap ×
      (Fin m₀ → Fin s) × (Fin s → effectiveNumericalCurveClasses Y.structureMap)) → ℕ :=
    fun g => ∑ β ∈ (representedStableMapHomologyClasses_finite F g.2.1).toFinset,
      (Stack.gwVirtualDimension F (g.1 + 1) β).toNat with hBnddef
  set Cset : Set (Σ s : ℕ, effectiveNumericalCurveClasses F.over.hom ×
      (Fin s → ℕ) × (Fin m₀ → Fin s) ×
      (Fin s → effectiveNumericalCurveClasses Y.over.hom)) :=
    {graph | (⟨graph.1, graph.2.1, graph.2.2.2.1, graph.2.2.2.2⟩ :
        Σ s : ℕ, effectiveNumericalCurveClasses F.structureMap × (Fin m₀ → Fin s) ×
          (Fin s → effectiveNumericalCurveClasses Y.structureMap)) ∈ Zset ∧
      ∀ i, graph.2.2.1 i ≤ Bnd ⟨graph.1, graph.2.1, graph.2.2.2.1, graph.2.2.2.2⟩} with hCdef
  have hCfin : Cset.Finite := by
    refine Set.Finite.subset
      (s := ⋃ g ∈ Zset, (fun t : Fin g.1 → ℕ =>
        (⟨g.1, g.2.1, t, g.2.2.1, g.2.2.2⟩ :
          Σ s : ℕ, effectiveNumericalCurveClasses F.over.hom × (Fin s → ℕ) ×
            (Fin m₀ → Fin s) × (Fin s → effectiveNumericalCurveClasses Y.over.hom))) ''
        {t | ∀ i, t i ≤ Bnd g}) ?_ ?_
    · refine Set.Finite.biUnion hZfin ?_
      intro g _
      exact Set.Finite.image _
        (Set.Finite.pi' (t := fun _ => Set.Iic (Bnd g)) (fun _ => Set.finite_Iic (Bnd g)))
    · intro graph hgraph
      obtain ⟨s, e, t, σ, d⟩ := graph
      rw [hCdef] at hgraph
      obtain ⟨hshape, ht⟩ := hgraph
      exact Set.mem_biUnion hshape ⟨t, ht, rfl⟩
  refine ⟨hCfin.toFinset, fun w k graph hgraph => ?_⟩
  by_contra hne
  obtain ⟨s, e, t, σ, d⟩ := graph
  obtain ⟨hdeg_eq, hzero, u, hcorr⟩ :=
    bigJFixed_labelledTerm_spec _ _ _ _ _ _ _ _ _ _ _ _ _ hne
  dsimp only at hcorr
  have hcorr_bound : (∑ i, ((Fin.snoc (α := fun _ => ℕ) t j) i : ℤ)) ≤
      ((∑ β ∈ (representedStableMapHomologyClasses_finite F e).toFinset,
        (Stack.gwVirtualDimension F (s + 1) β).toNat : ℕ) : ℤ) := by
    by_contra hgt
    push Not at hgt
    exact hcorr (eulerNormalizationTwistedCorrelator_eq_zero_of_sum_gt F hw V
      (s + 1) e (fun i => φ (u i)) (Fin.snoc t j) hgt)
  have ht_le : ∀ i, t i ≤ Bnd ⟨s, e, σ, d⟩ := by
    intro i
    rw [hBnddef]
    show t i ≤ ∑ β ∈ (representedStableMapHomologyClasses_finite F e).toFinset,
      (Stack.gwVirtualDimension F (s + 1) β).toNat
    have hsum_snoc : ∑ a, Fin.snoc t j a = (∑ a, t a) + j := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    have ht_single : t i ≤ ∑ a, t a :=
      Finset.single_le_sum (fun a _ => Nat.zero_le (t a)) (Finset.mem_univ i)
    have hbound_nat : (∑ a, t a) + j ≤
        ∑ β ∈ (representedStableMapHomologyClasses_finite F e).toFinset,
          (Stack.gwVirtualDimension F (s + 1) β).toNat := by
      have hcorr_bound' : (((∑ a, t a) + j : ℕ) : ℤ) ≤
          ((∑ β ∈ (representedStableMapHomologyClasses_finite F e).toFinset,
            (Stack.gwVirtualDimension F (s + 1) β).toNat : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_sum]
        have hsnoc_int : ∑ a, ((Fin.snoc (α := fun _ => ℕ) t j) a : ℤ) =
            (∑ a, (t a : ℤ)) + (j : ℤ) := by
          rw [Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
        rw [← hsnoc_int]
        exact hcorr_bound
      exact_mod_cast hcorr_bound'
    omega
  have hshape : (⟨s, e, σ, d⟩ :
      Σ s : ℕ, effectiveNumericalCurveClasses F.structureMap × (Fin m₀ → Fin s) ×
        (Fin s → effectiveNumericalCurveClasses Y.structureMap)) ∈ Zset :=
    ⟨hdeg_eq, hzero⟩
  have hCmem : (⟨s, e, t, σ, d⟩ :
      Σ s : ℕ, effectiveNumericalCurveClasses F.over.hom × (Fin s → ℕ) ×
        (Fin m₀ → Fin s) × (Fin s → effectiveNumericalCurveClasses Y.over.hom)) ∈
      Cset := ⟨hshape, ht_le⟩
  exact hgraph (hCfin.mem_toFinset.mpr hCmem)

end HodgeAtoms
