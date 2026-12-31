module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.parameter_laurent_support
public import Hironaka.Algebra.Local.PowerSeriesRegular
public import Mathlib.RingTheory.PowerSeries.Ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.retained_bulk_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.laurent_z_zero_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.novikov_images_of_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.independent_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.blowup_target_completion_wt_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.divisor_zero_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.degree_two_ambient


public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators
open scoped MvPowerSeries.WithPiTopology

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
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
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] coneBulkCoefficient coneBulkZeroRestriction
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

variable (Y Z : SmoothProjectiveComplexVariety)
  (I : Y.scheme.IdealSheafData)
  [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ Y.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ Y.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry Y.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[Y.over,I].blowUp)
  (Nvec : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
  (hNvec : Nonempty (Nvec.1.obj ≅ SheafOfModules.dual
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
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1

local notation "Ỹ" => smoothCenterBlowupVariety Y I r hr hcodim

set_option cleanup.letToHave false in
/-- The actual base pullback `ψ_Y : C_Y → S` induced by a Hodge-fixed Iritani decomposition
`D = (τ, ς_0, …, ς_{r-2}, Ψ)` on the blowup `Ỹ = Bl_Z Y` is a well-defined injective ring
homomorphism, and in particular its restriction to `R_Y` is injective.

Here `K = ℂ((𝔮^{-1/N}))` (`LaurentSeries ℂ`) with `𝔰 ∣ N`, `B = K[[M_Y]]` is the ample-energy
Novikov ring of `Y`, and `S = B[[t̃_H]]` has variables indexed by the chosen rational Hodge basis
of `A_Ỹ`. Each coordinate `τ^i(t̃_H) ∈ S` is the Novikov image (`IsNovikovImage`, `z ↦ 0`,
`a ↦ T^{N/𝔰}`, restricted to Hodge classes) of `σ₀ (τ^i)`, and `ψ_Y` sends
`∑_β Q^β p_β(x)` to `∑_β Q^β p_β(τ^0(t̃_H), τ^{m+1}(t̃_H), …, τ^s(t̃_H)) exp(∑_{j=1}^m τ^j(t̃_H)(φ_j · β))`,
where the same normalized base coordinates have Laurent exponents divisible by `N` at every
curve and bulk monomial. The divisor pairings are characterized by evaluation on the cycle class of every
one-cycle representative. The exponential of the positive part uses the Novikov and bulk topologies. -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective"]
theorem baseMapInjective
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    (gKir : degenerationGeometry Y.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hg : g = masterDegenerationGeometryStandard gKir)
    (AY : InvertibleSheaf Y.scheme) (hAY : IsAmple Y.scheme AY)
    (AYt : InvertibleSheaf (Ỹ).scheme) (hAYt : IsAmple (Ỹ).scheme AYt)
    (LY : ℕ) (φY : Module.Basis (Fin (LY + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (eY : Fin (LY + 1) → ℕ) (hφY : ∀ i, ∃ a, φY i = DirectSum.of _ (eY i) a)
    (hunitY : φY 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (jY : Fin (LY + 1) → {a : ℕ // 0 < a}) (hjY : Function.Injective jY)
    (hdegreeY : ∀ i, db (jY i) = eY i)
    (LYt : ℕ) (φYt : Module.Basis (Fin (LYt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (Ỹ).over)) n)))
    (eYt : Fin (LYt + 1) → ℕ) (hφYt : ∀ i, ∃ a, φYt i = DirectSum.of _ (eYt i) a)
    (hunitYt : φYt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (Ỹ).over))))
    (jYt : Fin (LYt + 1) → {a : ℕ // 0 < a}) (hjYt : Function.Injective jYt)
    (hdegreeYt : ∀ i, db (jYt i) = eYt i)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (τA : TopologicalSpace 𝔸) (z a : 𝔸)
    (Q : (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 → 𝔸)
    (b : {k : ℕ // 0 < k} → 𝔸)
    (hpres : CenterLaurentOperatorsPresented Y Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω Nvec hNvec AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ hdZ ℓY hℓY ℓYt hℓYt τA z a Q b)
    (ops : @LaurentConeBulkOperators 𝔸 _ _ τA _ _ db z a Q b)
    (hb : ∀ k, b k ∈ grading (2 - (db k : ℤ), (db k : ZMod 2)))
    (n : ℕ) (hn : SmoothOfRelativeDimension n Y.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom)) (hrn : r ≤ n)
    (hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))))
      grading 𝒜 F)
    (D : IritaniDecompositionData Y Z I eZ r hr hcodim g ω Nvec hNvec ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct)
    (sYt : ParameterSubstitutionData Y Z I eZ r hr hcodim g ω Nvec hNvec
      ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F
      (IsLaurentCoefficientMap.ofBlowup AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
        LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt))
    (hsYt : sYt.1.1 = fun α => b (jYt α))
    (hConn : IritaniConnectionClause Y Z I eZ r hr hcodim g ω Nvec hNvec ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops hb sYt hg hstruct D)
    (hHom : IritaniHomogeneityClause Y Z I eZ r hr hcodim g ω Nvec hNvec ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D)
    (h5 : IritaniDegreeTwoClause Y Z I eZ r hr hcodim g ω Nvec hNvec ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D)
    (hInit : IritaniInitialClause Y Z I eZ r hr hcodim g ω Nvec hNvec ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D)
    (hJ : IritaniJacobianClause Y Z I eZ r hr hcodim g ω Nvec hNvec ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
      τA z a Q b hpres ops hg hstruct D)
    (hH : IritaniHodgeEquivariance Y Z I eZ r hr hcodim g ω Nvec hNvec ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
      τA z a Q b ops n hn hnZ hrn hg hstruct D)
    (hRam : IritaniParameterLaurentSupport r hr
      (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)))
      D.1.1.1 (fun j => (D.2.1 j).1.1))
    (SYt : Finset (Fin (LYt + 1))) (SY : Finset (Fin (LY + 1))) (SZ : Finset (Fin (LZ + 1)))
    (hSYt : IsHodgeAdaptedBasis Ỹ φYt SYt) (hSY : IsHodgeAdaptedBasis Y φY SY)
    (hSZ : IsHodgeAdaptedBasis Z φZ SZ)
    (σ₀ : 𝔸 →ₐ[ℂ] 𝔸)
    (hσ₀ : @IsBulkFreeSubstitution 𝔸 _ _ τA _ _ db z a Q b ops σ₀
      (fun k => if ∃ α ∉ SYt, jYt α = k then 0 else b k))
    (m s : ℕ) (hms : m ≤ s)
    (k : {i : Fin (s + 1) // m < i.val} → ℕ) (hk : ∀ i, 2 ≤ k i)
    (idxY : Fin (s + 1) ≃ SY)
    (hidxY0 : (idxY 0).1 = 0)
    (hidxYdiv : ∀ j : Fin m, eY (idxY ⟨j.1 + 1, by omega⟩).1 = 2)
    (hidxYhigh : ∀ i : {i : Fin (s + 1) // m < i.val}, eY (idxY i.1).1 = 2 * k i)
    (V : Type) [instV : Fintype V] (idxYt : V ≃ SYt)
    (N : ℕ) (hN : 0 < N)
    (hdiv : ramificationIndex (r : ℤ) (by exact_mod_cast hr) ∣ N) :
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
    letI := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let e : 𝔸 ≃ₐ[ℂ] coneBulkCompletedAlgebra tc.2.2.2 := (fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))
    let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
      fun q => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 q
    let 𝔰 := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let MY := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let energy := energyOnEffectiveNumericalClasses Y.structureMap AY
    let emb : MY →+ ((oneCycleGroup Y.over.left ⧸
      (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
        (Fin 3 → ℤ)) :=
      (AddMonoidHom.inl _ (Fin 3 → ℤ)).comp (effectiveNumericalCurveClasses Y.structureMap).subtype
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
    let divisor (j : Fin m) := rationalToComplexCohomology T 2
      ((cochainModelComparison ℚ T 2).hom
        (DirectSum.component ℚ ℕ (fun k => ↥(Singular.Cohomology ℚ T k)) 2
          (φY (idxY (d_idx j)).1)))
    let chow := (TauCeti.AlgebraicGeometry.Chow.cycleClass (X := Y.scheme) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup Y.scheme ≤
        TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Y.scheme 1 from fun _ hz =>
          TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff.mpr fun x hx =>
            TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr
              ⟨1, hz x hx, rfl⟩))
    let cl : oneCycleGroup Y.scheme →+ Singular.Homology ℚ T 2 :=
      (projectiveCycleClass Y.over 1).toAddMonoidHom.comp
      ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp chow)
    ∃ (heven : ∀ α : V, Even (db (jYt (idxYt α).1)))
      (τS : Fin (s + 1) → S) (a_div : Fin m → ℂ)
      (pairing : Fin m → MY →+ ℂ) (ψ : CY →+* S),
      (∀ (j : Fin m) (β : MY) (c : oneCycleGroup Y.scheme),
        QuotientAddGroup.mk c = β.1 →
          pairing j β = mixedKroneckerPairing ℂ T 2 (divisor j) (cl c)) ∧
      (∀ i : Fin (s + 1),
        IsNovikovImage tc.2.2.2 lc (N / 𝔰) emb energy
          (fun α => jYt (idxYt α).1) heven (e (σ₀ (D.1.1.1 (idxY i).1))) (τS i)) ∧
      (∀ (i : Fin (s + 1)) (J : V →₀ ℕ) (β : MY) (q : ℤ),
        ¬ (N : ℤ) ∣ q → ((MvPowerSeries.coeff J (τS i)).coeff β).coeff q = 0) ∧
      Function.Injective ψ ∧
      Function.Injective (ψ.comp (Subring.inclusion rings.finiteHomogeneous_le_polynomial)) ∧
      IsTranslatedEulerCoefficientMap energy energy rings.polynomial
        (AddMonoidHom.id MY) (0 : MY →+ ℤ) pairing
        (fun v => τS (x_idx v)) (fun j => τS (d_idx j)) a_div ψ := by
  rename_i hIntI hSmoothI hGr hSC hGrA
  intro tc e lc 𝔰 MY energy emb IY rings CY K B S x_idx d_idx T divisor chow cl
  classical
  let : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  let : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  let : TopologicalSpace 𝔸 := τA
  -- Step 1: Hodge-fixed decomposition
  have hHRD := @hodgeFixedDecomposition Y Z I hIntI hSmoothI eZ r hr hcodim g ω Nvec hNvec
    ℓY hℓY hiY ℓYt hℓYt hiYt db grading hGr hSC 𝒜 hGrA F gKir hKir hg AY hAY AYt hAYt
    LY φY eY hφY hunitY jY hjY hdegreeY LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops hb n hn hnZ hrn hstruct
    D hJ hH SYt SY SZ hSYt hSY hSZ σ₀ hσ₀
  have hfacts := @blowupTargetCompletion_wt_facts Y Z I hIntI hSmoothI eZ r hr hcodim g ω
    Nvec hNvec ℓY hℓY ℓYt hℓYt db AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres
  -- the cone of curve classes under its name in the statement
  have hwpos : ∀ q : ↥(equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1, q ≠ 0 → 0 < tc.2.2.1 q := hfacts.1
  have hcoords : LaurentConeBulkCoordinatesOn (if Even (r : ℤ) then (-2 : ℤ) else -1)
      (blowupLaurent ℂ (r : ℤ)) (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 tc.2.1 tc.2.2.1 db tc.2.2.2
      𝔸 τA z a Q b := hfacts.2
  -- Step 4b: z ↦ 0, a ↦ T^{N/𝔰} evaluation on blowupLaurent ℂ r
  have h𝔰_pos : 0 < 𝔰 := by
    dsimp only [𝔰, ramificationIndex]
    split_ifs <;> omega
  have hm₀_pos : 0 < N / 𝔰 := Nat.div_pos (Nat.le_of_dvd hN hdiv) h𝔰_pos
  have hdegA_ne : (if Even (r : ℤ) then (-2 : ℤ) else -1) ≠ 0 := by
    split_ifs <;> omega
  obtain ⟨hzero, hbdd, φL, hφL⟩ := laurentZZeroEval (r : ℤ) (N / 𝔰) hm₀_pos
  -- Step 5: Finite ample energy sublevels and injective curve embedding
  have hemb : Function.Injective emb := by
    intro β₁ β₂ h
    exact Subtype.ext (congrArg Prod.fst h)
  have hfin : ∀ E : ℝ, {β : MY | energy β ≤ E}.Finite := by
    intro E
    let ω_AY : AmpleRealDivisorClass Y.scheme :=
      { count := 1
        count_pos := Nat.one_pos
        lineBundle := fun _ => AY
        lineBundle_ample := fun _ => hAY
        coefficient := fun _ => 1
        coefficient_pos := fun _ => one_pos }
    have heq : {β : MY | energy β ≤ E} =
        {β : MY | ampleCurveEnergy Y.structureMap ω_AY β.1 ≤ E} := by
      ext β
      simp [energy, energyOnEffectiveNumericalClasses, ampleCurveEnergy, ω_AY]
    rw [heq]
    exact HodgeAtoms.boundedAmpleEnergySupport Y
      (smoothProjectiveComplexVariety_isGrothendieckProjective Y) ω_AY E
  -- Step 6: Novikov images τS, complex divisor constant terms a_div, and independent base rows
  have hEq := blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db
  have w1 := @exists_novikov_images_of_eq
    (if Even (r : ℤ) then (-2 : ℤ) else -1) (blowupLaurent ℂ (r : ℤ)) _ _
    (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 tc.2.1 tc.2.2.1 db tc.2.2.2
  with_reducible_and_instances
    have w2 := @w1 _ hEq
  with_reducible_and_instances
    have w3 := @w2 τA z a Q b ops
  with_reducible_and_instances
    have k0 := @w3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hHRD
  with_reducible_and_instances
    have c1 := @k0 lc
  with_reducible_and_instances
    have c2 := @c1 (N / 𝔰) hm₀_pos hdegA_ne
  with_reducible_and_instances
    have c3 := @c2 hzero
  with_reducible_and_instances
    have c4 := @c3 hbdd
  with_reducible_and_instances
    have c5 := @c4 φL
  with_reducible_and_instances
    have c6 := @c5 hφL
  with_reducible_and_instances
    have p1 := @c6 _ _ emb
  with_reducible_and_instances
    have p2 := @p1 hemb energy hfin
  with_reducible_and_instances
    have p3 := @p2 m s hms idxY V instV idxYt
  -- the restrictions of the divisor coordinates have degree zero
  have p4 := @p3 (by
      intro j
      have hamb := IritaniDegreeTwoClause.ambient (h := h5) (l := (idxY (d_idx j)).1)
      have hdeg_l : D.1.1.1 (idxY (d_idx j)).1 ∈ ⨆ p : ZMod 2, grading (0, p) := by
        have he2 : eY (idxY (d_idx j)).1 = 2 := hidxYdiv j
        simpa [he2] using hamb.1
      -- the arguments are given in small groups: in one application the match takes minutes
      have k1 := @coneBulkZeroRestriction_bulkFreeSubstitution_mem_degree
        (if Even (r : ℤ) then (-2 : ℤ) else -1) (blowupLaurent ℂ (r : ℤ))
        (equivariantCurveLattice ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.1 _ tc.2.1 tc.2.2.1 hwpos db tc.2.2.2
      have k2 := @k1 _ (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)
      have k3 := @k2 _ _ _ _ _ hcoords ops
      have k4 := @k3 _ jYt hjYt SYt _ σ₀ hσ₀
      have k5 := @k4 grading 𝒜 F hstruct
      have k6 := @k5 (blowupLaurentZFree ℂ (r : ℤ)) 0 _ hdeg_l
      exact k6 hamb.2)
  obtain ⟨heven, τS, a_div, hτS₀, ha_div, hrank⟩ := p4
  have hτS : ∀ i : Fin (s + 1), IsNovikovImage tc.2.2.2 lc (N / 𝔰) emb energy
      (fun α => jYt (idxYt α).1) heven (e (σ₀ (D.1.1.1 (idxY i).1))) (τS i) := hτS₀
  have hN_eq : ((N / 𝔰 : ℕ) : ℤ) * (𝔰 : ℤ) = N := by
    exact_mod_cast (Nat.div_mul_cancel (show 𝔰 ∣ N from hdiv))
  have hfine : ∀ (i : Fin (s + 1)) (J : V →₀ ℕ) (β : MY) (q : ℤ),
      ¬ (N : ℤ) ∣ q → ((MvPowerSeries.coeff J (τS i)).coeff β).coeff q = 0 := by
    intro i J β q hq
    have hq2 : ¬ ((N / 𝔰 : ℕ) : ℤ) * (𝔰 : ℤ) ∣ q := by rwa [hN_eq]
    with_reducible_and_instances
      refine (hτS i).coeff_eq_zero_of_not_dvd J β (𝔰 : ℤ) ?_ q hq2
    intro c hc k hk
    let discard : Set {k : ℕ // 0 < k} := {k | ∃ α ∉ SYt, jYt α = k}
    have hkeep (α : V) : jYt (idxYt α).1 ∉ discard := by
      rintro ⟨a, ha, heq⟩
      exact ha (hjYt heq ▸ (idxYt α).2)
    have hfun : (fun k => if ∃ α ∉ SYt, jYt α = k then 0 else b k) =
        fun k => @ite _ (k ∈ discard) (Classical.propDecidable (k ∈ discard)) 0 (b k) := by
      funext k
      by_cases hk : ∃ α ∉ SYt, jYt α = k
      · exact (ite_eq_left hk).trans (ite_eq_left hk).symm
      · exact (ite_eq_right hk).trans (ite_eq_right hk).symm
    have hσ₁ := hσ₀
    rw [hfun] at hσ₁
    have hret := @retainedBulkCoefficient Y Z I hIntI hSmoothI eZ r hr hcodim g ω
      Nvec hNvec ℓY hℓY ℓYt hℓYt db AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
      τA z a Q b hpres ops discard σ₀ hσ₁ V
      (fun α => jYt (idxYt α).1) heven hkeep J c k (D.1.1.1 (idxY i).1)
    with_reducible_and_instances
      refine Eq.trans hret ?_
    have hb := hRam.baseLaurent (idxY i).1 c
    with_reducible_and_instances
      exact hb _ k hk
  -- Step 7: the ring map given by these coordinates
  obtain ⟨pairing, ψ, hpair, hψ_inj, hψ_res_inj, hψ⟩ :=
    exists_translatedEulerCoefficientMap_of_linearIndependent Y n hn AY hAY m s hms k hk V
      divisor hfin τS a_div ha_div hrank
  exact ⟨heven, τS, a_div, pairing, ψ, hpair, hτS, hfine, hψ_inj, hψ_res_inj, hψ⟩

end

end HodgeAtoms
