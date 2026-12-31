module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.parameter_laurent_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.jacobian_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.IritaniHodgeEquivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_link.assembly

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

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
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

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

local notation "X̃" => smoothCenterBlowupVariety X I r hr hcodim

set_option cleanup.letToHave false in
/-- Iritani's Hodge equivariance of the decomposition (arXiv:2604.10028v2, Proposition 8 and
Remark 9). In the setting of
`iritaniDecomposition`, and with `n = dim X` (`X` smooth of relative dimension `n`, the center of
relative dimension `n - r`, `r ≤ n`) so that `dec` is defined: the data `(sXt, τ, ς_j, Ψ)` of
Iritani's theorem can be chosen with the base and center parameter Laurent rings of Theorem 5.18,
satisfying clauses (1), (3), (5), (6) (the O-bounds), (7), (xy) and in
addition `Hod_X̃(ℂ)`-equivariant (`IritaniHodgeEquivariance`): every complex point `g` of the
Hodge group of `H^*(X̃;ℚ)` acts on `H^*(X)`, `H^*(Z)` through `dec`, and `τ(gτ̃) = gτ(τ̃)`,
`ς_j(gτ̃) = gς_j(τ̃)`, `Ψ|_(gτ̃)(gv) = gΨ|_τ̃(v)`, the substitution `τ̃ ↦ gτ̃` being a
bulk-free substitution of `𝔸` for `ops` that is the only one with these images (no claim is made
for a substitution that is one of several). -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance"]
theorem decompositionHodgeEquivariance
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hg : g = masterDegenerationGeometryStandard gKir)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (X̃).scheme) (hAXt : IsAmple (X̃).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : StrictMono jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : StrictMono jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : StrictMono jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (τA : TopologicalSpace 𝔸) (z a : 𝔸)
    (Q : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 → 𝔸)
    (b : {k : ℕ // 0 < k} → 𝔸)
    (hpres : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt τA z a Q b)
    (ops : @LaurentConeBulkOperators 𝔸 _ _ τA _ _ db z a Q b)
    (hb : ∀ k, b k ∈ grading (2 - (db k : ℤ), (db k : ZMod 2)))
    (n : ℕ) (hn : SmoothOfRelativeDimension n X.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)) (hrn : r ≤ n)
    (_hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))) grading 𝒜 F) :
    ∃ (sXt : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt))
      (D : IritaniDecompositionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct),
      sXt.1.1 = (fun α => b (jXt α)) ∧
      IritaniConnectionClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hb sXt hg _hstruct D ∧
      IritaniHomogeneityClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct D ∧
      IritaniDegreeTwoClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct D ∧
      IritaniInitialClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct D ∧
      IritaniJacobianClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hg _hstruct D ∧
      IritaniXYFreeClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hg _hstruct D ∧
      IritaniHodgeEquivariance X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b ops n hn hnZ hrn hg _hstruct D ∧
      IritaniParameterLaurentSupport r hr
        (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω db).2.2.2
        ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))
        D.1.1.1 (fun j => (D.2.1 j).1.1) := by
  obtain ⟨sXt, D, h0, h1, h2, h3, h4, h5, h6, ⟨R, hR⟩, h7⟩ := iritaniDecomposition X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops hb _hstruct
  exact ⟨sXt, D, h0, h1, h2, h3, h4, h5, h6, hR.hodgeEquivariance (n := n) (hn := hn) (hnZ := hnZ) (hrn := hrn), h7⟩

end

end HodgeAtoms
