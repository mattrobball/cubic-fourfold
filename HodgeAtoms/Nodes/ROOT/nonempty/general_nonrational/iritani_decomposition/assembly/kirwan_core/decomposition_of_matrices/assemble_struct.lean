module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.slice_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.canonical_slice_matrices
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.cohomology_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.assemble_coords
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.mk_struct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.entries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.entry_degrees
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.assemble_homogeneity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

set_option linter.unusedSectionVars false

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
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n
local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "HCat" => fun (U : TopCat) n =>
  U.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
local notation "HT" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "KIdx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "Zsub[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules
attribute [local irreducible] blowupTargetCompletion blowupLaurent coneBulkCoefficient
attribute [local irreducible] masterCenterNormalData

variable (X : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [hInt : IsIntegral I.subscheme] [hSm : Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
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

local notation "cn" => masterCenterNormalData X I r hr hcodim

set_option cleanup.letToHave false in
/-- Construct `IsKirwanSliceDecomposition` from the transported finite slice matrices, coordinate
series `t`, admissible base and center parameters `pX`, `pZ`, and comparison equivalence `Psi`. -/
theorem assemble_kirwanSlice_struct
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [hGr : GradedRing grading]
    [hSup : SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [hAlg : GradedAlgebra 𝒜]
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
    (LXt : ℕ) (ψ : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hψ : ∀ i, ∃ a, ψ i = DirectSum.of _ (eXt i) a)
    (hunitψ : ψ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : StrictMono jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)
    (AZ : InvertibleSheaf cn.1.scheme) (hAZ : IsAmple cn.1.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint cn.1.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : StrictMono jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (_hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))) grading 𝒜 F)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
    [hFX : Fintype (Σ q, ιX q)] [hFZ : Fintype (Σ q, ιZ q)]
    [hFK : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [hLK : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    (bXt : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ℂ
      (OrdinaryCohomologyRing (ComplexPoint (X̃).over) ℂ))
    (τIndex : KIdx(ιX,ιZ,r) ↪ {a : ℕ // 0 < a})
    (U : KIdx(ιX,ιZ,r) → 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        KIdx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr hcodim gKir
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω),LaurentSeries ℂ))
    (ΨW : Matrix (KIdx(ιX,ιZ,r)) (KIdx(ιX,ιZ,r)) 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        KIdx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr hcodim gKir
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω),
        LaurentSeries (LaurentPolynomial ℂ)))
    (E₀ E₀' : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → coneBulkCompletedAlgebra (blowupTargetCompletion ℂ X.over I r hr hcodim _ gKir ω db).2.2.2)
    (hE : IsCanonicalKirwanSliceMatrices X I r hr hcodim gKir hKir ω bX bZ bXt db τIndex U ΨW E₀ E₀')
    (h : 𝔸 = coneBulkCompletedAlgebra
      (blowupTargetCompletion ℂ X.over I r hr hcodim _ gKir ω db).2.2.2)
    (E : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → 𝔸)
    (hEE : ∀ i j, (eqToIso h).toAlgEquiv (E i j) = E₀ i j)
    (t : KIdx(ιX,ιZ,r) → 𝔸)
    (ht_mem :
      let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db
      let eA : 𝔸 → coneBulkCompletedAlgebra tc.2.2.2 := (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ
        X.over I r hr hcodim (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
      ∀ i, eA (t i) ∈ finiteConeBulkCompletion tc.2.2.2 (Finset.univ.map τIndex))
    (ht :
      let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db
      let eA : 𝔸 → coneBulkCompletedAlgebra tc.2.2.2 := (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ
        X.over I r hr hcodim (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
      let stride : ℤ := if Even r then 1 else 2
      ∀ (i : KIdx(ιX,ιZ,r)) (c : tc.1) (d : (equivariantCurveLattice ℂ X.over I r hr hcodim _ gKir).2.1.1),
        d.val = c.val → ∀ (n : KIdx(ιX,ιZ,r) →₀ ℕ) (m : ℕ) (k : ℤ),
        (∀ j, Odd (db (τIndex j)) → n j ≤ 1) →
        (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 m k (coneBulkCoefficient tc.2.2.2 c
            ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (db j)),
              (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (db j))) (eA (t i))) =
          if m = 0 ∧ stride ∣ k then (((U i).coeff d).coeff n).coeff (k / stride) else 0)
    (D : IritaniDecompositionData X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct)
    (hpX : ∑ l, (quantumPoincareBasis X φX).1 l ⊗ₜ[ℂ] D.1.1.1 l =
      ∑ s : (Σ q, ιX q), (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm
        (DirectSum.of _ s.1 (bX s.1 s.2)) ⊗ₜ[ℂ] t (.inl s))
    (hpZ : ∀ j : Fin (r - 1), ∑ l, (quantumPoincareBasis cn.1 φZ).1 l ⊗ₜ[ℂ] (D.2.1 j).1.1 l =
      ∑ s : (Σ q, ιZ q), (complexBettiToTauCeti (TopCat.of (ComplexPoint cn.1.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q) s.1
            (bZ s.1 s.2))) ⊗ₜ[ℂ] t (.inr ⟨s.1, j, s.2⟩))
    (hPsib : ∀ a, D.2.2.1 ((complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))).symm (bXt a) ⊗ₜ[ℂ] 1) =
      (∑ s : (Σ q, ιX q), (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm
          (DirectSum.of _ s.1 (bX s.1 s.2)) ⊗ₜ[ℂ] E (.inl s) a,
        fun j => ∑ s : (Σ q, ιZ q), (complexBettiToTauCeti (TopCat.of (ComplexPoint cn.1.over))).symm
          (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
            (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q) s.1
              (bZ s.1 s.2))) ⊗ₜ[ℂ] E (.inr ⟨s.1, j, s.2⟩) a)) :
    IsKirwanSliceDecomposition X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir hg
      AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX LXt eXt jXt hjXt hdegreeXt
      AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ _hstruct ψ hψ hunitψ bX bZ bXt τIndex U ΨW
      D t E :=
  let hEnt := @IsKirwanSliceMatrices.entries X I hInt hSm r hr hcodim g ω ℓX hℓX ℓXt hℓXt db
    gKir hKir ιX ιZ bX bZ hFX hFZ hFK hLK bXt τIndex U ΨW E₀ E₀' hE h E hEE
  @assemble_kirwanSlice_struct_of_parts X I hInt hSm r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading hGr hSup 𝒜 hAlg F gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt eXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
    _hstruct ψ hψ hunitψ ιX ιZ bX bZ hFK hLK hFX hFZ (⇑bXt) τIndex U ΨW D t E
    ht_mem ht (fun i j => hEnt.1 i j) hEnt.2
    (@assemble_kirwanSlice_base_coords X LX φX ιX ιZ r bX hFX 𝔸 D.1.1.1 t hpX)
    (@assemble_kirwanSlice_center_coords X cn.1 I cn.2.1 LZ φZ ιX ιZ r bZ hFZ 𝔸 (fun j => (D.2.1 j).1.1) t hpZ)
    hPsib

set_option cleanup.letToHave false in
/-- Combine `IsKirwanSliceMatrices.entry_degrees` with `assemble_kirwanSlice_homogeneity` to prove
`IritaniHomogeneityClause` for the Kirwan slice comparison isomorphism. -/
theorem assemble_kirwanSlice_homogeneity_of_matrices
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
    (LXt : ℕ) (ψ : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hψ : ∀ i, ∃ a, ψ i = DirectSum.of _ (eXt i) a)
    (hunitψ : ψ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : StrictMono jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)
    (AZ : InvertibleSheaf cn.1.scheme) (hAZ : IsAmple cn.1.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint cn.1.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : StrictMono jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (_hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))) grading 𝒜 F)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    (bXt : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ℂ
      (OrdinaryCohomologyRing (ComplexPoint (X̃).over) ℂ))
    (iXt : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ≃ Fin (LXt + 1))
    (hdeg : ∀ i, eXt (iXt i) = Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2) i)
    (hψXt : ∀ i, DirectSum.congrLinearEquiv (fun n =>
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (bettiHcCochainIso ℂ (TopCat.of (ComplexPoint (X̃).over)))).toLinearEquiv) (bXt i) =
      (quantumPoincareBasis (X̃) ψ).1 (iXt i))
    (τIndex : KIdx(ιX,ιZ,r) ↪ {a : ℕ // 0 < a})
    (U : KIdx(ιX,ιZ,r) → 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        KIdx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr hcodim gKir
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω),LaurentSeries ℂ))
    (ΨW : Matrix (KIdx(ιX,ιZ,r)) (KIdx(ιX,ιZ,r)) 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        KIdx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr hcodim gKir
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω),
        LaurentSeries (LaurentPolynomial ℂ)))
    (E₀ E₀' : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → coneBulkCompletedAlgebra (blowupTargetCompletion ℂ X.over I r hr hcodim _ gKir ω db).2.2.2)
    (hE : IsCanonicalKirwanSliceMatrices X I r hr hcodim gKir hKir ω bX bZ bXt db τIndex U ΨW E₀ E₀')
    (h : 𝔸 = coneBulkCompletedAlgebra
      (blowupTargetCompletion ℂ X.over I r hr hcodim _ gKir ω db).2.2.2)
    (E : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → 𝔸)
    (hEE : ∀ i j, (eqToIso h).toAlgEquiv (E i j) = E₀ i j)
    (BT : Module.Basis (KIdx(ιX,ιZ,r)) ℂ Hℂ[X̃])
    (hBT : ∀ α, BT α = (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))).symm (bXt α))
    (BX : Module.Basis (Σ q, ιX q) ℂ Hℂ[X])
    (hBX : ∀ s : (Σ q, ιX q), BX s =
      (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm (DirectSum.of _ s.1 (bX s.1 s.2)))
    (BZ : Module.Basis (Σ q, ιZ q) ℂ Hℂ[cn.1])
    (hBZ : ∀ s : (Σ q, ιZ q), BZ s =
      (complexBettiToTauCeti (TopCat.of (ComplexPoint cn.1.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q) s.1
            (bZ s.1 s.2))))
    (pX : ParameterSubstitutionData X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F
      (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
        LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt))
    (pZ : Fin (r - 1) → ParameterSubstitutionData X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F
      (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ))
    (Psi : Hℂ[X̃] ⊗[ℂ] 𝔸 ≃ₗ[ℂ] (Hℂ[X] ⊗[ℂ] 𝔸) × (Fin (r - 1) → Hℂ[cn.1] ⊗[ℂ] 𝔸))
    (hPsil : ∀ (f : 𝔸) (y : Hℂ[X̃] ⊗[ℂ] 𝔸),
      Psi (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) y) =
        (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) (Psi y).1,
          fun j => LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) ((Psi y).2 j)))
    (hPsi : ∀ s : KIdx(ιX,ιZ,r) → 𝔸, Psi (∑ k, BT k ⊗ₜ[ℂ] s k) =
      (∑ i, BX i ⊗ₜ[ℂ] ∑ k, s k * E (.inl i) k,
        fun j => ∑ i, BZ i ⊗ₜ[ℂ] ∑ k, s k * E (.inr ⟨i.1, (j, i.2)⟩) k)) :
    IritaniHomogeneityClause X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct
      ⟨pX, pZ, ⟨Psi, hPsil⟩⟩ := by
  classical
  have hDeg := IsKirwanSliceMatrices.entry_degrees X I r hr hcodim g ω ℓX hℓX ℓXt hℓXt db
    grading 𝒜 F gKir hKir _hstruct
    bX bZ bXt τIndex U ΨW E₀ E₀' hE h E hEE
  exact assemble_kirwanSlice_homogeneity X cn.1 I cn.2.1 r hr hcodim g ω
    cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading 𝒜 F gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt ψ eXt hψ hunitψ jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
    _hstruct bX bZ iXt hdeg E hDeg.1 hDeg.2
    BT (fun α => (hBT α).trans ((congr_bettiHcCochainIso_eq_symm _ _).symm.trans (hψXt α)))
    BX hBX BZ hBZ ⟨pX, pZ, ⟨Psi, hPsil⟩⟩ hPsi

end

end HodgeAtoms
