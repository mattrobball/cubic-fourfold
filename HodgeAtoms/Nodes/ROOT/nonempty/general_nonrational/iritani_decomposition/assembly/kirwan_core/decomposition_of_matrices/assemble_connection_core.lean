module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_intertwining
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.matrix_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.congr_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause.iff.api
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
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

/-- Given a block-matrix equivalence `Psi` over an object `A` of `AlgCat ℂ` and pullback
intertwining along reindexed directions, `Psi` intertwines the directional, Novikov, and `z`
connection operators. -/
theorem intertwining_of_blockMatrix_equiv
    {A : AlgCat.{0} ℂ} {VT VX VC IX J Dir Dir' Ξ : Type} {ιZ : ℕ → Type}
    [AddCommGroup VT] [Module ℂ VT] [AddCommGroup VX] [Module ℂ VX]
    [AddCommGroup VC] [Module ℂ VC]
    [Fintype IX] [Fintype (Σ q, ιZ q)] [Fintype J] [Fintype (IX ⊕ (Σ q, J × ιZ q))]
    {bT : IX ⊕ (Σ q, J × ιZ q) → VT} {bX : IX → VX} {bZ : (Σ q, ιZ q) → VC}
    (BT : Module.Basis (IX ⊕ (Σ q, J × ιZ q)) ℂ VT)
    (BX : Module.Basis IX ℂ VX) (BZ : Module.Basis (Σ q, ιZ q) ℂ VC)
    (hT : ∀ α, BT α = bT α) (hX : ∀ i, BX i = bX i) (hZ : ∀ i, BZ i = bZ i)
    (E : (IX ⊕ (Σ q, J × ιZ q)) → (IX ⊕ (Σ q, J × ιZ q)) → A)
    (Psi : VT ⊗[ℂ] A ≃ₗ[ℂ] (VX ⊗[ℂ] A) × (J → VC ⊗[ℂ] A))
    (hPsi : ∀ s : (IX ⊕ (Σ q, J × ιZ q)) → A, Psi (∑ k, BT k ⊗ₜ[ℂ] s k) =
      (∑ i, BX i ⊗ₜ[ℂ] ∑ k, s k * E (.inl i) k,
        fun j => ∑ i, BZ i ⊗ₜ[ℂ] ∑ k, s k * E (.inr ⟨i.1, (j, i.2)⟩) k))
    (eD : (IX ⊕ (Σ q, J × ιZ q)) ≃ Dir')
    {idx : (IX ⊕ (Σ q, J × ιZ q)) → Dir} {jdx : Dir' → Dir}
    (hidx : ∀ i, idx i = jdx (eD i))
    {dT : Dir → VT ⊗[ℂ] A → VT ⊗[ℂ] A} {qT : Ξ → VT ⊗[ℂ] A → VT ⊗[ℂ] A} {zT : VT ⊗[ℂ] A → VT ⊗[ℂ] A}
    {dX : Dir → VX ⊗[ℂ] A → VX ⊗[ℂ] A} {qX : Ξ → VX ⊗[ℂ] A → VX ⊗[ℂ] A} {zX : VX ⊗[ℂ] A → VX ⊗[ℂ] A}
    {dZ : J → Dir → VC ⊗[ℂ] A → VC ⊗[ℂ] A} {qZ : J → Ξ → VC ⊗[ℂ] A → VC ⊗[ℂ] A} {zZ : J → VC ⊗[ℂ] A → VC ⊗[ℂ] A}
    (hI : finiteSlicePullbackIntertwining bT bX bZ (fun i k => E (.inl i) k)
      (fun j i k => E (.inr ⟨i.1, (j, i.2)⟩) k)
      (fun α => dT (idx α)) qT zT (fun α => dX (idx α)) qX zX
      (fun j α => dZ j (idx α)) qZ zZ) :
    (∀ α f, Psi (dT (jdx α) f) = (dX (jdx α) (Psi f).1, fun j => dZ j (jdx α) ((Psi f).2 j))) ∧
    (∀ ξ f, Psi (qT ξ f) = (qX ξ (Psi f).1, fun j => qZ j ξ ((Psi f).2 j))) ∧
    (∀ f, Psi (zT f) = (zX (Psi f).1, fun j => zZ j ((Psi f).2 j))) := by
  have hI' := finiteSlicePullbackIntertwining_congr_bases
    (funext fun α => (hT α).symm) (funext fun i => (hX i).symm) (funext fun i => (hZ i).symm) hI
  have hBI := blockMatrix_equiv_intertwining hPsi hI'
  refine ⟨fun α f => ?_, hBI.2.1, hBI.2.2⟩
  have hh := hBI.1 (eD.symm α) f
  rw [hidx, eD.apply_symm_apply] at hh
  exact hh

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
local notation "Zsub[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules
attribute [local irreducible] iritaniZConnection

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
/-- Derive `IritaniConnectionClause` from `finiteSlicePullbackIntertwining` for a block-matrix
comparison equivalence `D.2.2.1`. -/
theorem assemble_kirwanSlice_connection_of_pullback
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
    (LXt : ℕ) (φ₁ : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφ₁ : ∀ i, ∃ a, φ₁ i = DirectSum.of _ (eXt i) a)
    (hunit₁ : φ₁ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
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
    (_hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))) grading 𝒜 F)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    (bXt : KIdx(ιX,ιZ,r) → OrdinaryCohomologyRing (ComplexPoint (X̃).over) ℂ)
    (iXt : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ≃ Fin (LXt + 1))
    (τIndex : KIdx(ιX,ιZ,r) ↪ {a : ℕ // 0 < a}) (hτIndex : ∀ i, τIndex i = jXt (iXt i))
    (E : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → 𝔸)
    (s : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F
      (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
        LXt φ₁ eXt hφ₁ hunit₁ jXt hjXt.injective hdegreeXt))
    (D : IritaniDecompositionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φ₁ eXt hφ₁ hunit₁ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct)
    (BT : Module.Basis (KIdx(ιX,ιZ,r)) ℂ Hℂ[X̃])
    (hBT : ∀ α, BT α = (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))).symm (bXt α))
    (BX : Module.Basis (Σ q, ιX q) ℂ Hℂ[X])
    (hBX : ∀ s : (Σ q, ιX q), BX s =
      (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm (DirectSum.of _ s.1 (bX s.1 s.2)))
    (BZ : Module.Basis (Σ q, ιZ q) ℂ Hℂ[Z])
    (hBZ : ∀ s : (Σ q, ιZ q), BZ s =
      (complexBettiToTauCeti (TopCat.of (ComplexPoint Z.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap eZ.hom)
          (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q) s.1
            (bZ s.1 s.2))))
    (hPsi : ∀ v : KIdx(ιX,ιZ,r) → 𝔸, D.2.2.1 (∑ k, BT k ⊗ₜ[ℂ] v k) =
      (∑ i, BX i ⊗ₜ[ℂ] ∑ k, v k * E (.inl i) k,
        fun j => ∑ i, BZ i ⊗ₜ[ℂ] ∑ k, v k * E (.inr ⟨i.1, (j, i.2)⟩) k))
    (hI :
      letI : TopologicalSpace 𝔸 := τA
      let P := admissibleParameterPullback X Z I eZ r hr hcodim g ω N hN
        ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
        LXt φ₁ eXt hφ₁ hunit₁ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hb
      finiteSlicePullbackIntertwining
        (fun α => (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))).symm (bXt α))
        (fun s : (Σ q, ιX q) => (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm
          (DirectSum.of _ s.1 (bX s.1 s.2)))
        (fun s : (Σ q, ιZ q) => (complexBettiToTauCeti (TopCat.of (ComplexPoint Z.over))).symm
          (ordinaryCohomologyPullback ℂ (Point.continuousMap eZ.hom)
            (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q) s.1
              (bZ s.1 s.2))))
        (fun i k => E (.inl i) k) (fun (j : Fin (r - 1)) i k => E (.inr ⟨i.1, (j, i.2)⟩) k)
        (fun α => (P.2.1 s).1 (τIndex α)) (P.2.1 s).2
        (iritaniZConnection (X̃) φ₁ eXt 𝔸 db ops s.1.1 s.1.2)
        (fun α => (P.1 D.1).1 (τIndex α)) (P.1 D.1).2
        (iritaniZConnection X φX eX 𝔸 db ops D.1.1.1 D.1.1.2)
        (fun j α => (P.2.2 (D.2.1 j)).1 (τIndex α)) (fun j => (P.2.2 (D.2.1 j)).2)
        (fun j => iritaniZConnection Z φZ eC 𝔸 db ops (D.2.1 j).1.1 (D.2.1 j).1.2)) :
    IritaniConnectionClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φ₁ eXt hφ₁ hunit₁ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hb s hg _hstruct D := by
  refine (iritaniConnectionClause_iff X Z I eZ r hr hcodim g ω N hN
    ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX.injective hdegreeX
    LXt φ₁ eXt hφ₁ hunit₁ jXt hjXt.injective hdegreeXt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ
    τA z a Q b hpres ops hb s hg _hstruct D).mpr ?_
  exact intertwining_of_blockMatrix_equiv BT BX BZ hBT hBX hBZ E D.2.2.1 hPsi iXt hτIndex hI

end

end HodgeAtoms
