module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_degree_piece_public.gradedTensorDegreePiece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.cohomology_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.matrix_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.quantum_poincare_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

set_option linter.unusedSectionVars false

namespace HodgeAtoms

open BlowupCoefficientRings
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

/-- A linear map between graded tensor products whose matrix in homogeneous bases has homogeneous
entries of shifted degree is homogeneous of that shift. -/
theorem isHomogeneous_of_basis_matrix
    {A : AlgCat.{0} ℂ}
    (gr : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing gr]
    {VT VW : ℕ → Type} [∀ n, AddCommGroup (VT n)] [∀ n, Module ℂ (VT n)]
    [∀ n, AddCommGroup (VW n)] [∀ n, Module ℂ (VW n)]
    {K I : Type} [Fintype K] [Fintype I]
    (B : Module.Basis K ℂ (⨁ n, VT n))
    (δ₀ : K → ℕ) (hδ₀ : ∀ k n, n ≠ δ₀ k → (B k) n = 0)
    (ε : I → ℕ) (c : ∀ i, VW (ε i))
    (F : (⨁ n, VT n) ⊗[ℂ] A →ₗ[ℂ] (⨁ n, VW n) ⊗[ℂ] A)
    (M : I → K → A) (e : ℤ)
    (hF : ∀ s : K → A, F (∑ k, B k ⊗ₜ[ℂ] s k) =
      ∑ i, DirectSum.lof ℂ ℕ VW (ε i) (c i) ⊗ₜ[ℂ] ∑ k, s k * M i k)
    (hM : ∀ i k, M i k ∈ ⨆ p : ZMod 2, gr ((δ₀ k : ℤ) - ε i + e, p)) :
    LinearMap.IsHomogeneous F
      (gradedTensorDegreePiece (V := VT) fun w => ⨆ p : ZMod 2, gr (w, p))
      (gradedTensorDegreePiece (V := VW) fun w => ⨆ p : ZMod 2, gr (w, p)) e := by
  let piece (w : ℤ) : Submodule ℂ A := ⨆ p : ZMod 2, gr (w, p)
  have hmul : ∀ m n x y, x ∈ piece m → y ∈ piece n → x * y ∈ piece (m + n) := by
    intro m n x y hx hy
    refine Submodule.iSup_induction (fun p => gr (m, p))
      (motive := fun x => x * y ∈ piece (m + n)) hx (fun p x hx => ?_)
      (by rw [zero_mul]; exact (piece _).zero_mem)
      (fun x x' hx hx' => by rw [add_mul]; exact (piece _).add_mem hx hx')
    refine Submodule.iSup_induction (fun p => gr (n, p))
      (motive := fun y => x * y ∈ piece (m + n)) hy (fun q y hy => ?_)
      (by rw [mul_zero]; exact (piece _).zero_mem)
      (fun y y' hy hy' => by rw [mul_add]; exact (piece _).add_mem hy hy')
    exact Submodule.mem_iSup_of_mem (p + q) (SetLike.mul_mem_graded hx hy)
  refine LinearMap.isHomogeneous_def.mpr fun w y hy => ?_
  rcases exists_homogeneous_coordinates piece B δ₀ hδ₀ w y hy with ⟨s, hs, rfl⟩
  rw [hF]
  exact sum_tmul_mem_gradedTensorDegreePiece piece hmul ε c δ₀ M w e hM s hs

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
/-- The block-matrix isomorphism `Psi` of the Kirwan slice satisfies `IritaniHomogeneityClause`
given the degree bounds on the entries of `E`. -/
theorem assemble_kirwanSlice_homogeneity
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
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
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
    (iXt : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ≃ Fin (LXt + 1))
    (hdeg : ∀ i, eXt (iXt i) = Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2) i)
    (E : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → 𝔸)
    (hDeg1 :
      let δ : KIdx(ιX,ιZ,r) → ℕ := Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2)
      ∀ (i : Σ q, ιX q) k, E (.inl i) k ∈ ⨆ p : ZMod 2, grading ((δ k : ℤ) - i.1 + 0, p))
    (hDeg2 :
      let δ : KIdx(ιX,ιZ,r) → ℕ := Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2)
      ∀ (j : Fin (r - 1)) (i : Σ q, ιZ q) k, E (.inr ⟨i.1, (j, i.2)⟩) k ∈
        ⨆ p : ZMod 2, grading ((δ k : ℤ) - i.1 + -(r : ℤ), p))
    (BT : Module.Basis (KIdx(ιX,ιZ,r)) ℂ Hℂ[X̃])
    (hBTψ : ∀ α, BT α = (quantumPoincareBasis (X̃) ψ).1 (iXt α))
    (BX : Module.Basis (Σ q, ιX q) ℂ Hℂ[X])
    (hBX : ∀ s : (Σ q, ιX q), BX s =
      (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm (DirectSum.of _ s.1 (bX s.1 s.2)))
    (BZ : Module.Basis (Σ q, ιZ q) ℂ Hℂ[Z])
    (hBZ : ∀ s : (Σ q, ιZ q), BZ s =
      (complexBettiToTauCeti (TopCat.of (ComplexPoint Z.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap eZ.hom)
          (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q) s.1
            (bZ s.1 s.2))))
    (D : IritaniDecompositionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct)
    (hPsi : ∀ s : KIdx(ιX,ιZ,r) → 𝔸, D.2.2.1 (∑ k, BT k ⊗ₜ[ℂ] s k) =
      (∑ i, BX i ⊗ₜ[ℂ] ∑ k, s k * E (.inl i) k,
        fun j => ∑ i, BZ i ⊗ₜ[ℂ] ∑ k, s k * E (.inr ⟨i.1, (j, i.2)⟩) k)) :
    IritaniHomogeneityClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct D := by
  classical
  let δ : KIdx(ιX,ιZ,r) → ℕ := Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2)
  have hδ : ∀ α n, n ≠ δ α → (BT α) n = 0 := fun α n hn => by
    rw [hBTψ]
    exact quantumPoincareBasis_fst_degree_zero (X̃) ψ eXt hψ (iXt α) n (by rw [hdeg]; exact hn)
  refine (iritaniHomogeneityClause_iff X Z I eZ r hr hcodim g ω N hN
    ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX.injective hdegreeX
    LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ
    hg _hstruct D).mpr ⟨?_, fun j => ?_⟩
  · have hA1 := @isHomogeneous_of_basis_matrix 𝔸 grading _
      (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint (X̃).over)) n)
      (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n)
      _ _ _ _ (KIdx(ιX,ιZ,r)) (Σ q, ιX q) _ _
    have hA2 := hA1 BT δ hδ (fun i => i.1)
    have hA3 := hA2 (fun i => (cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) i.1).inv (bX i.1 i.2))
    have hA4 := hA3 (LinearMap.fst ℂ _ _ ∘ₗ D.2.2.1.toLinearMap) (fun i k => E (.inl i) k) 0
    have hA5 := hA4 (fun s => by
      change (D.2.2.1 _).1 = _
      rw [hPsi]
      simp only [hBX, complexBettiToTauCeti_symm_of_eq])
    have hA6 := hA5 hDeg1
    exact hA6
  · have hB1 := @isHomogeneous_of_basis_matrix 𝔸 grading _
      (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint (X̃).over)) n)
      (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n)
      _ _ _ _ (KIdx(ιX,ιZ,r)) (Σ q, ιZ q) _ _
    refine hB1 BT δ hδ (fun i => i.1)
      (fun i => (cochainModelComparison ℂ (TopCat.of (ComplexPoint Z.over)) i.1).inv
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap eZ.hom)) i.1).hom (bZ i.1 i.2)))
      (LinearMap.proj j ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ D.2.2.1.toLinearMap)
      (fun i k => E (.inr ⟨i.1, (j, i.2)⟩) k) (-(r : ℤ)) (fun s => ?_) (hDeg2 j)
    change (D.2.2.1 _).2 j = _
    rw [hPsi]
    simp only [hBZ, ordinaryCohomologyPullback_of, complexBettiToTauCeti_symm_of_eq]

end

end HodgeAtoms
