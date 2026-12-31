module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.novikov_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.ambient_intertwining
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.restricted_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.block_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.block_charpoly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.restricted_decomposition.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators Matrix
open HodgeAtoms.TwistInvariance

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

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] blowupLaurent
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules
attribute [local irreducible] hodgeClassSpaces complexPointULiftToBetti
attribute [local irreducible] complexifiedTangentChernClass IsNovikovImage

local notation "Acoef[" X "," I "," r "," hr "," hc "," g "," ω "," l "," hl "," lt "," hlt "," d "]" =>
  (blowupCoefficientRings (K := ℂ) ℂ (X).over I r hr hc
    (standardProjectiveLineScalingAction Base) g ω l hl lt hlt d).2.2.2.1

local notation "Blowup[" X "," I "," r "," hr "," hc "]" => smoothCenterBlowupVariety X I r hr hc

local notation "BettiQ[" W "]" =>
  (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint (W).over)) n)

local notation "Hℂ[" W "]" =>
  (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (W).over)) n)

local notation "Effective[" X "]" => ↥(effectiveNumericalCurveClasses (X).structureMap)

local notation "NovikovLaurent[" X "," L "]" =>
  TauCeti.NovikovSeries (LaurentSeries ℂ) Effective[X]
    (energyOnEffectiveNumericalClasses (X).structureMap L)

/-- Abstract matrix-block assembly and characteristic-polynomial factorization over a
commutative complex algebra `S'`: combines `column_eq_to_matrix_mul`,
`block_column_eq_to_matrix_mul`, `intertwining_block_conj`, and
`charpoly_of_conj_base_center_blocks`. -/
theorem assemble_euler_block_charpoly
    {S' Rt Ry Rz V₀ V₁ V₂ H₀ H₁ H₂ J : Type}
    [CommRing S'] [Algebra ℂ S'] [CommRing Rt] [CommRing Ry] [CommRing Rz]
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [Fintype H₀] [DecidableEq H₀] [Fintype H₁] [DecidableEq H₁] [Fintype H₂] [DecidableEq H₂]
    [Fintype J] [DecidableEq J]
    {L0 L1 L2 : ℕ}
    (b₀ : Module.Basis (Fin (L0 + 1)) ℂ V₀)
    (b₁ : Module.Basis (Fin (L1 + 1)) ℂ V₁)
    (b₂ : Module.Basis (Fin (L2 + 1)) ℂ V₂)
    (v₀ : H₀ → V₀) (v₁ : H₁ → V₁) (v₂ : H₂ → V₂)
    (M0' : Matrix H₀ H₀ Rt) (M1' : Matrix H₁ H₁ Ry) (M2' : Matrix H₂ H₂ Rz)
    (ψt' : Rt →+* S') (ψy' : Ry →+* S') (ψz' : J → Rz →+* S')
    (T₀ : Matrix (Fin (L0 + 1)) (Fin (L0 + 1)) S')
    (T₁ : Matrix (Fin (L1 + 1)) (Fin (L1 + 1)) S')
    (T₂ : J → Matrix (Fin (L2 + 1)) (Fin (L2 + 1)) S')
    (TW : Matrix (Fin (L1 + 1) ⊕ Σ _ : J, Fin (L2 + 1))
                 (Fin (L1 + 1) ⊕ Σ _ : J, Fin (L2 + 1)) S')
    (P' : Matrix (Fin (L1 + 1) ⊕ Σ _ : J, Fin (L2 + 1)) (Fin (L0 + 1)) S')
    (Q' : Matrix (Fin (L0 + 1)) (Fin (L1 + 1) ⊕ Σ _ : J, Fin (L2 + 1)) S')
    (L' : Matrix H₀ (Fin (L0 + 1)) S')
    (R' : Matrix (H₁ ⊕ (H₂ × J)) (Fin (L1 + 1) ⊕ Σ _ : J, Fin (L2 + 1)) S')
    (hQP' : Q' * P' = 1) (hPQ' : P' * Q' = 1) (hPT' : P' * T₀ = TW * P')
    (hTW₁₁ : ∀ i₁ j₁, TW (Sum.inl i₁) (Sum.inl j₁) = T₁ i₁ j₁)
    (hTW₁₂ : ∀ i₁ j₂, TW (Sum.inl i₁) (Sum.inr j₂) = 0)
    (hTW₂₁ : ∀ i₂ j₁, TW (Sum.inr i₂) (Sum.inl j₁) = 0)
    (hTW₂₂ : ∀ k k' i₂ j₂, TW (Sum.inr ⟨k', i₂⟩) (Sum.inr ⟨k, j₂⟩) =
      if k' = k then T₂ k i₂ j₂ else 0)
    (hc0 : ∀ j, Matrix.toLin (b₀.baseChange S') (b₀.baseChange S') T₀ ((1 : S') ⊗ₜ[ℂ] v₀ j) =
      ∑ l, ψt' (M0' l j) ⊗ₜ[ℂ] v₀ l)
    (hc1 : ∀ j, Matrix.toLin (b₁.baseChange S') (b₁.baseChange S') T₁ ((1 : S') ⊗ₜ[ℂ] v₁ j) =
      ∑ l, ψy' (M1' l j) ⊗ₜ[ℂ] v₁ l)
    (hc2 : ∀ k j, Matrix.toLin (b₂.baseChange S') (b₂.baseChange S') (T₂ k) ((1 : S') ⊗ₜ[ℂ] v₂ j) =
      ∑ l, ψz' k (M2' l j) ⊗ₜ[ℂ] v₂ l) :
    let bW' := b₁.prod (Pi.basis fun _ : J => b₂)
    let vW' : (H₁ ⊕ (H₂ × J)) → V₁ × (J → V₂) :=
      Sum.elim (fun i => (v₁ i, 0)) (fun ij => (0, Pi.single ij.2 (v₂ ij.1)))
    let B' : Matrix (Fin (L0 + 1)) H₀ S' := Matrix.of fun a j => algebraMap ℂ S' (b₀.repr (v₀ j) a)
    let C' : Matrix (Fin (L1 + 1) ⊕ Σ _ : J, Fin (L2 + 1)) (H₁ ⊕ (H₂ × J)) S' :=
      Matrix.of fun a k => algebraMap ℂ S' (bW'.repr (vW' k) a)
    L' * B' = 1 → R' * C' = 1 → (C' * R') * (P' * B') = P' * B' →
    (B' * L') * (Q' * C') = Q' * C' →
    (∃ e : (H₀ → S') ≃ₗ[S'] ((H₁ ⊕ (H₂ × J)) → S'),
      e.conj (M0'.map ψt').mulVecLin =
        (Matrix.fromBlocks (M1'.map ψy') 0 0
          (Matrix.blockDiagonal fun j => M2'.map (ψz' j))).mulVecLin) ∧
    M0'.charpoly.map ψt' = M1'.charpoly.map ψy' * (∏ j, M2'.charpoly.map (ψz' j)) := by
  intro bW' vW' B' C' hLB' hRC' hPB' hQC'
  have hT₀ : T₀ * B' = B' * M0'.map ψt' :=
    column_eq_to_matrix_mul b₀ v₀ T₀ (M0'.map ψt') hc0
  have hT₁ := column_eq_to_matrix_mul b₁ v₁ T₁ (M1'.map ψy') hc1
  have hT₂ := fun k => column_eq_to_matrix_mul b₂ v₂ (T₂ k) (M2'.map (ψz' k)) (hc2 k)
  have hTW : TW * C' =
      C' * Matrix.fromBlocks (M1'.map ψy') 0 0 (Matrix.blockDiagonal fun k => M2'.map (ψz' k)) :=
    block_column_eq_to_matrix_mul b₁ b₂ v₁ v₂ TW T₁ T₂ hTW₁₁ hTW₁₂ hTW₂₁ hTW₂₂
      (M1'.map ψy') (fun k => M2'.map (ψz' k)) hT₁ hT₂
  obtain ⟨e, he⟩ := intertwining_block_conj T₀ TW (M0'.map ψt')
    (Matrix.fromBlocks (M1'.map ψy') 0 0 (Matrix.blockDiagonal fun k => M2'.map (ψz' k)))
    P' Q' B' L' C' R' hT₀ hTW hPT' hQP' hPQ' hLB' hRC' hPB' hQC'
  exact ⟨⟨e, he⟩, charpoly_of_conj_base_center_blocks M0' M1' M2' ψt' ψy' ψz' e he⟩

set_option cleanup.letToHave false in
/-- Assembly of block similarity and characteristic-polynomial factorization over an abstract
commutative complex algebra `S` and abstract coefficient rings `Rt, Ry, Rz`, combining
`ambientEulerIntertwining_over_S`, `restrictedColumns_projector_invariance`, and
`assemble_euler_block_charpoly`. Keeping `S, Rt, Ry, Rz` abstract avoids unfolding
`coefficientRings`, `NovikovSeries`, and `MvPowerSeries`. -/
theorem eulerSimilarity_of_projection_and_compare
    (Y Z : SmoothProjectiveComplexVariety)
    (I : Y.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ Y.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ Y.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry Y.over I)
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
    (db : {a : ℕ // 0 < a} → ℕ)
    (grading : ℤ × ZMod 2 → Submodule ℂ Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    [GradedRing grading]
    [SupercommutativeAlgebra Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] grading]
    (𝒜 : ZMod 2 → Submodule ℂ Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    [GradedAlgebra 𝒜]
    (F : ℕ → Ideal Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))))
      grading 𝒜 F)
    (gKir : degenerationGeometry Y.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hg : g = masterDegenerationGeometryStandard gKir)
    (A0 : InvertibleSheaf Blowup[Y,I,r,hr,hcodim].scheme)
    (hA0 : IsAmple Blowup[Y,I,r,hr,hcodim].scheme A0)
    (A1 : InvertibleSheaf Y.scheme) (hA1 : IsAmple Y.scheme A1)
    (A2 : InvertibleSheaf Z.scheme) (hA2 : IsAmple Z.scheme A2)
    (L0 : ℕ) (φQ0 : Module.Basis (Fin (L0 + 1)) ℚ BettiQ[Blowup[Y,I,r,hr,hcodim]])
    (eQ0 : Fin (L0 + 1) → ℕ) (hQ0 : ∀ i, ∃ a, φQ0 i = DirectSum.of _ (eQ0 i) a)
    (hunitQ0 : φQ0 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Blowup[Y,I,r,hr,hcodim].over))))
    (jQ0 : Fin (L0 + 1) → {i : ℕ // 0 < i}) (hjQ0 : Function.Injective jQ0)
    (hjdeg0 : ∀ i, db (jQ0 i) = eQ0 i)
    (L1 : ℕ) (φQ1 : Module.Basis (Fin (L1 + 1)) ℚ BettiQ[Y])
    (eQ1 : Fin (L1 + 1) → ℕ) (hQ1 : ∀ i, ∃ a, φQ1 i = DirectSum.of _ (eQ1 i) a)
    (hunitQ1 : φQ1 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (jQ1 : Fin (L1 + 1) → {i : ℕ // 0 < i}) (hjQ1 : Function.Injective jQ1)
    (hjdeg1 : ∀ i, db (jQ1 i) = eQ1 i)
    (L2 : ℕ) (φQ2 : Module.Basis (Fin (L2 + 1)) ℚ BettiQ[Z])
    (eQ2 : Fin (L2 + 1) → ℕ) (hQ2 : ∀ i, ∃ a, φQ2 i = DirectSum.of _ (eQ2 i) a)
    (hunitQ2 : φQ2 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Z.over))))
    (jQ2 : Fin (L2 + 1) → {i : ℕ // 0 < i}) (hjQ2 : Function.Injective jQ2)
    (hjdeg2 : ∀ i, db (jQ2 i) = eQ2 i)
    (τA : TopologicalSpace Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (z a : Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (Q : (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 →
      Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (b : {i : ℕ // 0 < i} → Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (hpres : CenterLaurentOperatorsPresented Y Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω NZ hNZ A2 hA2
      L2 φQ2 eQ2 hQ2 hunitQ2 db jQ2 hjQ2 hjdeg2
      ℓY hℓY ℓYt hℓYt τA z a Q b)
    (ops : @LaurentConeBulkOperators Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] _ _ τA _ _ db z a Q b)
    (hb : ∀ i, b i ∈ grading (2 - (db i : ℤ), (db i : ZMod 2)))
    (sYt : ParameterSubstitutionData Y Z I eZ r hr hcodim g ω NZ hNZ
      ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F
      (IsLaurentCoefficientMap.ofBlowup
        (X := Y) (I := I) (r := r) (hr := hr) (hcodim := hcodim) (g := g) (ω := ω)
        (ℓX := ℓY) (hℓX := hℓY) (hiX := hiY) (ℓXt := ℓYt) (hℓXt := hℓYt) (hiXt := hiYt)
        (d := db) A1 hA1 A0 hA0
        L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
        L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0))
    (hsYt : sYt.1.1 = fun i => b (jQ0 i))
    (D : IritaniDecompositionData Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir A1 hA1 A0 hA0
      L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
      L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0
      A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2 hg hstruct)
    (hConn : IritaniConnectionClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir A1 hA1 A0 hA0
      L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
      L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0
      A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2
      τA z a Q b hpres ops hb sYt hg hstruct D)
    (hXY : IritaniXYFreeClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir A1 hA1 A0 hA0
      L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
      L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0
      A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2
      τA z a Q b hpres ops hg hstruct D)
    (n : ℕ) (hn : SmoothOfRelativeDimension n Y.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom)) (hrn : r ≤ n)
    (hEquiv : IritaniHodgeEquivariance Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir A1 hA1 A0 hA0
      L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
      L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0
      A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2
      τA z a Q b ops n hn hnZ hrn hg hstruct D)
    (s0 s1 s2 : ℕ)
    (φ0 : Module.Basis (Fin (s0 + 1)) ℂ (hodgeClassSpaces Blowup[Y,I,r,hr,hcodim]).1.1)
    (φ1 : Module.Basis (Fin (s1 + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (φ2 : Module.Basis (Fin (s2 + 1)) ℂ (hodgeClassSpaces Z).1.1)
    (H0 : Finset (Fin (L0 + 1))) (H1 : Finset (Fin (L1 + 1))) (H2 : Finset (Fin (L2 + 1)))
    (hH0 : IsHodgeAdaptedBasis Blowup[Y,I,r,hr,hcodim] φQ0 H0)
    (idx0 : Fin (s0 + 1) ≃ H0) (idx1 : Fin (s1 + 1) ≃ H1) (idx2 : Fin (s2 + 1) ≃ H2)
    (hidxφ0 : ∀ i, (quantumPoincareBasis Blowup[Y,I,r,hr,hcodim] φQ0).1 (idx0 i).1 =
      complexPointULiftToBetti Blowup[Y,I,r,hr,hcodim].over (φ0 i).val)
    (hidxφ1 : ∀ i, (quantumPoincareBasis Y φQ1).1 (idx1 i).1 =
      complexPointULiftToBetti Y.over (φ1 i).val)
    (hidxφ2 : ∀ i, (quantumPoincareBasis Z φQ2).1 (idx2 i).1 =
      complexPointULiftToBetti Z.over (φ2 i).val)
    (σ₀ : Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] →ₐ[ℂ]
      Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (hFixed :
      letI : TopologicalSpace Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] := τA
      letI := (blowupLaurent ℂ (r : ℤ)).2.1
      letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
      let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db
      IsHodgeRestrictedDecomposition
        (T := Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
        (L := (blowupLaurent ℂ (r : ℤ)).1) (m := r - 1) ops tc.2.2.2
        ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
          (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
            (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)))
        (quantumPoincareBasis Blowup[Y,I,r,hr,hcodim] φQ0).1
        (quantumPoincareBasis Y φQ1).1 (quantumPoincareBasis Z φQ2).1
        H0 H1 H2 jQ0 σ₀ D.1.1.1 (fun j => (D.2.1 j).1.1) D.2.2.1)
    {S Rt Ry Rz : Type} [CommRing S] [Algebra ℂ S] [CommRing Rt] [CommRing Ry] [CommRing Rz]
    (p : Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] →ₗ[ℂ] S)
    (hp_one : p 1 = 1)
    (hp_σ : ∀ x, p (σ₀ x) = p x)
    (hp_z : ∀ x, p (z * x) = 0)
    (hp_mul :
      let QW := (equivariantCurveLattice ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.1
      let χx : QW →+ ℂ := (Int.castAddHom ℂ).comp
        ((Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 0).comp ((AddMonoidHom.snd _ _).comp QW.subtype))
      let χy : QW →+ ℂ := (Int.castAddHom ℂ).comp
        (((Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 1) + (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 2)).comp
          ((AddMonoidHom.snd _ _).comp QW.subtype))
      ∀ x y, (ops.curveDerivation χx 0 x = 0 ∧ ops.curveDerivation χy 0 x = 0) ∨
        (ops.curveDerivation χx 0 y = 0 ∧ ops.curveDerivation χy 0 y = 0) →
        p (x * y) = p x * p y)
    (weightTwo : Bool)
    {JH0 JH1 JH2 : Type} [Fintype JH0] [DecidableEq JH0]
    [Fintype JH1] [DecidableEq JH1] [Fintype JH2] [DecidableEq JH2]
    (basis0 : Module.Basis JH0 ℂ
      (show Submodule ℂ _ from
        if weightTwo then (hodgeClassSpaces Blowup[Y,I,r,hr,hcodim]).1.2
        else (hodgeClassSpaces Blowup[Y,I,r,hr,hcodim]).1.1))
    (basis1 : Module.Basis JH1 ℂ
      (show Submodule ℂ _ from
        if weightTwo then (hodgeClassSpaces Y).1.2 else (hodgeClassSpaces Y).1.1))
    (basis2 : Module.Basis JH2 ℂ
      (show Submodule ℂ _ from
        if weightTwo then (hodgeClassSpaces Z).1.2 else (hodgeClassSpaces Z).1.1))
    (M0 : Matrix JH0 JH0 Rt) (M1 : Matrix JH1 JH1 Ry) (M2 : Matrix JH2 JH2 Rz)
    (ψt : Rt →+* S) (ψy : Ry →+* S) (ψz : Fin (r - 1) → Rz →+* S)
    (hcol0 :
      let 𝔸 := Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
      let W0 := Blowup[Y,I,r,hr,hcodim]
      let e0 := (quantumPoincareBasis W0 φQ0).1
      let v0 := fun j => complexPointULiftToBetti W0.over (basis0 j).val
      ∀ M₀ : Matrix (Fin (L0 + 1)) (Fin (L0 + 1)) S,
        (∀ l j, M₀ l j = p (σ₀ ((e0.baseChange 𝔸).repr
          (sYt.1.2 (TensorProduct.comm ℂ Hℂ[W0] 𝔸
            (pullbackEulerField 𝔸 (DirectSum.of _ 2 (complexifiedTangentChernClass W0)) e0 eQ0 sYt.1.1))
            ((1 : 𝔸) ⊗ₜ[ℂ] e0 j)) l))) →
        ∀ j, Matrix.toLin (e0.baseChange S) (e0.baseChange S) M₀ ((1 : S) ⊗ₜ[ℂ] v0 j) =
          ∑ l, ψt (M0 l j) ⊗ₜ[ℂ] v0 l)
    (hcol1 :
      let 𝔸 := Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
      let e1 := (quantumPoincareBasis Y φQ1).1
      let v1 := fun j => complexPointULiftToBetti Y.over (basis1 j).val
      ∀ M₁ : Matrix (Fin (L1 + 1)) (Fin (L1 + 1)) S,
        (∀ l j, M₁ l j = p (σ₀ ((e1.baseChange 𝔸).repr
          (D.1.1.2 (TensorProduct.comm ℂ Hℂ[Y] 𝔸
            (pullbackEulerField 𝔸 (DirectSum.of _ 2 (complexifiedTangentChernClass Y)) e1 eQ1 D.1.1.1))
            ((1 : 𝔸) ⊗ₜ[ℂ] e1 j)) l))) →
        ∀ j, Matrix.toLin (e1.baseChange S) (e1.baseChange S) M₁ ((1 : S) ⊗ₜ[ℂ] v1 j) =
          ∑ l, ψy (M1 l j) ⊗ₜ[ℂ] v1 l)
    (hcol2 :
      let 𝔸 := Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
      let e2 := (quantumPoincareBasis Z φQ2).1
      let v2 := fun j => complexPointULiftToBetti Z.over (basis2 j).val
      ∀ (k : Fin (r - 1)) (M₂ : Matrix (Fin (L2 + 1)) (Fin (L2 + 1)) S),
        (∀ l j, M₂ l j = p (σ₀ ((e2.baseChange 𝔸).repr
          ((D.2.1 k).1.2 (TensorProduct.comm ℂ Hℂ[Z] 𝔸
            (pullbackEulerField 𝔸 (DirectSum.of _ 2 (complexifiedTangentChernClass Z)) e2 eQ2 (D.2.1 k).1.1))
            ((1 : 𝔸) ⊗ₜ[ℂ] e2 j)) l))) →
        ∀ j, Matrix.toLin (e2.baseChange S) (e2.baseChange S) M₂ ((1 : S) ⊗ₜ[ℂ] v2 j) =
          ∑ l, ψz k (M2 l j) ⊗ₜ[ℂ] v2 l) :
    (∃ e : (JH0 → S) ≃ₗ[S] ((JH1 ⊕ (JH2 × Fin (r - 1))) → S),
      e.conj (M0.map ψt).mulVecLin =
        (Matrix.fromBlocks (M1.map ψy) 0 0
          (Matrix.blockDiagonal fun j => M2.map (ψz j))).mulVecLin) ∧
    M0.charpoly.map ψt = M1.charpoly.map ψy * (∏ j, M2.charpoly.map (ψz j)) := by
  let _ : TopologicalSpace Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] := τA
  let _ := (blowupLaurent ℂ (r : ℤ)).2.1
  let _ := (blowupLaurent ℂ (r : ℤ)).2.2.1
  obtain ⟨M₀, M₁, M₂, MW, hM₀, hM₁, hM₂, _, _, hQP, hPQ, hPK, hMW₁₁, hMW₁₂, hMW₂₁, hMW₂₂⟩ :=
    ambientEulerIntertwining_over_S Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F hstruct gKir hKir hg A0 hA0 A1 hA1 A2 hA2
      L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0
      L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
      L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2
      τA z a Q b hpres ops hb sYt hsYt D hConn hXY σ₀ p hp_one hp_σ hp_z hp_mul
  obtain ⟨L_mat, R_mat, hLB, hRC, hPB, hQC⟩ :=
    restrictedColumns_projector_invariance Y Z I eZ r hr hcodim g ω NZ hNZ
      ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F hstruct gKir hKir hg A0 hA0 A1 hA1 A2 hA2
      L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0
      L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
      L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2
      τA z a Q b hpres ops n hn hnZ hrn D hEquiv s0 s1 s2 φ0 φ1 φ2
      H0 H1 H2 hH0 idx0 idx1 idx2 hidxφ0 hidxφ1 hidxφ2
      σ₀ hFixed p hp_σ hp_z weightTwo basis0 basis1 basis2
  exact assemble_euler_block_charpoly
    (quantumPoincareBasis Blowup[Y,I,r,hr,hcodim] φQ0).1
    (quantumPoincareBasis Y φQ1).1
    (quantumPoincareBasis Z φQ2).1
    (fun j => complexPointULiftToBetti Blowup[Y,I,r,hr,hcodim].over (basis0 j).val)
    (fun j => complexPointULiftToBetti Y.over (basis1 j).val)
    (fun j => complexPointULiftToBetti Z.over (basis2 j).val)
    M0 M1 M2 ψt ψy ψz M₀ M₁ M₂ MW _ _ L_mat R_mat
    hQP hPQ hPK hMW₁₁ hMW₁₂ hMW₂₁ hMW₂₂ (hcol0 M₀ hM₀) (hcol1 M₁ hM₁) (fun k => hcol2 k (M₂ k) (hM₂ k))
    hLB hRC hPB hQC

set_option cleanup.letToHave false in
/-- Block similarity and characteristic-polynomial factorization over the concrete common
Hodge-parameter ring `S = MvPowerSeries (Fin (s0 + 1)) NovikovLaurent[Y, A1]`, combining
`novikovProjection_exists` with `eulerSimilarity_of_projection_and_compare` given the three
`IsNovikovImage`-hypothesized column-comparison properties (as supplied directly by
`translatedEulerMatrices`). -/
theorem eulerSimilarity_novikov_of_columns
    (Y Z : SmoothProjectiveComplexVariety)
    (I : Y.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ Y.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ Y.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry Y.over I)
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
    (db : {a : ℕ // 0 < a} → ℕ)
    (grading : ℤ × ZMod 2 → Submodule ℂ Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    [GradedRing grading]
    [SupercommutativeAlgebra Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] grading]
    (𝒜 : ZMod 2 → Submodule ℂ Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    [GradedAlgebra 𝒜]
    (F : ℕ → Ideal Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))))
      grading 𝒜 F)
    (gKir : degenerationGeometry Y.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hg : g = masterDegenerationGeometryStandard gKir)
    (A0 : InvertibleSheaf Blowup[Y,I,r,hr,hcodim].scheme)
    (hA0 : IsAmple Blowup[Y,I,r,hr,hcodim].scheme A0)
    (A1 : InvertibleSheaf Y.scheme) (hA1 : IsAmple Y.scheme A1)
    (A2 : InvertibleSheaf Z.scheme) (hA2 : IsAmple Z.scheme A2)
    (L0 : ℕ) (φQ0 : Module.Basis (Fin (L0 + 1)) ℚ BettiQ[Blowup[Y,I,r,hr,hcodim]])
    (eQ0 : Fin (L0 + 1) → ℕ) (hQ0 : ∀ i, ∃ a, φQ0 i = DirectSum.of _ (eQ0 i) a)
    (hunitQ0 : φQ0 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Blowup[Y,I,r,hr,hcodim].over))))
    (jQ0 : Fin (L0 + 1) → {i : ℕ // 0 < i}) (hjQ0 : Function.Injective jQ0)
    (hjdeg0 : ∀ i, db (jQ0 i) = eQ0 i)
    (L1 : ℕ) (φQ1 : Module.Basis (Fin (L1 + 1)) ℚ BettiQ[Y])
    (eQ1 : Fin (L1 + 1) → ℕ) (hQ1 : ∀ i, ∃ a, φQ1 i = DirectSum.of _ (eQ1 i) a)
    (hunitQ1 : φQ1 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (jQ1 : Fin (L1 + 1) → {i : ℕ // 0 < i}) (hjQ1 : Function.Injective jQ1)
    (hjdeg1 : ∀ i, db (jQ1 i) = eQ1 i)
    (L2 : ℕ) (φQ2 : Module.Basis (Fin (L2 + 1)) ℚ BettiQ[Z])
    (eQ2 : Fin (L2 + 1) → ℕ) (hQ2 : ∀ i, ∃ a, φQ2 i = DirectSum.of _ (eQ2 i) a)
    (hunitQ2 : φQ2 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Z.over))))
    (jQ2 : Fin (L2 + 1) → {i : ℕ // 0 < i}) (hjQ2 : Function.Injective jQ2)
    (hjdeg2 : ∀ i, db (jQ2 i) = eQ2 i)
    (τA : TopologicalSpace Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (z a : Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (Q : (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 →
      Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (b : {i : ℕ // 0 < i} → Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (hpres : CenterLaurentOperatorsPresented Y Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω NZ hNZ A2 hA2
      L2 φQ2 eQ2 hQ2 hunitQ2 db jQ2 hjQ2 hjdeg2
      ℓY hℓY ℓYt hℓYt τA z a Q b)
    (ops : @LaurentConeBulkOperators Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] _ _ τA _ _ db z a Q b)
    (hb : ∀ i, b i ∈ grading (2 - (db i : ℤ), (db i : ZMod 2)))
    (sYt : ParameterSubstitutionData Y Z I eZ r hr hcodim g ω NZ hNZ
      ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F
      (IsLaurentCoefficientMap.ofBlowup
        (X := Y) (I := I) (r := r) (hr := hr) (hcodim := hcodim) (g := g) (ω := ω)
        (ℓX := ℓY) (hℓX := hℓY) (hiX := hiY) (ℓXt := ℓYt) (hℓXt := hℓYt) (hiXt := hiYt)
        (d := db) A1 hA1 A0 hA0
        L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
        L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0))
    (hsYt : sYt.1.1 = fun i => b (jQ0 i))
    (D : IritaniDecompositionData Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir A1 hA1 A0 hA0
      L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
      L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0
      A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2 hg hstruct)
    (hConn : IritaniConnectionClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir A1 hA1 A0 hA0
      L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
      L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0
      A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2
      τA z a Q b hpres ops hb sYt hg hstruct D)
    (hXY : IritaniXYFreeClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir A1 hA1 A0 hA0
      L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
      L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0
      A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2
      τA z a Q b hpres ops hg hstruct D)
    (n : ℕ) (hn : SmoothOfRelativeDimension n Y.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom)) (hrn : r ≤ n)
    (hEquiv : IritaniHodgeEquivariance Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir A1 hA1 A0 hA0
      L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
      L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0
      A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2
      τA z a Q b ops n hn hnZ hrn hg hstruct D)
    (s0 s1 s2 : ℕ)
    (φ0 : Module.Basis (Fin (s0 + 1)) ℂ (hodgeClassSpaces Blowup[Y,I,r,hr,hcodim]).1.1)
    (φ1 : Module.Basis (Fin (s1 + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (φ2 : Module.Basis (Fin (s2 + 1)) ℂ (hodgeClassSpaces Z).1.1)
    (H0 : Finset (Fin (L0 + 1))) (H1 : Finset (Fin (L1 + 1))) (H2 : Finset (Fin (L2 + 1)))
    (hH0 : IsHodgeAdaptedBasis Blowup[Y,I,r,hr,hcodim] φQ0 H0)
    (idx0 : Fin (s0 + 1) ≃ H0) (idx1 : Fin (s1 + 1) ≃ H1) (idx2 : Fin (s2 + 1) ≃ H2)
    (hidxφ0 : ∀ i, (quantumPoincareBasis Blowup[Y,I,r,hr,hcodim] φQ0).1 (idx0 i).1 =
      complexPointULiftToBetti Blowup[Y,I,r,hr,hcodim].over (φ0 i).val)
    (hidxφ1 : ∀ i, (quantumPoincareBasis Y φQ1).1 (idx1 i).1 =
      complexPointULiftToBetti Y.over (φ1 i).val)
    (hidxφ2 : ∀ i, (quantumPoincareBasis Z φQ2).1 (idx2 i).1 =
      complexPointULiftToBetti Z.over (φ2 i).val)
    (σ₀ : Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] →ₐ[ℂ]
      Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (N : ℕ) (hN : 0 < N) (hdiv : (if Even r then r - 1 else 2 * (r - 1)) ∣ N)
    (heven : ∀ i : Fin (s0 + 1), Even (db (jQ0 (idx0 i).1)))
    (hFixed :
      letI : TopologicalSpace Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] := τA
      letI := (blowupLaurent ℂ (r : ℤ)).2.1
      letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
      let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db
      IsHodgeRestrictedDecomposition
        (T := Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
        (L := (blowupLaurent ℂ (r : ℤ)).1) (m := r - 1) ops tc.2.2.2
        ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
          (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
            (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)))
        (quantumPoincareBasis Blowup[Y,I,r,hr,hcodim] φQ0).1
        (quantumPoincareBasis Y φQ1).1 (quantumPoincareBasis Z φQ2).1
        H0 H1 H2 jQ0 σ₀ D.1.1.1 (fun j => (D.2.1 j).1.1) D.2.2.1)
    {Rt Ry Rz : Type} [CommRing Rt] [CommRing Ry] [CommRing Rz]
    (weightTwo : Bool)
    {JH0 JH1 JH2 : Type} [Fintype JH0] [DecidableEq JH0]
    [Fintype JH1] [DecidableEq JH1] [Fintype JH2] [DecidableEq JH2]
    (basis0 : Module.Basis JH0 ℂ
      (show Submodule ℂ _ from
        if weightTwo then (hodgeClassSpaces Blowup[Y,I,r,hr,hcodim]).1.2
        else (hodgeClassSpaces Blowup[Y,I,r,hr,hcodim]).1.1))
    (basis1 : Module.Basis JH1 ℂ
      (show Submodule ℂ _ from
        if weightTwo then (hodgeClassSpaces Y).1.2 else (hodgeClassSpaces Y).1.1))
    (basis2 : Module.Basis JH2 ℂ
      (show Submodule ℂ _ from
        if weightTwo then (hodgeClassSpaces Z).1.2 else (hodgeClassSpaces Z).1.1))
    (M0 : Matrix JH0 JH0 Rt) (M1 : Matrix JH1 JH1 Ry) (M2 : Matrix JH2 JH2 Rz)
    (ψt : Rt →+* MvPowerSeries (Fin (s0 + 1)) NovikovLaurent[Y,A1])
    (ψy : Ry →+* MvPowerSeries (Fin (s0 + 1)) NovikovLaurent[Y,A1])
    (ψz : Fin (r - 1) → Rz →+* MvPowerSeries (Fin (s0 + 1)) NovikovLaurent[Y,A1])
    (hrep :
      let B := NovikovLaurent[Y,A1]
      letI : CommRing B := TauCeti.NovikovSeries.instCommRing
      let S := MvPowerSeries (Fin (s0 + 1)) B
      letI : CommRing S := MvPowerSeries.instCommRing
      letI : AddCommMonoid S := (inferInstance : Semiring S).toAddCommMonoid
      letI : SMul ℂ S := Algebra.toSMul
      letI : Module ℂ S := Algebra.toModule (R := ℂ) (A := S)
      letI : SMulCommClass ℂ S S := Algebra.to_smulCommClass (R := ℂ) (A := S)
      let 𝔸 := Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
      let W0 := Blowup[Y,I,r,hr,hcodim]
      let e0 := (quantumPoincareBasis W0 φQ0).1
      let e1 := (quantumPoincareBasis Y φQ1).1
      let e2 := (quantumPoincareBasis Z φQ2).1
      let v0 := fun j => complexPointULiftToBetti W0.over (basis0 j).val
      let v1 := fun j => complexPointULiftToBetti Y.over (basis1 j).val
      let v2 := fun j => complexPointULiftToBetti Z.over (basis2 j).val
      letI := (blowupLaurent ℂ (r : ℤ)).2.1
      letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
      let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db
      let toCompletion := ((fun {U V : AlgCat ℂ} (i : U ≅ V) =>
          (i.toAlgEquiv : U ≃ₐ[ℂ] V)) (eqToIso (blowupTargetCompletion_eq (K := ℂ)
        ℂ Y.over I r hr hcodim (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)))
      let 𝔰 := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
      let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
        fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k
      let emb : Effective[Y] →+ ((oneCycleGroup Y.over.left ⧸
        (⨅ U : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom U).ker)) ×
        (Fin 3 → ℤ)) :=
        (AddMonoidHom.inl _ (Fin 3 → ℤ)).comp (effectiveNumericalCurveClasses Y.structureMap).subtype
      let energy := energyOnEffectiveNumericalClasses Y.structureMap A1
      let bulkCoord (i : Fin (s0 + 1)) := jQ0 (idx0 i).1
      (∀ M₀ : Matrix (Fin (L0 + 1)) (Fin (L0 + 1)) S,
        (∀ l j, IsNovikovImage tc.2.2.2 lc (N / 𝔰) emb energy bulkCoord heven
          (toCompletion (σ₀ ((e0.baseChange 𝔸).repr
            (sYt.1.2 (TensorProduct.comm ℂ Hℂ[W0] 𝔸
              (pullbackEulerField 𝔸 (DirectSum.of _ 2 (complexifiedTangentChernClass W0)) e0 eQ0 sYt.1.1))
              ((1 : 𝔸) ⊗ₜ[ℂ] e0 j)) l))) (M₀ l j)) →
        ∀ j, Matrix.toLin (e0.baseChange S) (e0.baseChange S) M₀ ((1 : S) ⊗ₜ[ℂ] v0 j) =
          ∑ l, ψt (M0 l j) ⊗ₜ[ℂ] v0 l) ∧
      (∀ M₁ : Matrix (Fin (L1 + 1)) (Fin (L1 + 1)) S,
        (∀ l j, IsNovikovImage tc.2.2.2 lc (N / 𝔰) emb energy bulkCoord heven
          (toCompletion (σ₀ ((e1.baseChange 𝔸).repr
            (D.1.1.2 (TensorProduct.comm ℂ Hℂ[Y] 𝔸
              (pullbackEulerField 𝔸 (DirectSum.of _ 2 (complexifiedTangentChernClass Y)) e1 eQ1 D.1.1.1))
              ((1 : 𝔸) ⊗ₜ[ℂ] e1 j)) l))) (M₁ l j)) →
        ∀ j, Matrix.toLin (e1.baseChange S) (e1.baseChange S) M₁ ((1 : S) ⊗ₜ[ℂ] v1 j) =
          ∑ l, ψy (M1 l j) ⊗ₜ[ℂ] v1 l) ∧
      (∀ (k : Fin (r - 1)) (M₂ : Matrix (Fin (L2 + 1)) (Fin (L2 + 1)) S),
        (∀ l j, IsNovikovImage tc.2.2.2 lc (N / 𝔰) emb energy bulkCoord heven
          (toCompletion (σ₀ ((e2.baseChange 𝔸).repr
            ((D.2.1 k).1.2 (TensorProduct.comm ℂ Hℂ[Z] 𝔸
              (pullbackEulerField 𝔸 (DirectSum.of _ 2 (complexifiedTangentChernClass Z)) e2 eQ2 (D.2.1 k).1.1))
              ((1 : 𝔸) ⊗ₜ[ℂ] e2 j)) l))) (M₂ l j)) →
        ∀ j, Matrix.toLin (e2.baseChange S) (e2.baseChange S) M₂ ((1 : S) ⊗ₜ[ℂ] v2 j) =
          ∑ l, ψz k (M2 l j) ⊗ₜ[ℂ] v2 l)) :
    let B := NovikovLaurent[Y,A1]
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    let S := MvPowerSeries (Fin (s0 + 1)) B
    letI : CommRing S := MvPowerSeries.instCommRing
    (∃ e : (JH0 → S) ≃ₗ[S] ((JH1 ⊕ (JH2 × Fin (r - 1))) → S),
      e.conj (M0.map ψt).mulVecLin =
        (Matrix.fromBlocks (M1.map ψy) 0 0
          (Matrix.blockDiagonal fun j => M2.map (ψz j))).mulVecLin) ∧
    M0.charpoly.map ψt = M1.charpoly.map ψy * (∏ j, M2.charpoly.map (ψz j)) := by
  intro B S
  let _ : CommRing B := TauCeti.NovikovSeries.instCommRing
  let _ : CommRing S := MvPowerSeries.instCommRing
  let _ : TopologicalSpace Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] := τA
  let _ := (blowupLaurent ℂ (r : ℤ)).2.1
  let _ := (blowupLaurent ℂ (r : ℤ)).2.2.1
  have hσ₀' : @IsBulkFreeSubstitution _ _ _ τA _ _ db z a Q b ops σ₀
      (fun k => @ite _ (∃ α ∉ H0, jQ0 α = k) (Nat.decidableExistsFin _) 0 (b k)) := by
    have heq : (fun k => @ite _ (∃ α ∉ H0, jQ0 α = k) (Classical.propDecidable _) 0 (b k)) =
        (fun k => @ite _ (∃ α ∉ H0, jQ0 α = k) (Nat.decidableExistsFin _) 0 (b k)) := by
      funext k; by_cases h : ∃ α ∉ H0, jQ0 α = k <;> simp [h]
    exact heq ▸ hFixed.bulkFreeSubstitution
  obtain ⟨p, hp_img, hp_one, hp_σ, hp_z, hp_mul⟩ := novikovProjection_exists Y Z I eZ r hr hcodim
    g ω NZ hNZ ℓY hℓY ℓYt hℓYt db A1 hA1 A2 hA2
    L0 jQ0 hjQ0 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2
    τA z a Q b hpres ops s0 H0 idx0 heven σ₀ hσ₀' N hN hdiv
  have hp_smul : ∀ (c : ℂ) (x : Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]),
      p (c • x) = algebraMap ℂ S c * p x := by
    intro c x
    rw [p.map_smul]
    ext d h k
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C_mul]
    change c * (((MvPowerSeries.coeff d (p x)).coeff h).coeff k) =
      ((TauCeti.NovikovSeries.single 0 (algebraMap ℂ (LaurentSeries ℂ) c) *
        MvPowerSeries.coeff d (p x)).coeff h).coeff k
    rw [TauCeti.NovikovSeries.coeff_single_zero_mul, LaurentSeries.algebraMap_apply,
      HahnSeries.C_mul_eq_smul]
    rfl
  let p' : @LinearMap ℂ ℂ _ _ (RingHom.id ℂ)
      Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] S _ _ _ Algebra.toModule :=
    @LinearMap.mk ℂ ℂ _ _ (RingHom.id ℂ)
      Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] S _ _ _ Algebra.toModule
      ⟨fun x => p x, fun x y => p.map_add x y⟩
      (fun c x => (hp_smul c x).trans (Algebra.smul_def c (p x)).symm)
  exact eulerSimilarity_of_projection_and_compare Y Z I eZ r hr hcodim g ω NZ hNZ
    ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F hstruct gKir hKir hg A0 hA0 A1 hA1 A2 hA2
    L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0
    L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
    L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2
    τA z a Q b hpres ops hb sYt hsYt D hConn hXY n hn hnZ hrn hEquiv
    s0 s1 s2 φ0 φ1 φ2 H0 H1 H2 hH0 idx0 idx1 idx2 hidxφ0 hidxφ1 hidxφ2 σ₀ hFixed
    p' hp_one hp_σ (fun x => (hp_z x).2) hp_mul weightTwo
    basis0 basis1 basis2 M0 M1 M2 ψt ψy ψz
    (fun M₀ hM₀ => hrep.1 M₀ (fun l j => by rw [hM₀ l j]; exact hp_img _))
    (fun M₁ hM₁ => hrep.2.1 M₁ (fun l j => by rw [hM₁ l j]; exact hp_img _))
    (fun k M₂ hM₂ => hrep.2.2 k M₂ (fun l j => by rw [hM₂ l j]; exact hp_img _))

end

end HodgeAtoms
