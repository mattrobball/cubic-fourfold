module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.decomposition_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.restricted_columns_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.curve_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.restricted_decomposition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.blowup_target_completion_wt_facts

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators Matrix

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] blowupLaurent
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules
attribute [local irreducible] hodgeClassSpaces complexPointULiftToBetti

set_option cleanup.letToHave false in
/-- Concrete restricted-column projector invariance over any commutative `ℂ`-algebra `S`
for both the complexified rational Hodge classes (`weightTwo = false`) and the Hodge
weight-two space (`weightTwo = true`), in arbitrary `ℂ`-bases of the chosen Hodge
subspaces: constructs left inverses `L_mat` and `R_mat` of the basis-embedding matrices
`B_S` and `C'_S` such that `(C'_S * R_mat) * (P.map p * B_S) = P.map p * B_S` and
`(B_S * L_mat) * (Qmat.map p * C'_S) = Qmat.map p * C'_S`. -/
theorem restrictedColumns_projector_invariance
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
    (grading : ℤ × ZMod 2 → Submodule ℂ (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    [GradedRing grading]
    [SupercommutativeAlgebra (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1 grading]
    (𝒜 : ZMod 2 → Submodule ℂ (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    [GradedAlgebra 𝒜]
    (F : ℕ → Ideal (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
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
    (A0 : InvertibleSheaf (smoothCenterBlowupVariety Y I r hr hcodim).scheme)
    (hA0 : IsAmple (smoothCenterBlowupVariety Y I r hr hcodim).scheme A0)
    (A1 : InvertibleSheaf Y.scheme) (hA1 : IsAmple Y.scheme A1)
    (A2 : InvertibleSheaf Z.scheme) (hA2 : IsAmple Z.scheme A2)
    (L0 : ℕ) (φQ0 : Module.Basis (Fin (L0 + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (smoothCenterBlowupVariety Y I r hr hcodim).over)) n)))
    (eQ0 : Fin (L0 + 1) → ℕ) (hQ0 : ∀ i, ∃ a, φQ0 i = DirectSum.of _ (eQ0 i) a)
    (hunitQ0 : φQ0 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (smoothCenterBlowupVariety Y I r hr hcodim).over))))
    (jQ0 : Fin (L0 + 1) → {i : ℕ // 0 < i}) (hjQ0 : Function.Injective jQ0)
    (hjdeg0 : ∀ i, db (jQ0 i) = eQ0 i)
    (L1 : ℕ) (φQ1 : Module.Basis (Fin (L1 + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (eQ1 : Fin (L1 + 1) → ℕ) (hQ1 : ∀ i, ∃ a, φQ1 i = DirectSum.of _ (eQ1 i) a)
    (hunitQ1 : φQ1 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (jQ1 : Fin (L1 + 1) → {i : ℕ // 0 < i}) (hjQ1 : Function.Injective jQ1)
    (hjdeg1 : ∀ i, db (jQ1 i) = eQ1 i)
    (L2 : ℕ) (φQ2 : Module.Basis (Fin (L2 + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eQ2 : Fin (L2 + 1) → ℕ) (hQ2 : ∀ i, ∃ a, φQ2 i = DirectSum.of _ (eQ2 i) a)
    (hunitQ2 : φQ2 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jQ2 : Fin (L2 + 1) → {i : ℕ // 0 < i}) (hjQ2 : Function.Injective jQ2)
    (hjdeg2 : ∀ i, db (jQ2 i) = eQ2 i)
    (τA : TopologicalSpace (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    (z a : (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    (Q : (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 →
      (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    (b : {i : ℕ // 0 < i} → (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    (hpres : CenterLaurentOperatorsPresented Y Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω NZ hNZ A2 hA2
      L2 φQ2 eQ2 hQ2 hunitQ2 db jQ2 hjQ2 hjdeg2
      ℓY hℓY ℓYt hℓYt τA z a Q b)
    (ops : @LaurentConeBulkOperators
      (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1
      _ _ τA _ _ db z a Q b)
    (n : ℕ) (hn : SmoothOfRelativeDimension n Y.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom)) (hrn : r ≤ n)
    (D : IritaniDecompositionData Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir A1 hA1 A0 hA0
      L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
      L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0
      A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2 hg hstruct)
    (hEquiv : IritaniHodgeEquivariance Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir A1 hA1 A0 hA0
      L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
      L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0
      A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2
      τA z a Q b ops n hn hnZ hrn hg hstruct D)
    (s0 s1 s2 : ℕ)
    (φ0 : Module.Basis (Fin (s0 + 1)) ℂ
      (hodgeClassSpaces (smoothCenterBlowupVariety Y I r hr hcodim)).1.1)
    (φ1 : Module.Basis (Fin (s1 + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (φ2 : Module.Basis (Fin (s2 + 1)) ℂ (hodgeClassSpaces Z).1.1)
    (H0 : Finset (Fin (L0 + 1))) (H1 : Finset (Fin (L1 + 1))) (H2 : Finset (Fin (L2 + 1)))
    (hH0 : IsHodgeAdaptedBasis (smoothCenterBlowupVariety Y I r hr hcodim) φQ0 H0)
    (idx0 : Fin (s0 + 1) ≃ H0) (idx1 : Fin (s1 + 1) ≃ H1) (idx2 : Fin (s2 + 1) ≃ H2)
    (hidxφ0 : ∀ i, (quantumPoincareBasis (smoothCenterBlowupVariety Y I r hr hcodim) φQ0).1 (idx0 i).1 =
      complexPointULiftToBetti (smoothCenterBlowupVariety Y I r hr hcodim).over (φ0 i).val)
    (hidxφ1 : ∀ i, (quantumPoincareBasis Y φQ1).1 (idx1 i).1 =
      complexPointULiftToBetti Y.over (φ1 i).val)
    (hidxφ2 : ∀ i, (quantumPoincareBasis Z φQ2).1 (idx2 i).1 =
      complexPointULiftToBetti Z.over (φ2 i).val)
    (σ₀ : (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1 →ₐ[ℂ]
      (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    (hFixed :
      letI : TopologicalSpace (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1 := τA
      letI := (blowupLaurent ℂ (r : ℤ)).2.1
      letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
      let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db
      IsHodgeRestrictedDecomposition
        (T := (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
        (L := (blowupLaurent ℂ (r : ℤ)).1) (m := r - 1) ops tc.2.2.2
        ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
          (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
            (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)))
        (quantumPoincareBasis (smoothCenterBlowupVariety Y I r hr hcodim) φQ0).1
        (quantumPoincareBasis Y φQ1).1 (quantumPoincareBasis Z φQ2).1
        H0 H1 H2 jQ0 σ₀ D.1.1.1 (fun j => (D.2.1 j).1.1) D.2.2.1)
    {S : Type} [CommRing S] [Algebra ℂ S]
    (p : (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1 →ₗ[ℂ] S)
    (hp_σ : ∀ x, p (σ₀ x) = p x)
    (hp_z : ∀ x, p (z * x) = 0)
    (weightTwo : Bool)
    {JH0 JH1 JH2 : Type} [Fintype JH0] [DecidableEq JH0]
    [Fintype JH1] [DecidableEq JH1] [Fintype JH2] [DecidableEq JH2]
    (basis0 : Module.Basis JH0 ℂ
      (show Submodule ℂ _ from
        if weightTwo then (hodgeClassSpaces (smoothCenterBlowupVariety Y I r hr hcodim)).1.2
        else (hodgeClassSpaces (smoothCenterBlowupVariety Y I r hr hcodim)).1.1))
    (basis1 : Module.Basis JH1 ℂ
      (show Submodule ℂ _ from
        if weightTwo then (hodgeClassSpaces Y).1.2 else (hodgeClassSpaces Y).1.1))
    (basis2 : Module.Basis JH2 ℂ
      (show Submodule ℂ _ from
        if weightTwo then (hodgeClassSpaces Z).1.2 else (hodgeClassSpaces Z).1.1)) :
    let 𝔸 := (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1
    let W0 := smoothCenterBlowupVariety Y I r hr hcodim
    let e0 := (quantumPoincareBasis W0 φQ0).1
    let e1 := (quantumPoincareBasis Y φQ1).1
    let e2 := (quantumPoincareBasis Z φQ2).1
    let W' := Hℂ[Y] × (Fin (r - 1) → Hℂ[Z])
    let bW : Module.Basis (Fin (L1 + 1) ⊕ Σ _ : Fin (r - 1), Fin (L2 + 1)) ℂ W' :=
      e1.prod (Pi.basis fun _ : Fin (r - 1) => e2)
    let eCod : ((Hℂ[Y] ⊗[ℂ] 𝔸) × (Fin (r - 1) → (Hℂ[Z] ⊗[ℂ] 𝔸))) ≃ₗ[ℂ] (𝔸 ⊗[ℂ] W') :=
      ((LinearEquiv.prodCongr (TensorProduct.comm ℂ Hℂ[Y] 𝔸)
          (LinearEquiv.piCongrRight fun _ => TensorProduct.comm ℂ Hℂ[Z] 𝔸)).trans
        (LinearEquiv.prodCongr (LinearEquiv.refl ℂ _)
          (TensorProduct.piRight ℂ ℂ 𝔸 (fun _ : Fin (r - 1) => Hℂ[Z])).symm)).trans
        (TensorProduct.prodRight ℂ ℂ 𝔸 Hℂ[Y] (Fin (r - 1) → Hℂ[Z])).symm
    let ΨC : 𝔸 ⊗[ℂ] Hℂ[W0] ≃ₗ[ℂ] 𝔸 ⊗[ℂ] W' := ((TensorProduct.comm ℂ 𝔸 Hℂ[W0]).trans D.2.2.1).trans eCod
    let P : Matrix (Fin (L1 + 1) ⊕ Σ _ : Fin (r - 1), Fin (L2 + 1)) (Fin (L0 + 1)) 𝔸 :=
      fun i j => (bW.baseChange 𝔸).repr (ΨC (e0.baseChange 𝔸 j)) i
    let Qmat : Matrix (Fin (L0 + 1)) (Fin (L1 + 1) ⊕ Σ _ : Fin (r - 1), Fin (L2 + 1)) 𝔸 :=
      fun i j => (e0.baseChange 𝔸).repr (ΨC.symm (bW.baseChange 𝔸 j)) i
    let v0 (j : JH0) := complexPointULiftToBetti W0.over (basis0 j).val
    let v1 (j : JH1) := complexPointULiftToBetti Y.over (basis1 j).val
    let v2 (j : JH2) := complexPointULiftToBetti Z.over (basis2 j).val
    let vW : (JH1 ⊕ (JH2 × Fin (r - 1))) → W' :=
      Sum.elim (fun i => (v1 i, 0)) (fun ij => (0, Pi.single ij.2 (v2 ij.1)))
    let B_S : Matrix (Fin (L0 + 1)) JH0 S :=
      Matrix.of fun a j => algebraMap ℂ S (e0.repr (v0 j) a)
    let C'_S : Matrix (Fin (L1 + 1) ⊕ Σ _ : Fin (r - 1), Fin (L2 + 1))
                      (JH1 ⊕ (JH2 × Fin (r - 1))) S :=
      Matrix.of fun a k => algebraMap ℂ S (bW.repr (vW k) a)
    ∃ (L_mat : Matrix JH0 (Fin (L0 + 1)) S)
      (R_mat : Matrix (JH1 ⊕ (JH2 × Fin (r - 1)))
                      (Fin (L1 + 1) ⊕ Σ _ : Fin (r - 1), Fin (L2 + 1)) S),
      L_mat * B_S = 1 ∧ R_mat * C'_S = 1 ∧
      (C'_S * R_mat) * (P.map p * B_S) = P.map p * B_S ∧
      (B_S * L_mat) * (Qmat.map p * C'_S) = Qmat.map p * C'_S := by
  intro 𝔸 W0 e0 e1 e2 W' bW eCod ΨC P Qmat v0 v1 v2 vW B_S C'_S
  let _ : TopologicalSpace 𝔸 := τA
  let _ := (blowupLaurent ℂ (r : ℤ)).2.1
  let _ := (blowupLaurent ℂ (r : ℤ)).2.2.1
  let U0 : Submodule ℂ Hℂ[W0] :=
    (show Submodule ℂ _ from if weightTwo then (hodgeClassSpaces W0).1.2 else (hodgeClassSpaces W0).1.1).map
      (complexPointULiftToBetti W0.over).toLinearMap
  let U1 : Submodule ℂ Hℂ[Y] :=
    (show Submodule ℂ _ from if weightTwo then (hodgeClassSpaces Y).1.2 else (hodgeClassSpaces Y).1.1).map
      (complexPointULiftToBetti Y.over).toLinearMap
  let U2 : Submodule ℂ Hℂ[Z] :=
    (show Submodule ℂ _ from if weightTwo then (hodgeClassSpaces Z).1.2 else (hodgeClassSpaces Z).1.1).map
      (complexPointULiftToBetti Z.over).toLinearMap
  let c0 : Module.Basis JH0 ℂ U0 :=
    basis0.map (Submodule.equivMapOfInjective (complexPointULiftToBetti W0.over).toLinearMap
      (complexPointULiftToBetti W0.over).injective _)
  let c1 : Module.Basis JH1 ℂ U1 :=
    basis1.map (Submodule.equivMapOfInjective (complexPointULiftToBetti Y.over).toLinearMap
      (complexPointULiftToBetti Y.over).injective _)
  let c2 : Module.Basis JH2 ℂ U2 :=
    basis2.map (Submodule.equivMapOfInjective (complexPointULiftToBetti Z.over).toLinearMap
      (complexPointULiftToBetti Z.over).injective _)
  cases weightTwo with
  | false =>
    have hU0 : U0 = Submodule.span ℂ (e0 '' (H0 : Set (Fin (L0 + 1)))) :=
      submodule_map_eq_span_of_basis_match (complexPointULiftToBetti W0.over)
        (hodgeClassSpaces W0).1.1 φ0 e0 H0 idx0 hidxφ0
    have hU1 : U1 = Submodule.span ℂ (e1 '' (H1 : Set (Fin (L1 + 1)))) :=
      submodule_map_eq_span_of_basis_match (complexPointULiftToBetti Y.over)
        (hodgeClassSpaces Y).1.1 φ1 e1 H1 idx1 hidxφ1
    have hU2 : U2 = Submodule.span ℂ (e2 '' (H2 : Set (Fin (L2 + 1)))) :=
      submodule_map_eq_span_of_basis_match (complexPointULiftToBetti Z.over)
        (hodgeClassSpaces Z).1.1 φ2 e2 H2 idx2 hidxφ2
    obtain ⟨_, hfor_supp, hinv_supp⟩ := hFixed.support_clauses
    have hcols := restricted_columns_of_isBasisSupported e0 e1 e2 H0 H1 H2 D.2.2.1 σ₀ p hp_σ
      hfor_supp hinv_supp
    have hres := restrictedColumns_retraction_assembly e0 e1 e2 U0 U1 U2 c0 c1 c2
      (P.map p) (Qmat.map p)
      (by rw [hU0, hU1, hU2]; exact hcols.1)
      (by rw [hU0, hU1, hU2]; exact hcols.2)
    exact hres
  | true =>
    have hσ₀ := hFixed.bulkFreeSubstitution
    have hBij := hodgeWeightRestriction_of_discardOutside Y Z I eZ r hr hcodim g ω NZ hNZ
      ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F hstruct gKir hKir hg A1 hA1 A0 hA0
      L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1 L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0
      A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2 τA z a Q b hpres ops n hn hnZ hrn
      D hEquiv H0 hH0 σ₀ (by convert hσ₀ using 3)
    have hz_bridge : ∀ {C : Type} [AddCommMonoid C] {degC : C →+ ℤ} {wtC : C →+ ℝ}
        (data : @ConeBulkCompletionData ℂ inferInstance (blowupLaurent ℂ (r : ℤ)).1
          (blowupLaurent ℂ (r : ℤ)).2.1 (blowupLaurent ℂ (r : ℤ)).2.2.1
          (blowupLaurent ℂ (r : ℤ)).2.2.2.1 C inferInstance degC wtC db)
        {A : AlgCat.{0} ℂ} (hEq : A = @coneBulkCompletedAlgebra ℂ inferInstance
          (blowupLaurent ℂ (r : ℤ)).1 (blowupLaurent ℂ (r : ℤ)).2.1
          (blowupLaurent ℂ (r : ℤ)).2.2.1 (blowupLaurent ℂ (r : ℤ)).2.2.2.1
          C inferInstance degC wtC db data)
        {τ : TopologicalSpace A} {z' a' : A} {Q' : C → A} {b' : {k : ℕ // 0 < k} → A}
        (_hc' : LaurentConeBulkCoordinatesOn (if Even (r : ℤ) then (-2 : ℤ) else -1)
          (blowupLaurent ℂ (r : ℤ)) C degC wtC db data A τ z' a' Q' b'),
        ∀ x : A, x * z' = z' * x := by
      intro C _ degC wtC data A hEq τ z' a' Q' b' hc'
      exact fun x => ((presented_z_eq_canonical_and_central (blowupLaurent ℂ (r : ℤ))
        degC wtC db data hc' hEq).2 x).symm
    have hwt := blowupTargetCompletion_wt_facts Y Z I eZ r hr hcodim g ω NZ hNZ
      ℓY hℓY ℓYt hℓYt db A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2 τA z a Q b hpres
    have hEq := blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db
    have hz_central : ∀ x : 𝔸, x * z = z * x :=
      hz_bridge (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).2.2.2 hEq hwt.2
    have hcols := restricted_columns_of_weightTwo e0 e1 e2 z hz_central σ₀ hσ₀.1.2.1 p hp_z hp_σ
      D.2.2.1 D.2.2.2 U0 (U1.prod (Submodule.pi Set.univ fun _ : Fin (r - 1) => U2)) hBij
    have hres := restrictedColumns_retraction_assembly e0 e1 e2 U0 U1 U2 c0 c1 c2
      (P.map p) (Qmat.map p) hcols.1 hcols.2
    exact hres

end

end HodgeAtoms
