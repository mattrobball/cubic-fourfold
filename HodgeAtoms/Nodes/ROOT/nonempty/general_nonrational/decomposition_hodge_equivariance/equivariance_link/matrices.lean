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

public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.reconstruction_link.kirwan_reconstruction

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_link.comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_link.intertwining_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_link.components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_link.coordinate_matrices
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_link.kirwan_images
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.decomposition_intertwining
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_block_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.kirwan_eq_basis_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.reconstructed

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open HodgeAtoms.TwistInvariance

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

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

local notation "HT" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClassT" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))
local notation "KIdx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "Zsub[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

private theorem exists_block_matrix {E : Type*} [AddCommGroup E] [Module ℂ E] {ιX ιZ : ℕ → Type}
    {m : ℕ} [Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q))]
    {f v : (Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q) → E}
    (U : Matrix ((Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q)) ((Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q)) ℂ)
    (UX : Matrix (Σ q, ιX q) (Σ q, ιX q) ℂ) (UZ : Matrix (Σ q, ιZ q) (Σ q, ιZ q) ℂ)
    (h : ∀ i, f i = ∑ j, U j i • v j)
    (hUX : ∀ a b, U (.inl a) (.inl b) = UX a b) (hU0 : ∀ a k, U (.inl a) (.inr k) = 0)
    (hU1 : ∀ k b, U (.inr k) (.inl b) = 0)
    (hUZ : ∀ q q' l a b, U (.inr ⟨q, l, a⟩) (.inr ⟨q', l, b⟩) = UZ ⟨q, a⟩ ⟨q', b⟩)
    (hU2 : ∀ q q' l l' a b, l ≠ l' → U (.inr ⟨q, l, a⟩) (.inr ⟨q', l', b⟩) = 0) :
    ∃ U : Matrix ((Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q)) ((Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q)) ℂ,
      (∀ i, f i = ∑ j, U j i • v j) ∧
      (∀ a b, U (.inl a) (.inl b) = UX a b) ∧ (∀ a k, U (.inl a) (.inr k) = 0) ∧
      (∀ k b, U (.inr k) (.inl b) = 0) ∧
      (∀ q q' l a b, U (.inr ⟨q, l, a⟩) (.inr ⟨q', l, b⟩) = UZ ⟨q, a⟩ ⟨q', b⟩) ∧
      ∀ q q' l l' a b, l ≠ l' → U (.inr ⟨q, l, a⟩) (.inr ⟨q', l', b⟩) = 0 :=
  ⟨U, h, hUX, hU0, hU1, hUZ, hU2⟩

/-- Matrices of a Hodge group point on the Kirwan classes: they intertwine the decomposition of the
cohomology of the blowup, and the reconstructed series are equivariant for them. -/
@[blueprint "kirwan_hodge_matrices"]
theorem KirwanReconstruction.hodge_matrices
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (Z : SmoothProjectiveComplexVariety) (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
    (R : KirwanReconstruction X I r hr hcodim gKir hKir ω)
    (n : ℕ) (hn : SmoothOfRelativeDimension n X.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)) (hrn : r ≤ n)
    {LX LXt LZ : ℕ}
    (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) n)))
    (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n))) :
    let Xt := smoothCenterBlowupVariety X I r hr hcodim
    let K := KIdx(R.ιX,R.ιZ,r)
    let e := (ampleCurveEnergy X.structureMap R.ample).comp
      (effectiveNumericalCurveClasses X.structureMap).subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let w (i : Σ q, R.ιX q) : Hℂ[X] := (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm
      (DirectSum.of _ i.1 (R.bX i.1 i.2))
    let u (i : Σ q, R.ιZ q) : Hℂ[Z] := (complexBettiToTauCeti (TopCat.of (ComplexPoint Z.over))).symm
      (ordinaryCohomologyPullback ℂ (Point.continuousMap eZ.hom)
        (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q) i.1 (R.bZ i.1 i.2)))
    let scalar (x : LaurentSeries ℂ) : 𝒮(p,e,LaurentSeries ℂ) := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ x)
    let gen (i : K) : 𝒮(p,e,LaurentSeries ℂ) :=
      TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.X p _ i)
    let lift (w : ℂ) : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)) :=
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C w)))
    let C : Matrix K (Fin (LXt + 1)) ℂ := Matrix.of fun i α => R.basis.repr (complexBettiToTauCeti
      (TopCat.of (ComplexPoint Xt.over)) ((quantumPoincareBasis Xt φXt).1 α)) i
    let B : Matrix (Fin (LX + 1)) (Σ q, R.ιX q) ℂ :=
      Matrix.of fun i s => (quantumPoincareBasis X φX).1.repr (w s) i
    let G : Matrix (Fin (LZ + 1)) (Σ q, R.ιZ q) ℂ :=
      Matrix.of fun i s => (quantumPoincareBasis Z φZ).1.repr (u s) i
    ∀ M ∈ @smoothProjectiveHodgeGroupMatrices
      (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) k : Type))
      _ _ (componentwiseBettiHodgeFacts Xt.over).1
      (smoothProjectiveBettiHodgeStructure Xt.over) (Fin (LXt + 1)) inferInstance inferInstance φXt,
    ∃ (MX : Matrix (Fin (LX + 1)) (Fin (LX + 1)) ℂ) (MZ : Matrix (Fin (LZ + 1)) (Fin (LZ + 1)) ℂ)
      (U : Matrix K K ℂ) (UX : Matrix (Σ q, R.ιX q) (Σ q, R.ιX q) ℂ)
      (UZ : Matrix (Σ q, R.ιZ q) (Σ q, R.ιZ q) ℂ),
      IsDecompositionIntertwining φXt φX φZ
        (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1
        (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 M MX MZ ∧
      IsUnit U ∧ (∀ i j, U i j ≠ 0 → p i = p j) ∧
      (∀ a b, U (.inl a) (.inl b) = UX a b) ∧
      (∀ a k, U (.inl a) (.inr k) = 0) ∧ (∀ k b, U (.inr k) (.inl b) = 0) ∧
      (∀ q q' l a b, U (.inr ⟨q, l, a⟩) (.inr ⟨q', l, b⟩) = UZ ⟨q, a⟩ ⟨q', b⟩) ∧
      (∀ q q' l l' a b, l ≠ l' → U (.inr ⟨q, l, a⟩) (.inr ⟨q', l', b⟩) = 0) ∧
      C * M = U * C ∧ B * UX = MX * B ∧ G * UZ = MZ * G ∧
      (∀ i, NovikovSuperSubstitution p e (fun i => ∑ j, scalar (HahnSeries.C (U i j)) * gen j)
        (R.coords i) (∑ j, scalar (HahnSeries.C (U i j)) * R.coords j)) ∧
      ∀ i j, IsLoopBulkSubstitution p e (fun i => ∑ j, scalar (HahnSeries.C (U i j)) * gen j)
        (R.comparison i j) ((U.map lift * R.comparison * (Ring.inverse U).map lift) i j) := by
  intro Xt K e p w u scalar gen lift C B G M hM
  obtain ⟨pt, hM⟩ := hM
  obtain ⟨MX, MZ, hInt⟩ := isDecompositionIntertwining_of_blowupHodgeAction X Z I eZ r hr hcodim
    n hn hnZ hrn φXt φX φZ pt
  replace hInt := hM ▸ hInt
  obtain ⟨UX, UZ, -, -, -, -, hact₀, -, -, -⟩ :=
    birkhoffBasis_block_action X I n r hr hrn hcodim R.bX R.bZ pt
  obtain ⟨U, hact, hUX, hU0, hU1, hUZ, hU2⟩ := exists_block_matrix _ UX UZ hact₀ (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ => ite_eq_left rfl)
    (fun _ _ _ _ _ _ hl => ite_eq_right hl)
  obtain ⟨hUu, hUp, hx, hy⟩ := birkhoff_reconstructed_equivariance X I n r hr hrn hcodim gKir
    R.ample ω hKir R.bX R.bZ R.hUnitX R.hUnitZ R.frame R.param R.one R.hOne R.hParam R.basis
    R.basis_eq R.coords R.comparison R.fundamental R.input pt U hact
  let c := (R.basis.map (complexBettiToTauCeti (TopCat.of (ComplexPoint Xt.over))).symm).map
    (eulerBettiComparison Xt).symm
  have hc (i : K) : c i = (eulerBettiComparison Xt).symm
      ((complexBettiToTauCeti (TopCat.of (ComplexPoint Xt.over))).symm (R.basis i)) := rfl
  have hcb (i : K) := (hc i).trans ((congrArg (fun y => (eulerBettiComparison Xt).symm
      ((complexBettiToTauCeti (TopCat.of (ComplexPoint Xt.over))).symm y)) (R.basis_eq i)).trans
    (finiteSliceKirwanClasses_eq_birkhoffBasisClass X I n r hr hrn hcodim gKir hKir R.bX R.bZ _ _ i))
  let : FiniteDimensional ℚ (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) k : Type)) :=
    (componentwiseBettiHodgeFacts Xt.over).1
  let ρ := hodgeGroupComplexPointActionHom
    (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) k : Type))
    (smoothProjectiveBettiHodgeStructure Xt.over)
  have hρ (i : K) : ρ pt (c i) = ∑ j, U j i • c j := by
    rw [funext hcb]
    exact hact i
  have hinj := blowupDecompositionComponents_baseChange_injective X Z I eZ r hr hcodim n hn hnZ hrn
  obtain ⟨T₁, T₂, hT, hT₁, hT₂, hact'⟩ := hInt.exists_action φXt φX φZ _ _ M MX MZ (ρ pt) hM
  have hmat := coordinate_matrices_of_intertwining (⟨0, by omega⟩ : Fin (r - 1))
    (Algebra.TensorProduct.basis ℂ φXt) (Algebra.TensorProduct.basis ℂ φX)
    (Algebra.TensorProduct.basis ℂ φZ) _ _ hinj.1 hinj.2 M MX MZ _ T₁ T₂ hT hT₁ hT₂ hact' c
    (fun s => (eulerBettiComparison X).symm (w s)) (fun s => (eulerBettiComparison Z).symm (u s))
    (fun s => by
      rw [hc, R.basis_eq]
      exact blowupDecompositionComponents_kirwan_base X Z I eZ r hr hcodim gKir hKir R.bX R.bZ _ _
        n hn hnZ hrn s.1 s.2)
    (fun l s => by
      rw [hc, R.basis_eq]
      exact blowupDecompositionComponents_kirwan_center X Z I eZ r hr hcodim gKir hKir R.bX R.bZ _ _
        n hn hnZ hrn s.1 l s.2)
    U UX UZ hUX hU1 hU0 hUZ hU2 hρ
  have hq (Y : SmoothProjectiveComplexVariety) {L : ℕ} (φ : Module.Basis (Fin (L + 1)) ℚ
      (DirectSum ℕ (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))) :
      (quantumPoincareBasis Y φ).1 =
        (Algebra.TensorProduct.basis ℂ φ).map (eulerBettiComparison Y) :=
    Module.Basis.eq_of_apply_eq fun i => by
      rw [quantumPoincareBasis_fst_eq_eulerBettiComparison, Module.Basis.map_apply,
        Algebra.TensorProduct.basis_apply]
  have hC : C = Matrix.of fun i a => c.repr (Algebra.TensorProduct.basis ℂ φXt a) i := by
    refine Matrix.ext fun i a => ?_
    change R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint Xt.over))
      ((quantumPoincareBasis Xt φXt).1 a)) i = _
    rw [hq, Module.Basis.map_apply]
    rfl
  have hB : B = Matrix.of fun i s =>
      (Algebra.TensorProduct.basis ℂ φX).repr ((eulerBettiComparison X).symm (w s)) i := by
    refine Matrix.ext fun i s => ?_
    change (quantumPoincareBasis X φX).1.repr (w s) i = _
    rw [hq]
    rfl
  have hG : G = Matrix.of fun i s =>
      (Algebra.TensorProduct.basis ℂ φZ).repr ((eulerBettiComparison Z).symm (u s)) i := by
    refine Matrix.ext fun i s => ?_
    change (quantumPoincareBasis Z φZ).1.repr (u s) i = _
    rw [hq]
    rfl
  exact ⟨MX, MZ, U, UX, UZ, hInt, by convert hUu, hUp, hUX, hU0, hU1, hUZ, hU2,
    by rw [hC]; exact hmat.1, by rw [hB]; exact hmat.2.1, by rw [hG]; exact hmat.2.2, hx, hy⟩

end HodgeAtoms
