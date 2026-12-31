module

public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.canonical_slice_matrices
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.cohomology_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.matrix_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.matrix_inverse

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

set_option linter.unusedSectionVars false

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false

/-- Two mutually inverse matrices over an object `A` of `AlgCat ℂ` give a block-matrix linear
equivalence commuting with left multiplication by `A` and sending basis tensors to columns. -/
theorem exists_blockMatrix_equiv_algCat
    {A : AlgCat.{0} ℂ} {VT VX VC IX J : Type} {ιZ : ℕ → Type}
    [AddCommGroup VT] [Module ℂ VT] [AddCommGroup VX] [Module ℂ VX]
    [AddCommGroup VC] [Module ℂ VC]
    [Fintype IX] [Fintype (Σ q, ιZ q)] [Fintype J] [Fintype (IX ⊕ (Σ q, J × ιZ q))]
    (bT : Module.Basis (IX ⊕ (Σ q, J × ιZ q)) ℂ VT)
    (bX : Module.Basis IX ℂ VX) (bZ : Module.Basis (Σ q, ιZ q) ℂ VC)
    {bT' : (IX ⊕ (Σ q, J × ιZ q)) → VT} {bX' : IX → VX} {bZ' : (Σ q, ιZ q) → VC}
    (hT : ∀ α, bT α = bT' α) (hX : ∀ i, bX i = bX' i) (hZ : ∀ i, bZ i = bZ' i)
    (M N : (IX ⊕ (Σ q, J × ιZ q)) → (IX ⊕ (Σ q, J × ιZ q)) → A)
    (hr : ∀ x : (IX ⊕ (Σ q, J × ιZ q)) → A, (fun i => ∑ k, (∑ j, x j * M k j) * N i k) = x)
    (hl : ∀ x : (IX ⊕ (Σ q, J × ιZ q)) → A, (fun i => ∑ k, (∑ j, x j * N k j) * M i k) = x) :
    ∃ Psi : VT ⊗[ℂ] A ≃ₗ[ℂ] (VX ⊗[ℂ] A) × (J → VC ⊗[ℂ] A),
      (∀ s : (IX ⊕ (Σ q, J × ιZ q)) → A, Psi (∑ k, bT k ⊗ₜ[ℂ] s k) =
        (∑ i, bX i ⊗ₜ[ℂ] ∑ k, s k * M (.inl i) k,
          fun j => ∑ i, bZ i ⊗ₜ[ℂ] ∑ k, s k * M (.inr ⟨i.1, (j, i.2)⟩) k)) ∧
      (∀ (f : A) (y : VT ⊗[ℂ] A),
        Psi (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) y) =
          (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) (Psi y).1,
            fun j => LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) ((Psi y).2 j))) ∧
      (∀ a, Psi (bT' a ⊗ₜ[ℂ] 1) =
        (∑ i, bX' i ⊗ₜ[ℂ] M (.inl i) a,
          fun j => ∑ i, bZ' i ⊗ₜ[ℂ] M (.inr ⟨i.1, (j, i.2)⟩) a)) := by
  rcases exists_blockMatrix_equiv bT bX bZ M N hr hl with ⟨Psi, hPsi⟩
  refine ⟨Psi, hPsi, blockMatrix_equiv_lTensor hPsi, fun a => ?_⟩
  have hh := blockMatrix_equiv_basis hPsi a
  rw [hT] at hh
  simp only [hX, hZ] at hh
  exact hh

/-- The `AlgCat ℂ`-specialized version of `coordinates_of_sum_tmul`. -/
theorem coordinates_of_sum_tmul_algCat
    {K L H : Type} {A : AlgCat.{0} ℂ} [Fintype K] [Fintype L]
    [AddCommGroup H] [Module ℂ H]
    (b : Module.Basis L ℂ H) (v : K → H) (w : K → A) (u : L → A)
    (h : ∑ l, b l ⊗ₜ[ℂ] u l = ∑ k, v k ⊗ₜ[ℂ] w k) (l : L) :
    u l = ∑ k, b.repr (v k) l • w k :=
  coordinates_of_sum_tmul b v w u h l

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

attribute [local irreducible] Scheme.IdealSheafData.blowUp smoothCenterBlowupVariety
attribute [local irreducible] equivariantCurveLattice
attribute [local irreducible] blowupTargetCompletion blowupLaurent coneBulkCoefficient
attribute [local irreducible] masterCenterNormalData

variable (X : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "X̃" => smoothCenterBlowupVariety X I r hr hcodim
local notation "cn" => masterCenterNormalData X I r hr hcodim

set_option cleanup.letToHave false in
/-- Transport the finite slice matrices across an equality `h : A = coneBulkCompletedAlgebra ...`
and construct the block-matrix linear equivalence `Psi` together with the complexified cohomology
bases `BT`, `BX`, `BZ`. -/
theorem assemble_kirwanSlice_matrix_equiv
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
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
    (A : AlgCat.{0} ℂ)
    (h : A = coneBulkCompletedAlgebra
      (blowupTargetCompletion ℂ X.over I r hr hcodim _ gKir ω db).2.2.2) :
    ∃ (E : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → A)
      (BT : Module.Basis (KIdx(ιX,ιZ,r)) ℂ Hℂ[X̃])
      (BX : Module.Basis (Σ q, ιX q) ℂ Hℂ[X])
      (BZ : Module.Basis (Σ q, ιZ q) ℂ Hℂ[cn.1])
      (Psi : Hℂ[X̃] ⊗[ℂ] A ≃ₗ[ℂ] (Hℂ[X] ⊗[ℂ] A) × (Fin (r - 1) → Hℂ[cn.1] ⊗[ℂ] A))
      (_hPsil : ∀ (f : A) (y : Hℂ[X̃] ⊗[ℂ] A),
        Psi (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) y) =
          (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) (Psi y).1,
            fun j => LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) ((Psi y).2 j))),
      (∀ i j, (eqToIso h).toAlgEquiv (E i j) = E₀ i j) ∧
      (∀ α, BT α = (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))).symm (bXt α)) ∧
      (∀ s : (Σ q, ιX q), BX s =
        (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm (DirectSum.of _ s.1 (bX s.1 s.2))) ∧
      (∀ s : (Σ q, ιZ q), BZ s =
        (complexBettiToTauCeti (TopCat.of (ComplexPoint cn.1.over))).symm
          (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
            (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q) s.1
              (bZ s.1 s.2)))) ∧
      (∀ s : KIdx(ιX,ιZ,r) → A, Psi (∑ k, BT k ⊗ₜ[ℂ] s k) =
        (∑ i, BX i ⊗ₜ[ℂ] ∑ k, s k * E (.inl i) k,
          fun j => ∑ i, BZ i ⊗ₜ[ℂ] ∑ k, s k * E (.inr ⟨i.1, (j, i.2)⟩) k)) ∧
      (∀ a, Psi ((complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))).symm (bXt a) ⊗ₜ[ℂ] 1) =
        (∑ s : (Σ q, ιX q), (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm
            (DirectSum.of _ s.1 (bX s.1 s.2)) ⊗ₜ[ℂ] E (.inl s) a,
          fun j => ∑ s : (Σ q, ιZ q), (complexBettiToTauCeti (TopCat.of (ComplexPoint cn.1.over))).symm
            (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
              (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q) s.1
                (bZ s.1 s.2))) ⊗ₜ[ℂ] E (.inr ⟨s.1, j, s.2⟩) a)) := by
  classical
  let E : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → A :=
    fun i j => (eqToIso h).toAlgEquiv.symm (E₀ i j)
  have hEE : ∀ i j, (eqToIso h).toAlgEquiv (E i j) = E₀ i j :=
    fun i j => (eqToIso h).toAlgEquiv.apply_symm_apply _
  let E' : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → A :=
    fun i j => (eqToIso h).toAlgEquiv.symm (E₀' i j)
  have hEE' : ∀ i j, (eqToIso h).toAlgEquiv (E' i j) = E₀' i j :=
    fun i j => (eqToIso h).toAlgEquiv.apply_symm_apply _
  have ⟨hright, hleft⟩ := IsKirwanSliceMatrices.inverse_transport X I r hr hcodim ω db
    gKir hKir bX bZ bXt τIndex U ΨW E₀ E₀' hE A (eqToIso h) E E' hEE hEE'
  let BT := bXt.map (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))).symm
  have hBT : ∀ α, BT α = (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))).symm (bXt α) :=
    fun α => Module.Basis.map_apply _ _ _
  rcases exists_basis_complexBettiToTauCeti (TopCat.of (ComplexPoint X.over)) bX with ⟨BX, hBX⟩
  rcases exists_basis_pullback_iso cn.2.1 bZ with ⟨BZ, hBZ⟩
  rcases exists_blockMatrix_equiv_algCat (A := A) BT BX BZ hBT hBX hBZ E E' hright hleft with
    ⟨Psi, hPsi, hPsil, hPsib⟩
  exact ⟨E, BT, BX, BZ, Psi, hPsil, hEE, hBT, hBX, hBZ, hPsi, hPsib⟩

end

end HodgeAtoms
