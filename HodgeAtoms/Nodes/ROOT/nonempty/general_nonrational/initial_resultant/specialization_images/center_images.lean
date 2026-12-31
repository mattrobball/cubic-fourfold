module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.LaurentSeries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.hodge_of_ambient
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.base_change_charpoly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.euler_invariance
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import Mathlib.Data.NNRat.Encodable
public import Mathlib.Data.NNRat.Floor
import HodgeAtoms.Nodes.def.iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.transported_hodge_spaces.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.scalar_first_operator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.charpoly_of_matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MvPowerSeries.WithPiTopology
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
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

/-- If a matrix minus a scalar multiple of the identity is nilpotent, its characteristic
polynomial is `(X - c) ^ card`. -/
theorem matrix_charpoly_eq_pow_of_isNilpotent_sub_smul
    {K J : Type*} [Field K] [Fintype J] [DecidableEq J]
    (B : Matrix J J K) (c : K) (hN : IsNilpotent (B - c • 1)) :
    B.charpoly = (Polynomial.X - Polynomial.C c) ^ Fintype.card J := by
  have hsmul : c • (1 : Matrix J J K) = Matrix.scalar J c := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
  have hN' : IsNilpotent (B - Matrix.scalar J c) := by
    rw [← hsmul]; exact hN
  have hcs := Matrix.charpoly_sub_scalar B c
  have hfr : Module.finrank K (J → K) = Fintype.card J := by
    rw [Module.finrank_fintype_fun_eq_card]
  have hlin : IsNilpotent (B - Matrix.scalar J c).mulVecLin :=
    (Matrix.isNilpotent_mulVecLin_iff _).mpr hN'
  have hchar : (B - Matrix.scalar J c).mulVecLin.charpoly =
      Polynomial.X ^ Fintype.card J := by
    rw [(LinearMap.isNilpotent_iff_charpoly _).mp hlin, hfr]
  have h1 : B.charpoly.comp (Polynomial.X + Polynomial.C c) =
      Polynomial.X ^ Fintype.card J := by
    rw [← hcs, ← Matrix.charpoly_mulVecLin, hchar]
  have h3 : (Polynomial.X + Polynomial.C c).comp (Polynomial.X - Polynomial.C c)
      = Polynomial.X := by
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    simp
  calc B.charpoly
      = B.charpoly.comp Polynomial.X := Polynomial.comp_X.symm
    _ = B.charpoly.comp ((Polynomial.X + Polynomial.C c).comp
          (Polynomial.X - Polynomial.C c)) := by rw [h3]
    _ = (B.charpoly.comp (Polynomial.X + Polynomial.C c)).comp
          (Polynomial.X - Polynomial.C c) := by rw [Polynomial.comp_assoc]
    _ = (Polynomial.X ^ Fintype.card J).comp (Polynomial.X - Polynomial.C c) := by
        rw [h1]
    _ = (Polynomial.X - Polynomial.C c) ^ Fintype.card J := by
        rw [Polynomial.X_pow_comp]

/-- If an endomorphism of `C ⊗ V` on pure tensors `1 ⊗ x` is the tensor flip of an operator
on `V ⊗ C` whose matrix on a basis `b` of a subspace `S` is `A`, then the base-change
characteristic polynomial on `S` is the characteristic polynomial of `A`. -/
theorem baseChangeCharpoly_eq_matrix_charpoly_of_comm
    {k : Type*} [Field k]
    {C : Type*} [CommRing C] [Algebra k C]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {R : Type*} [CommRing R] (subR : R →+* C)
    {J : Type*} [Fintype J] [DecidableEq J]
    (S : Submodule k V) (b : Module.Basis J k S)
    (κ : (C ⊗[k] V) →ₗ[C] (C ⊗[k] V))
    (g : V → (V ⊗[k] C))
    (hcomm : ∀ x : V,
      κ ((1 : C) ⊗ₜ[k] x) = TensorProduct.comm k V C (g x))
    (hκ : ∀ x ∈ S.baseChange C, κ x ∈ S.baseChange C)
    (A : Matrix J J R)
    (hmat : ∀ i, g (b i : V) =
      ∑ l, (b l : V) ⊗ₜ[k] (A.map subR) l i) :
    baseChangeCharpoly S κ hκ = (A.map subR).charpoly := by
  refine baseChangeCharpoly_eq_matrix_charpoly S κ hκ b (A.map subR) ?_
  intro i
  rw [hcomm ((b i : V)), hmat i, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [TensorProduct.comm_tmul]

/-- Given a polynomial lift `fZ` of the characteristic polynomial of a matrix `A`, if the image
of `A` under a ring map is a scalar plus a nilpotent matrix, then the image of `fZ` is
`(X - c) ^ (n + 1)`. -/
theorem centerImages_final_polynomial
    {K S Cbar RZ CZ : Type*} [Field K] [CommRing S] [CommRing Cbar]
    [CommRing RZ] [CommRing CZ]
    (subP : CZ →+* Cbar) (subR : RZ →+* Cbar) (incRZ : RZ →+* CZ)
    (hsubP : Function.Injective subP) (hcomp : subP.comp incRZ = subR)
    (ψ : CZ →+* S) (ev : S →+* K)
    {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) RZ)
    (fZ : Polynomial RZ)
    (hA : fZ.map subR = (A.map subR).charpoly)
    (cj : K) (hcj : cj ≠ 0)
    (hnil : IsNilpotent (A.map (fun r => ev (ψ (incRZ r))) -
      cj • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K))) :
    cj ≠ 0 ∧ ((fZ.map incRZ).map ψ).map ev =
      (Polynomial.X - Polynomial.C cj) ^ (n + 1) := by
  refine ⟨hcj, ?_⟩
  have hcharA : (A.map subR).charpoly = A.charpoly.map subR := Matrix.charpoly_map A subR
  have hfz : fZ.map incRZ = A.charpoly.map incRZ := by
    refine Polynomial.map_injective (f := subP) hsubP ?_
    rw [Polynomial.map_map, Polynomial.map_map, hcomp]
    rw [hA, hcharA]
  have hnil' : IsNilpotent (A.map ((ev.comp ψ).comp incRZ) -
      cj • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) := hnil
  have hchar : (A.map ((ev.comp ψ).comp incRZ)).charpoly =
      (Polynomial.X - Polynomial.C cj) ^ (n + 1) := by
    have h := matrix_charpoly_eq_pow_of_isNilpotent_sub_smul
      (A.map ((ev.comp ψ).comp incRZ)) cj hnil'
    simpa using h
  calc ((fZ.map incRZ).map ψ).map ev
      = fZ.map ((ev.comp ψ).comp incRZ) := by
        rw [Polynomial.map_map, Polynomial.map_map]
    _ = (fZ.map incRZ).map (ev.comp ψ) := by rw [← Polynomial.map_map]
    _ = (A.charpoly.map incRZ).map (ev.comp ψ) := by rw [hfz]
    _ = A.charpoly.map ((ev.comp ψ).comp incRZ) := by rw [Polynomial.map_map]
    _ = (A.map ((ev.comp ψ).comp incRZ)).charpoly := by rw [← Matrix.charpoly_map]
    _ = (Polynomial.X - Polynomial.C cj) ^ (n + 1) := hchar

/-- The ramification index of `r` is `r - 1` for even `r` and `2 * (r - 1)` for odd `r`. -/
theorem if_even_eq_ramificationIndex (r : ℕ) (hr : 2 ≤ r) :
    (if Even r then r - 1 else 2 * (r - 1) : ℕ)
      = ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr) := by
  have key := ramificationIndex_natCast (r := (r : ℤ)) (hr := Int.ofNat_le.mpr hr)
  have h1 : (1 : ℕ) ≤ r := by omega
  by_cases hE : Even r
  · have hE' : Even (r : ℤ) := by
      obtain ⟨k, hk⟩ := hE
      exact ⟨(k : ℤ), by rw [hk]; push_cast; ring⟩
    rw [if_pos hE]
    rw [if_pos hE'] at key
    have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Nat.cast_sub h1
    rw [← hcast] at key
    exact (Int.ofNat_inj.mp key).symm
  · have hE' : ¬ Even (r : ℤ) := by
      rintro ⟨k, hk⟩
      have h2r : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
      have hk0 : 0 ≤ k := by omega
      exact hE ⟨k.toNat, by omega⟩
    rw [if_neg hE]
    rw [if_neg hE'] at key
    have hcast : ((2 * (r - 1) : ℕ) : ℤ) = 2 * ((r : ℤ) - 1) := by
      push_cast [Nat.cast_sub h1]; ring
    rw [← hcast] at key
    exact (Int.ofNat_inj.mp key).symm

/-- Generic matrix assembly: a polynomial lift of the base-change characteristic polynomial
of an operator whose matrix on the transported basis is `A`, together with nilpotence of the
scalar shift of `A` after applying the coefficient maps, yields the required scalar power. -/
theorem centerImages_matrix_assembly
    {k : Type*} [Field k]
    {C : Type*} [CommRing C] [Algebra k C]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {RZ CZ K S : Type*} [CommRing RZ] [CommRing CZ] [Field K] [CommRing S]
    (subR : RZ →+* C) (subP : CZ →+* C) (incRZ : RZ →+* CZ)
    (hsubP : Function.Injective subP) (hcomp : subP.comp incRZ = subR)
    (ψ : CZ →+* S) (ev : S →+* K)
    {n : ℕ} (Sb : Submodule k V) (b : Module.Basis (Fin (n + 1)) k Sb)
    (v : Fin (n + 1) → V) (hb : ∀ i, (b i : V) = v i)
    (κ : (C ⊗[k] V) →ₗ[C] (C ⊗[k] V))
    (g : V → (V ⊗[k] C))
    (hcomm : ∀ x : V, κ ((1 : C) ⊗ₜ[k] x) = TensorProduct.comm k V C (g x))
    (hκ : ∀ x ∈ Sb.baseChange C, κ x ∈ Sb.baseChange C)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) RZ)
    (fZ : Polynomial RZ)
    (hmat : ∀ i, g (v i) =
      ∑ l, v l ⊗ₜ[k] (A.map subR) l i)
    (hfZ : fZ.map subR = baseChangeCharpoly Sb κ hκ)
    (cj : K) (hcj : cj ≠ 0)
    (hnil : IsNilpotent (A.map (fun r => ev (ψ (incRZ r))) -
      cj • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K))) :
    cj ≠ 0 ∧ ((fZ.map incRZ).map ψ).map ev =
      (Polynomial.X - Polynomial.C cj) ^ (n + 1) := by
  have hmatb : ∀ i, g (b i : V) =
      ∑ l, (b l : V) ⊗ₜ[k] (A.map subR) l i := by
    intro i
    rw [hb i]
    simpa only [hb] using hmat i
  have hbase := baseChangeCharpoly_eq_matrix_charpoly_of_comm
    subR Sb b κ g hcomm hκ A hmatb
  have hA : fZ.map subR = (A.map subR).charpoly := hfZ.trans hbase
  exact centerImages_final_polynomial subP subR incRZ hsubP hcomp ψ ev A fZ hA cj hcj hnil

/-- Build a translated Euler coefficient map from coefficient data stated with the natural
number multiple `n * rho` written as an integer product. -/
theorem isTranslatedEulerCoefficientMap_of_nsmul
    {M MY U J σ : Type} [AddCommMonoid M] [AddCommMonoid MY] [Fintype J]
    (ω : M →+ ℝ) (ωY : MY →+ ℝ)
    (R : Subring (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω))
    (push : M →+ MY) (ρ : M →+ ℤ) (n : ℕ) (pairing : J → M →+ ℂ)
    (bulk : U → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY))
    (divisor : J → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY))
    (constant : J → ℂ)
    (ψ : R →+* MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY))
    (positive : ∀ β : MY, β ≠ 0 → 0 < ωY β)
    (hpol : ∀ (f : R) (δ : M), f.1.coeff δ ∈
      (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial U ℂ →+* MvPowerSeries U ℂ).range)
    (horigin : ∀ j, (MvPowerSeries.constantCoeff (divisor j)).coeff 0 =
      algebraMap ℂ (LaurentSeries ℂ) (constant j))
    (hcoeffs : ∀ (f : R) (p : M → MvPolynomial U ℂ)
      (_hp : ∀ δ : M, (p δ : MvPowerSeries U ℂ) = f.1.coeff δ)
      (I : σ →₀ ℕ) (β : MY),
      let coeffB :=
        (algebraMap (LaurentSeries ℂ) (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)).comp
          (algebraMap ℂ (LaurentSeries ℂ))
      let c (δ : M) : ℂ := ∑ j : J, constant j * pairing j δ
      let d (δ : M) : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY) :=
        ∑ j : J, divisor j *
          MvPowerSeries.C (σ := σ) (R := TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)
            (coeffB (pairing j δ))
      let E (δ : M) : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY) :=
        MvPowerSeries.C (σ := σ) (R := TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)
            (coeffB (Complex.exp (c δ))) *
          NormedSpace.exp (d δ -
            MvPowerSeries.C (σ := σ) (R := TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)
              (coeffB (c δ)))
      let term (δ : M) : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY) :=
        MvPowerSeries.C (σ := σ) (R := TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)
            (TauCeti.NovikovSeries.single (push δ)
              (HahnSeries.single (((n : ℕ) : ℤ) * ρ δ) (1 : ℂ))) *
          MvPolynomial.eval₂
            ((MvPowerSeries.C (σ := σ) (R := TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)).comp
              coeffB)
            bulk (p δ) * E δ
      Function.HasFiniteSupport (fun δ : M =>
          (MvPowerSeries.coeff I (term δ)).coeff β) ∧
        (MvPowerSeries.coeff I (ψ f)).coeff β =
          ∑ᶠ δ : M, (MvPowerSeries.coeff I (term δ)).coeff β) :
    IsTranslatedEulerCoefficientMap ω ωY R push (n • ρ) pairing bulk divisor constant ψ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hpol
  · exact horigin
  · intro coeffB δ
    exact translatedDivisorExpSummable (ωY := ωY) positive pairing divisor constant horigin δ
  · intro coeffB f p hp I βY
    obtain ⟨hfF, hfE⟩ := hcoeffs f p hp I βY
    simp only [coeffB, AddMonoidHom.smul_apply, nsmul_eq_mul] at hfF hfE ⊢
    exact ⟨hfF, hfE⟩

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

section

attribute [local irreducible] blowupTargetCompletion blowupLaurent coneBulkCoefficient
attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules
attribute [local irreducible] restrictedQuantumEulerOperator scalarFirstEulerOperator
attribute [local irreducible] transportedHodgeSpaces baseChangeCharpoly

variable (Y Z : SmoothProjectiveComplexVariety)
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

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1

local notation "Ỹ" => smoothCenterBlowupVariety Y I r hr hcodim

set_option cleanup.letToHave false in
/-- At the joint Novikov and bulk origin, each actual center coefficient map sends
its restricted Hodge Euler characteristic polynomial to `(T - c_j)^(dim A_Z)`.
The Laurent coordinate is `T = 𝔮^(-1/N)`; the Fourier phase and exponent specify
`λ_j` in this coordinate. All witnesses of the center-map coefficient formulas
are allowed, and no choice of such witnesses is made here. The homogeneous
rational lifts of the Hodge basis are given as data; their Hodge membership
follows from the existing ambient-space membership theorem. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images"]
theorem centerImages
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
    (ops : @LaurentConeBulkOperators 𝔸 _ _ τA _ _ db z a Q b)
    (n : ℕ) (hn : SmoothOfRelativeDimension n Y.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom))
    (hrn : r ≤ n)
    (hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))))
      grading 𝒜 F)
    (D : IritaniDecompositionData Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct)
    (hDeg : IritaniDegreeTwoClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D)
    (hinit : IritaniInitialClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D)
    (SYt : Finset (Fin (LYt + 1))) (SZ : Finset (Fin (LZ + 1)))
    (hSYt : IsHodgeAdaptedBasis Ỹ φYt SYt) (hSZ : IsHodgeAdaptedBasis Z φZ SZ)
    (mZ sZ : ℕ) (hmZ : mZ ≤ sZ)
    (kZ : {i : Fin (sZ + 1) // mZ < i.val} → ℕ) (hkZ : ∀ i, 2 ≤ kZ i)
    (eSZ : Fin (sZ + 1) ≃ SZ)
    (heSZ0 : (eSZ 0 : Fin (LZ + 1)) = 0)
    (heSZdiv : ∀ i : Fin mZ, eC (eSZ ⟨i.val + 1, by omega⟩) = 2)
    (heSZhigh : ∀ i : {i : Fin (sZ + 1) // mZ < i.val}, eC (eSZ i.1) = 2 * kZ i)
    {σt : Type} [Fintype σt] (eSYt : σt ≃ SYt)
    (N : ℕ) (hN : 0 < N)
    (hdiv : (if Even r then r - 1 else 2 * (r - 1)) ∣ N)
    (φH : Module.Basis (Fin (sZ + 1)) ℂ (hodgeClassSpaces Z).1.1)
    (degH : Fin (sZ + 1) → ℕ)
    (hφH : ∀ j, ∃ (p : ℕ)
      (a : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) (2 * p)).obj
          (Opposite.op (TopCat.of Z.analyticPoint))),
      degH j = 2 * p ∧
        (φH j).val = DirectSum.of _ (2 * p) ((complexCoefficients Z.analyticPoint (2 * p)).1.1 a))
    (hunitH : (φH 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Z.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Z.analyticPoint))))
    (hdegH : ∀ i, degH i = eC (eSZ i))
    (hdegH2 : ∀ i : Fin (sZ + 1), 1 ≤ i.val → i.val ≤ mZ → degH i = 2)
    (hdegHhigh : ∀ i : {i : Fin (sZ + 1) // mZ < i.val}, degH i.1 = 2 * kZ i)
    (hbasisH : ∀ i, complexPointULiftToBetti Z.over (φH i).val =
      (quantumPoincareBasis Z φZ).1 (eSZ i)) :
    letI : Z.scheme.Over Base := OverClass.ofHom Z.structureMap
    letI : IsProper (Z.scheme ↘ Base) := show IsProper Z.structureMap from inferInstance
    letI : SmoothOfRelativeDimension (n - r) (Z.scheme ↘ Base) := by
      change SmoothOfRelativeDimension (n - r) Z.over.hom
      have hi : eZ.hom.left ≫ (I.subschemeι ≫ Y.over.hom) = Z.over.hom := Over.w eZ.hom
      rw [← hi]
      simpa only [Nat.zero_add] using
        (smoothOfRelativeDimension_comp (n := 0) (m := n - r) (f := eZ.hom.left)
          (g := I.subschemeι ≫ Y.over.hom) (hg := hnZ))
    letI : IsLocallyNoetherian Z.over.left := LocallyOfFiniteType.isLocallyNoetherian Z.over.hom
    letI : LocallyOfFiniteType (Z.over.left ↘ Base) :=
      show LocallyOfFiniteType Z.structureMap from inferInstance
    letI : SecondCountableTopology (ComplexPoint Z.over) :=
      ComplexPoint.secondCountableTopology Z.over
    letI : T2Space (ComplexPoint Z.over) := inferInstance
    let i : Z.scheme ⟶ Y.scheme := eZ.hom.left ≫ I.subschemeι
    letI : IsClosedImmersion i := by dsimp only [i]; infer_instance
    let hi : i ≫ Y.structureMap = Z.structureMap := by
      rw [Category.assoc]
      exact Over.w eZ.hom
    let MY := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let MZ := ↥(effectiveNumericalCurveClasses Z.structureMap)
    let energyY := energyOnEffectiveNumericalClasses Y.structureMap AY
    let pushZ : MZ →+ MY := numericalInclusionPushforward (Z := Z) (Y := Y) i hi
    let ρ : MZ →+ ℤ := (degreeOnNumericalQuotient Z.over.hom
      ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj NZ)).comp
      (effectiveNumericalCurveClasses Z.over.hom).subtype
    let K := LaurentSeries ℂ
    letI : Field K := inferInstanceAs (Field (LaurentSeries ℂ))
    letI : Algebra ℂ K := inferInstanceAs (Algebra ℂ (LaurentSeries ℂ))
    letI : CharZero K :=
      charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
    let B := TauCeti.NovikovSeries K MY energyY
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    letI : Algebra ℂ B := TauCeti.NovikovSeries.instAlgebra
    let S := MvPowerSeries σt B
    letI : CommRing S := MvPowerSeries.instCommRing
    let IZ := Option {i : Fin (sZ + 1) // mZ < i.val}
    let ringsZ := coefficientRings (F := ℂ) Z.scheme (n - r) AZ hAZ ℂ mZ sZ hmZ kZ hkZ
    let CZ := ↥ringsZ.polynomial
    let RZ := ↥ringsZ.finiteHomogeneous
    let incRZ : RZ →+* CZ := Subring.inclusion ringsZ.finiteHomogeneous_le_polynomial
    letI := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let e : 𝔸 ≃ₐ[ℂ] coneBulkCompletedAlgebra tc.2.2.2 := (fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))
    let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
      fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k
    let 𝔰 : ℕ := if Even r then r - 1 else 2 * (r - 1)
    let m₀ : ℕ := N / 𝔰
    let embY : MY →+
        ((oneCycleGroup Y.over.left ⧸
          (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
            (Fin 3 → ℤ)) :=
      (AddMonoidHom.inl _ (Fin 3 → ℤ)).comp (effectiveNumericalCurveClasses Y.over.hom).subtype
    let hb : σt → {a : ℕ // 0 < a} := fun H => jYt (eSYt H).1
    let TZ := TopCat.of (ComplexPoint Z.over)
    let divisorClass (k : Fin mZ) := rationalToComplexCohomology TZ 2
      ((cochainModelComparison ℚ TZ 2).hom ((φZ (eSZ ⟨k.val + 1, by omega⟩)) 2))
    let chow := (cycleClass (X := Z.scheme) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup Z.scheme ≤ cyclesOfDimension Z.scheme 1 from
        fun _ h => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, h x hx, rfl⟩)))
    let curveClass := (projectiveCycleClass Z.over 1).toAddMonoidHom.comp
      ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp chow)
    ∀ (heven : ∀ H : σt, Even (db (hb H)))
      (ς : Fin (r - 1) → Fin (sZ + 1) → S)
      (c : Fin (r - 1) → Fin mZ → ℂ)
      (pairingZ : Fin mZ → MZ →+ ℂ)
      (ψ : Fin (r - 1) → (CZ →+* S)),
      (∀ k (δ : MZ) (u : oneCycleGroup Z.scheme),
        QuotientAddGroup.mk' (⨅ L, (oneCyclePairing Z.structureMap L).ker) u = δ.val →
          pairingZ k δ = mixedKroneckerPairing ℂ TZ 2 (divisorClass k) (curveClass u)) →
      (∀ j l, IsNovikovImage tc.2.2.2 lc m₀ embY energyY hb heven
        (e ((D.2.1 j).1.1 (eSZ l).1)) (ς j l)) →
      (∀ j l (J : σt →₀ ℕ) (β : MY) (t : ℤ), ¬ ((N / (r - 1) : ℕ) : ℤ) ∣ t →
        ((MvPowerSeries.coeff J (ς j l)).coeff β).coeff t = 0) →
      (∀ j k, (MvPowerSeries.coeff (0 : σt →₀ ℕ)
          (ς j ⟨k.val + 1, by omega⟩)).coeff 0 = algebraMap ℂ K (c j k)) →
      (∀ (j : Fin (r - 1)) (f : CZ) (p : MZ → MvPolynomial IZ ℂ),
        (∀ δ, MvPolynomial.coeToMvPowerSeries.ringHom (p δ) = f.1.coeff δ) →
        ∀ (J : σt →₀ ℕ) (βY : MY),
        let xVal : IZ → S := Option.elim' (ς j 0) (fun idx => ς j idx.1)
        let a (δ : MZ) : S :=
          ∑ k : Fin mZ, ς j ⟨k.val + 1, by omega⟩ *
            MvPowerSeries.C (σ := σt) (R := B) (algebraMap ℂ B (pairingZ k δ))
        let a₀ (δ : MZ) : ℂ := ∑ k : Fin mZ, c j k * pairingZ k δ
        let χ (δ : MZ) : S :=
          MvPowerSeries.C (σ := σt) (R := B) (algebraMap ℂ B (Complex.exp (a₀ δ))) *
            NormedSpace.exp (a δ - MvPowerSeries.C (σ := σt) (R := B) (algebraMap ℂ B (a₀ δ)))
        let term (δ : MZ) : S :=
          MvPowerSeries.C (σ := σt) (R := B) (TauCeti.NovikovSeries.single (pushZ δ)
            (HahnSeries.single (((N / (r - 1) : ℕ) : ℤ) * ρ δ) (1 : ℂ))) *
            MvPolynomial.eval₂ ((MvPowerSeries.C (σ := σt) (R := B)).comp (algebraMap ℂ B))
              xVal (p δ) * χ δ
        {δ : MZ | (MvPowerSeries.coeff J (term δ)).coeff βY ≠ 0}.Finite ∧
          (MvPowerSeries.coeff J (ψ j f)).coeff βY =
            ∑ᶠ δ : MZ, (MvPowerSeries.coeff J (term δ)).coeff βY) →
      ∀ (ev : S →+* K), (∀ f, ev f = (MvPowerSeries.coeff 0 f).coeff 0) →
      let Cbar := TauCeti.NovikovSeries (MvPowerSeries IZ ℂ) MZ
        (energyOnEffectiveNumericalClasses Z.structureMap AZ)
      let bZ := (quantumPoincareBasis Z φZ).1
      letI : FiniteDimensional ℂ (⨁ k : ℕ,
        Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) k) := Module.Finite.of_basis bZ
      let high : ∀ i : Fin (sZ + 1), mZ < i.val → ∃ k : ℕ, 2 ≤ k ∧ degH i = 2 * k :=
        fun i hi => ⟨kZ ⟨i, hi⟩, hkZ ⟨i, hi⟩, hdegHhigh ⟨i, hi⟩⟩
      ∀ (fZ : Polynomial RZ),
        fZ.map ringsZ.finiteHomogeneous.subtype =
          baseChangeCharpoly (K := ℂ) (R := Cbar) (transportedHodgeSpaces Z).1
            (scalarFirstEulerOperator Z AZ hAZ sZ mZ hmZ φH degH (by
              intro j
              obtain ⟨p, a, hdeg, ha⟩ := hφH j
              have hmem := mem_hodgeClasses_of_lof_mem_ambient Z p a
                (ha ▸ (φH j).property)
              exact ⟨p, ⟨a, hmem⟩, hdeg, ha⟩) hunitH hdegH2 high LZ bZ)
            (scalarFirstEulerOperator_invariant Z AZ hAZ sZ mZ hmZ φH degH (by
              intro j
              obtain ⟨p, a, hdeg, ha⟩ := hφH j
              have hmem := mem_hodgeClasses_of_lof_mem_ambient Z p a
                (ha ▸ (φH j).property)
              exact ⟨p, ⟨a, hmem⟩, hdeg, ha⟩) hunitH hdegH2 high LZ bZ).1 →
          ∀ j : Fin (r - 1),
            let lam : K := HahnSeries.single (-((N / (r - 1) : ℕ) : ℤ)) (lambdaPhase r j.val)
            let cj : K := -((r : K) - 1) * lam
            cj ≠ 0 ∧
              ((fZ.map incRZ).map (ψ j)).map ev =
                (Polynomial.X - Polynomial.C cj) ^ (sZ + 1) := by
  intro i hi MY MZ energyY pushZ ρ K B S IZ ringsZ CZ RZ incRZ
    tc e lc 𝔰 m₀ embY hbσ TZ divisorClass chow curveClass
    heven ς c pairingZ ψ hpairing hiv hdivT hczero hcoeffs ev hev
    Cbar bZ high fZ hfZ j lam cj
  letI hCring : CommRing Cbar := TauCeti.NovikovSeries.instCommRing
  letI hCalg : Algebra ℂ Cbar := TauCeti.NovikovSeries.instAlgebra
  letI hRZ : CommRing RZ := SubringClass.toCommRing ringsZ.finiteHomogeneous
  letI hCZ : CommRing CZ := SubringClass.toCommRing ringsZ.polynomial
  letI hK : Field K := inferInstanceAs (Field (LaurentSeries ℂ))
  letI hS : CommRing S := MvPowerSeries.instCommRing
  have hφHred : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Z p)),
      degH j = 2 * p ∧
        (φH j).val = DirectSum.of _ (2 * p)
          ((complexCoefficients Z.analyticPoint (2 * p)).1.1 a) := by
    intro j
    obtain ⟨p, a, hdeg, ha⟩ := hφH j
    have hmem := mem_hodgeClasses_of_lof_mem_ambient Z p a
      (ha ▸ (φH j).property)
    exact ⟨p, ⟨a, hmem⟩, hdeg, ha⟩
  have h𝔰 : (if Even r then r - 1 else 2 * (r - 1) : ℕ)
      = ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr) :=
    if_even_eq_ramificationIndex r hr
  rw [h𝔰] at hdiv
  have hNdiv : N / ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
      = N / (if Even r then r - 1 else 2 * (r - 1)) := by rw [← h𝔰]
  have hiv' : ∀ j l, IsNovikovImage tc.2.2.2 lc (N / ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr))
      embY energyY hbσ heven (e ((D.2.1 j).1.1 (eSZ l).1)) (ς j l) := by
    rw [hNdiv]
    exact hiv
  have hpos : ∀ β : MY, β ≠ 0 → 0 < energyY β := fun β hβ =>
    positiveEnergyOnEffectiveNumericalClasses Y AY
      (smoothProjectiveComplexVariety_isGrothendieckProjective Y) hAY β hβ
  have hψ : ∀ j : Fin (r - 1),
      IsTranslatedEulerCoefficientMap
        (energyOnEffectiveNumericalClasses Z.structureMap AZ) energyY
        ringsZ.polynomial pushZ ((N / (r - 1) : ℕ) • ρ) pairingZ
        (Option.elim' (ς j 0) (fun idx => ς j idx.1))
        (fun k : Fin mZ => ς j ⟨k.val + 1, by omega⟩) (c j) (ψ j) := by
    intro j
    exact isTranslatedEulerCoefficientMap_of_nsmul
      (ω := energyOnEffectiveNumericalClasses Z.structureMap AZ) (ωY := energyY)
      (R := ringsZ.polynomial) (push := pushZ) (ρ := ρ) (n := N / (r - 1))
      (pairing := pairingZ)
      (bulk := Option.elim' (ς j 0) (fun idx => ς j idx.1))
      (divisor := fun k : Fin mZ => ς j ⟨k.val + 1, by omega⟩)
      (constant := c j) (ψ := ψ j) (positive := hpos)
      (hpol := fun f δ => (ringsZ.polynomial_mem_iff f.1).mp f.2 δ)
      (horigin := fun k => hczero j k) (hcoeffs := hcoeffs j)
  have hmain := restrictedCenterShiftNilpotent
    Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
    grading 𝒜 F hstruct gKir hKir hg AY hAY AYt hAYt
    LY φY eY hφY hunitY jY hjY hdegreeY
    LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
    n hn hnZ hrn D hDeg hinit SYt SZ hSYt hSZ mZ sZ hmZ kZ hkZ eSZ heSZ0 heSZdiv heSZhigh
    eSYt N hN hdiv φH degH hφH hunitH hdegH hdegH2 hdegHhigh hbasisH
    heven ς c pairingZ ψ hpairing hiv' hdivT hψ ev hev
  have hcj := (hmain j).1
  have hAn := (hmain j).2
  obtain ⟨A, hA_scalar, hA_nil⟩ := hAn (Fin (sZ + 1)) φH
  dsimp only [bZ] at hfZ
  let V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n)
  haveI : FiniteDimensional ℂ (⨁ n : ℕ,
      Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n) := Module.Finite.of_basis bZ
  let S1 := (hodgeClassSpaces Z).1.1
  let T := (complexPointULiftToBetti Z.over).toLinearMap
  let S' := (transportedHodgeSpaces Z).1
  have hS' : S1.map T = S' := by
    dsimp only [S', S1, T]
    rw [transportedHodgeSpaces_eq Z]
  let F : S1 →ₗ[ℂ] S' := LinearMap.codRestrict S' (T.comp S1.subtype)
    (fun x => by
      have hx : T x.val ∈ S1.map T := Submodule.mem_map.mpr ⟨x.val, x.property, rfl⟩
      rwa [hS'] at hx)
  have hF : Function.Injective F := fun a b h =>
    Subtype.ext ((complexPointULiftToBetti Z.over).injective (congrArg Subtype.val h))
  have hFs : Function.Surjective F := by
    intro y
    let yv : V := y.val
    have hy : yv ∈ S1.map T := by
      have hy' : yv ∈ S' := y.property
      rwa [← hS'] at hy'
    obtain ⟨x, hx, hTx⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x, hx⟩, Subtype.ext hTx⟩
  let eB : S1 ≃ₗ[ℂ] S' := LinearEquiv.ofBijective F ⟨hF, hFs⟩
  let bImg : Module.Basis (Fin (sZ + 1)) ℂ S' := φH.map eB
  have hbV : ∀ i, (bImg i : V) = complexPointULiftToBetti Z.over (φH i).val := by
    intro i
    rw [Module.Basis.map_apply]
    rfl
  have hκinv := scalarFirstEulerOperator_invariant Z AZ hAZ sZ mZ hmZ φH degH hφHred
    hunitH hdegH2 high LZ (quantumPoincareBasis Z φZ).1
  have hcomm := fun x : V =>
    scalarFirstEulerOperator_one_tmul Z AZ hAZ sZ mZ hmZ φH degH hφHred
      hunitH hdegH2 high LZ (quantumPoincareBasis Z φZ).1 x
  have hnilFun : IsNilpotent (A.map (fun r => ev (ψ j (incRZ r))) - cj • 1) := by
    exact hA_nil
  let κZ : (Cbar ⊗[ℂ] V) →ₗ[Cbar] (Cbar ⊗[ℂ] V) :=
    scalarFirstEulerOperator Z AZ hAZ sZ mZ hmZ φH degH hφHred hunitH hdegH2 high LZ
      (quantumPoincareBasis Z φZ).1
  have hκZ : ∀ x ∈ (transportedHodgeSpaces Z).1.baseChange Cbar,
      κZ x ∈ (transportedHodgeSpaces Z).1.baseChange Cbar := hκinv.1
  exact centerImages_matrix_assembly
    (CZ := CZ) (S := S)
    (subR := ringsZ.finiteHomogeneous.subtype)
    (subP := ringsZ.polynomial.subtype)
    (incRZ := incRZ) (hsubP := fun a b h => Subtype.ext h)
    (hcomp := RingHom.ext fun x => rfl)
    (ψ := ψ j) (ev := ev) (n := sZ)
    (Sb := (transportedHodgeSpaces Z).1) (b := bImg)
    (v := fun i => complexPointULiftToBetti Z.over (φH i).val) (hb := hbV)
    (κ := κZ)
    (g := fun x => restrictedQuantumEulerOperator Z AZ hAZ sZ mZ hmZ φH degH hφHred
      hunitH hdegH2 high LZ (quantumPoincareBasis Z φZ).1 (x ⊗ₜ[ℂ] (1 : Cbar)))
    (hcomm := hcomm) (hκ := hκZ) (A := A) (fZ := fZ)
    (hmat := fun i => hA_scalar i) (hfZ := hfZ) (cj := cj) (hcj := hcj) (hnil := hnilFun)

end
end HodgeAtoms
