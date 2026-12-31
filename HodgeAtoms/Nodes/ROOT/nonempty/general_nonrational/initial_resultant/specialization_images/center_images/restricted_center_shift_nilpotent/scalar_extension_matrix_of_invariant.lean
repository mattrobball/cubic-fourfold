module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.euler_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.scalar_first_operator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.transported_hodge_spaces.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import Mathlib.RingTheory.TensorProduct.Free

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- If the scalar-first flip `κL` of an operator `κ : X ⊗[k] C → X ⊗[k] C` preserves the base
change `S.baseChange C` of a subspace `S` with finite basis `b`, then `κ` admits a scalar
extension matrix on `b`. -/
theorem exists_isScalarExtensionMatrix_of_baseChange_invariant
    {k C X J : Type*} [Field k] [CommRing C] [Algebra k C]
    [AddCommGroup X] [Module k X] [Fintype J]
    (S : Submodule k X) (b : Module.Basis J k S)
    (κL : C ⊗[k] X → C ⊗[k] X) (κ : X ⊗[k] C → X ⊗[k] C)
    (hcomm : ∀ x : X, κL ((1 : C) ⊗ₜ[k] x) = TensorProduct.comm k X C (κ (x ⊗ₜ[k] (1 : C))))
    (hinv : ∀ t ∈ S.baseChange C, κL t ∈ S.baseChange C) :
    ∃ N : Matrix J J C, IsScalarExtensionMatrix (k := k) κ (fun j => (b j : X)) N := by
  classical
  have hmem : ∀ j : J, κL ((1 : C) ⊗ₜ[k] (b j : X)) ∈ LinearMap.range (S.subtype.baseChange C) := by
    intro j
    have hj : (1 : C) ⊗ₜ[k] (b j : X) ∈ S.baseChange C := by
      exact ⟨(1 : C) ⊗ₜ[k] b j, rfl⟩
    exact hinv _ hj
  choose u hu using hmem
  let bC := Algebra.TensorProduct.basis C b
  refine ⟨Matrix.of fun l j => bC.repr (u j) l, ?_⟩
  rw [isScalarExtensionMatrix_iff]
  intro j
  have hu_eq : u j = ∑ l : J, bC.repr (u j) l • ((1 : C) ⊗ₜ[k] b l) := by
    have hs := (bC.sum_repr (u j)).symm
    simpa only [bC, Algebra.TensorProduct.basis_apply] using hs
  have hL : κL ((1 : C) ⊗ₜ[k] (b j : X)) = ∑ l : J, bC.repr (u j) l ⊗ₜ[k] (b l : X) := by
    conv_lhs => rw [← hu j, hu_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LinearMap.map_smul]
    change bC.repr (u j) l • ((1 : C) ⊗ₜ[k] (b l : X)) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hR := congrArg (TensorProduct.comm k X C).symm (hL.symm.trans (hcomm (b j : X)))
  rw [LinearEquiv.symm_apply_apply] at hR
  rw [← hR, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [TensorProduct.comm_symm_tmul, Matrix.of_apply]

/-- The Betti-to-TauCeti cohomology comparison equals the inverse of the degreewise
`cochainModelComparison` equivalence. -/
theorem complexBettiToTauCeti_eq_symm_congr (T : TopCat.{0}) :
    complexBettiToTauCeti T =
      (DirectSum.congrLinearEquiv fun n =>
        (cochainModelComparison ℂ T n).symm.toLinearEquiv).symm := by
  apply LinearEquiv.ext
  intro x
  induction x using DirectSum.induction_on with
  | zero => simp
  | of r a =>
    rw [LinearEquiv.eq_symm_apply]
    change DirectSum.congrLinearEquiv (fun n => (cochainModelComparison ℂ T n).symm.toLinearEquiv)
      (DirectSum.congrLinearEquiv (fun n => (complexBettiCompare T n).symm)
        (DirectSum.of _ r a)) = DirectSum.of _ r a
    rw [DirectSum.coe_congrLinearEquiv, DirectSum.coe_congrLinearEquiv,
      DirectSum.lmap_of, DirectSum.lmap_of]
    congr 1
    exact ((cochainModelComparison ℂ T r).symm.toLinearEquiv).apply_symm_apply a
  | add a b ha hb => simp only [map_add, ha, hb]

/-- For a smooth projective complex variety `Z` of relative dimension `d`, any basis `w` of its
Hodge-class space admits a scalar extension matrix `A` for the restricted quantum Euler operator
with entries in the finite homogeneous subring `RZ` of `coefficientRings`. -/
theorem restrictedEuler_exists_matrix_in_RZ
    (Z : SmoothProjectiveComplexVariety)
    (AZ : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (d : ℕ) [SmoothOfRelativeDimension d Z.structureMap]
    (mZ sZ : ℕ) (hmZ : mZ ≤ sZ)
    (kZ : {i : Fin (sZ + 1) // mZ < i.val} → ℕ) (hkZ : ∀ i, 2 ≤ kZ i)
    (φH : Module.Basis (Fin (sZ + 1)) ℂ (hodgeClassSpaces Z).1.1)
    (degH : Fin (sZ + 1) → ℕ)
    (hφH : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Z p)),
      degH j = 2 * p ∧
        (φH j).val = DirectSum.of _ (2 * p)
          ((complexCoefficients Z.analyticPoint (2 * p)).1.1 a))
    (hunitH : (φH 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Z.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Z.analyticPoint))))
    (hdegH2 : ∀ i : Fin (sZ + 1), 1 ≤ i.val → i.val ≤ mZ → degH i = 2)
    (hdegHhigh : ∀ i : {i : Fin (sZ + 1) // mZ < i.val}, degH i.1 = 2 * kZ i)
    (LZ : ℕ)
    (bZ : Module.Basis (Fin (LZ + 1)) ℂ
      (⨁ k : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) k))
    (J : Type) [Fintype J]
    (w : Module.Basis J ℂ (hodgeClassSpaces Z).1.1) :
    letI : Z.scheme.Over (Spec (CommRingCat.of ℂ)) := OverClass.ofHom Z.structureMap
    letI : IsProper (Z.scheme ↘ Spec (CommRingCat.of ℂ)) :=
      show IsProper Z.structureMap from inferInstance
    letI : SmoothOfRelativeDimension d (Z.scheme ↘ Spec (CommRingCat.of ℂ)) :=
      show SmoothOfRelativeDimension d Z.structureMap from inferInstance
    let ringsZ := coefficientRings (F := ℂ) Z.scheme d AZ hAZ ℂ mZ sZ hmZ kZ hkZ
    let RZ := ↥ringsZ.finiteHomogeneous
    let high : ∀ i : Fin (sZ + 1), mZ < i.val → ∃ k : ℕ, 2 ≤ k ∧ degH i = 2 * k :=
      fun i hi => ⟨kZ ⟨i, hi⟩, hkZ ⟨i, hi⟩, hdegHhigh ⟨i, hi⟩⟩
    let κ := restrictedQuantumEulerOperator Z AZ hAZ sZ mZ hmZ φH degH hφH hunitH hdegH2 high
      LZ bZ
    ∃ A : Matrix J J RZ,
      IsScalarExtensionMatrix (k := ℂ) κ
        (fun i => complexPointULiftToBetti Z.over (w i).val) (A.map Subtype.val) := by
  classical
  let : Z.scheme.Over (Spec (CommRingCat.of ℂ)) := OverClass.ofHom Z.structureMap
  let : IsProper (Z.scheme ↘ Spec (CommRingCat.of ℂ)) :=
    show IsProper Z.structureMap from inferInstance
  let : SmoothOfRelativeDimension d (Z.scheme ↘ Spec (CommRingCat.of ℂ)) :=
    show SmoothOfRelativeDimension d Z.structureMap from inferInstance
  intro ringsZ RZ high κ
  let V := ⨁ k : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) k
  let M := ↥(effectiveNumericalCurveClasses Z.structureMap)
  let energy := energyOnEffectiveNumericalClasses Z.structureMap AZ
  let I := Option {i : Fin (sZ + 1) // mZ < i.val}
  let Cbar := TauCeti.NovikovSeries (MvPowerSeries I ℂ) M energy
  have : FiniteDimensional ℂ V := Module.Finite.of_basis bZ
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
  let bImg : Module.Basis J ℂ S' := w.map eB
  have hbImg : ∀ i : J, (bImg i : V) = complexPointULiftToBetti Z.over (w i).val := by
    intro i
    rw [Module.Basis.map_apply]
    rfl
  have hκinv := (scalarFirstEulerOperator_invariant Z AZ hAZ sZ mZ hmZ φH degH hφH
    hunitH hdegH2 high LZ bZ).1
  have hcomm := fun x : V =>
    scalarFirstEulerOperator_one_tmul Z AZ hAZ sZ mZ hmZ φH degH hφH
      hunitH hdegH2 high LZ bZ x
  obtain ⟨N, hN⟩ := exists_isScalarExtensionMatrix_of_baseChange_invariant S' bImg
    (scalarFirstEulerOperator Z AZ hAZ sZ mZ hmZ φH degH hφH hunitH hdegH2 high LZ bZ)
    κ hcomm hκinv
  have hN' : IsScalarExtensionMatrix (k := ℂ) κ
      (fun i => complexPointULiftToBetti Z.over (w i).val) N := by
    rw [isScalarExtensionMatrix_iff] at hN ⊢
    intro j
    simpa only [hbImg] using hN j
  have hent := (eulerEntriesRestricted Z AZ hAZ sZ mZ hmZ φH degH hφH hunitH hdegH2 high
    LZ bZ (hodgeClassSpaces Z).1.1 (Or.inl rfl) J w N hN').1
  have hdim_eq : TopologicalSpace.dim Z.scheme = d :=
    AlgebraicGeometry.SmoothOfRelativeDimension.dim_eq (f := Z.structureMap) d
  have hk_eq : (fun i : {i : Fin (sZ + 1) // mZ < i.val} =>
      Classical.choose (high i.val i.property)) = kZ := by
    funext i
    have hspec := (Classical.choose_spec (high i.val i.property)).2
    have h2 := hdegHhigh i
    omega
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Z.scheme)
      (Z.scheme ↘ Spec (CommRingCat.of ℂ)) :=
    show SmoothOfRelativeDimension (TopologicalSpace.dim Z.scheme) Z.structureMap from inferInstance
  have hfin_eq :
      ∀ {d₁ d₂ : ℕ}
        [SmoothOfRelativeDimension d₁ (Z.scheme ↘ Spec (CommRingCat.of ℂ))]
        [SmoothOfRelativeDimension d₂ (Z.scheme ↘ Spec (CommRingCat.of ℂ))]
        {k₁ k₂ : {i : Fin (sZ + 1) // mZ < i.val} → ℕ}
        (hk₁ : ∀ i, 2 ≤ k₁ i) (hk₂ : ∀ i, 2 ≤ k₂ i),
        d₁ = d₂ → k₁ = k₂ →
        (coefficientRings (F := ℂ) Z.scheme d₁ AZ hAZ ℂ mZ sZ hmZ k₁ hk₁).finiteHomogeneous =
          (coefficientRings (F := ℂ) Z.scheme d₂ AZ hAZ ℂ mZ sZ hmZ k₂ hk₂).finiteHomogeneous := by
    rintro d₁ _ _ _ k₁ _ hk₁ hk₂ rfl rfl
    rfl
  have hmem : ∀ l j, N l j ∈ ringsZ.finiteHomogeneous := by
    intro l j
    have hlj := hent l j
    have hsub_eq := hfin_eq (d₁ := TopologicalSpace.dim Z.scheme) (d₂ := d)
      (k₁ := fun i => Classical.choose (high i.val i.property)) (k₂ := kZ)
      (fun i => (Classical.choose_spec (high i.val i.property)).1) hkZ hdim_eq hk_eq
    exact hsub_eq ▸ hlj
  let A : Matrix J J RZ := Matrix.of fun l j => ⟨N l j, hmem l j⟩
  refine ⟨A, ?_⟩
  rw [isScalarExtensionMatrix_iff] at hN' ⊢
  intro j
  exact hN' j

end HodgeAtoms
