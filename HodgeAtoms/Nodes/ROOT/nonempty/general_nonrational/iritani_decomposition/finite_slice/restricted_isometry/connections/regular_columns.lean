module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.projected_cochain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.leibniz
public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false



local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι₀ ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q


open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Sing[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n
local notation "Ord[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (Y).over) ℂ
local notation "Cur[" Y "]" => effectiveNumericalCurveClasses (Y).structureMap

/-- Regular product rules transfer the two projected word derivatives to common columns. -/
theorem finiteSlice_regular_cochain_columns
    {V L J : Type} [AddCommGroup V] [Module ℂ V]
    (Xt X Z : SmoothProjectiveComplexVariety)
    [AddCommMonoid L] [LinearOrder J]
    {G : Σ' (carrier : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (carrier w)),
      ∀ w, Antitone (levels w)} {r : ℕ}
    (chamber allowed : L × ℤ → Prop) (wt deg : L × ℤ → ℤ) (θ : J → ℤ)
    (sub : L × ℤ → L × ℤ) (h0 : allowed 0) (hd : deg 0 = 0)
    (maps : FourierProjectionMaps G
      (fourierTargetPositivePiece (ComplexPoint Xt.over) L J chamber wt θ)
      (fourierTargetPositivePiece (ComplexPoint X.over) L J allowed deg θ)
      (fourierTargetPositivePiece (ComplexPoint Z.over) L J allowed deg θ) r)
    {A K IX IZ P : Type} [Ring A] [Algebra ℂ A] (R : AlgCat.{0} ℂ) [TopologicalSpace R]
    [Fintype K] [Fintype IX] [Fintype IZ]
    (e : A ≃ₐ[ℂ] R) (ι₀ : (IX ⊕ (Fin (r-1) × IZ)) ≃ K)
    (bT : Module.Basis K ℂ Ord[Xt]) (bX : Module.Basis IX ℂ Ord[X])
    (bZ : Module.Basis IZ ℂ Ord[Z])
    (l : P → L × ℤ) (m : P → J →₀ ℕ) (n : P → ℕ)
    (a : P → A → ℂ) (c : P → R →ₗ[ℂ] ℂ) (s : P → ℤ)
    (hc : ∀ p x, c p (e x) = s p • a p x)
    (et : Sing[Xt] ≃ₗ[ℂ] Ord[Xt]) (ex : Sing[X] ≃ₗ[ℂ] Ord[X]) (ez : Sing[Z] ≃ₗ[ℂ] Ord[Z])
    (bt : K → Sing[Xt]) (bx : IX → Sing[X]) (bz : IZ → Sing[Z])
    (hbt : ∀ i, et (bt i) = bT i) (hbx : ∀ i, ex (bx i) = bX i)
    (hbz : ∀ i, ez (bz i) = bZ i) :
    let I := IX ⊕ (Fin (r-1) × IZ)
    ∀ (M N : Module.End A (I → A)) (_ : IsUnit M) (ψ : I → K → R),
    let Ψ := N * Ring.inverse M
    let t (x : I → A) := ∑ k, e (x (ι₀.symm k)) ⊗ₜ[ℂ] bt k
    let u (x : I → A) := ∑ i, e (x (.inl i)) ⊗ₜ[ℂ] bx i
    let v (j : Fin (r-1)) (x : I → A) := ∑ i, e (x (.inr (j,i))) ⊗ₜ[ℂ] bz i
    (∀ i j, ψ i (ι₀ j) = e (Ψ (Pi.basisFun A I j) i)) →
    (∀ (x y : I → A) w f g h, LaurentFourierComparison maps sub {p | allowed p} deg θ w f g h →
      (∀ p, (f (l p) (m p)).coeff (n p) = s p • ∑ i, a p (x i) • bT (ι₀ i)) →
      (∀ p, (g (l p) (m p)).coeff (n p) = s p • ∑ i, a p (y (.inl i)) • bX i) →
      (∀ j p, (h j (l p) (m p)).coeff (n p) = s p • ∑ i, a p (y (.inr (j,i))) • bZ i) →
      Ψ x = y) →
    ∀ (d : {a : ℕ // 0 < a} → ℕ)
      (gr : ℤ × ZMod 2 → Submodule ℂ R) [GradedRing gr] [SupercommutativeAlgebra R gr]
      (U : ZMod 2 → Submodule ℂ R) [GradedAlgebra U] (F₀ : ℕ → Ideal R)
      {D : Type} [AddCommMonoid D] {z a₀ : R} {Q : D → R} {b : {k : ℕ // 0 < k} → R}
      (ops : LaurentConeBulkOperators R D d z a₀ Q b)
      (_ : ∀ i x, x ∈ U i → ops.parity x = (-1 : ℤ) ^ i.val • x)
      {Ξ : Type} (κT : Ξ → Sing[Xt]) (κX : Ξ → Sing[X]) (κZ : Ξ → Sing[Z])
      (χ : Ξ → D →+ ℂ) (ω : Ξ → ℂ),
  let up (Y : SmoothProjectiveComplexVariety) {L : ℕ}
      (φ : Module.Basis (Fin (L + 1)) ℚ
        (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
      (u : Fin (L + 1) → R) (star : (R ⊗[ℂ] Sing[Y]) →+ (R ⊗[ℂ] Sing[Y]) →+ (R ⊗[ℂ] Sing[Y]))
      (δ : R →ₗ[ℂ] R) (y : Sing[Y]) (x : R ⊗[ℂ] Sing[Y]) :=
    ((LinearMap.mulLeft ℂ z) ∘ₗ δ).rTensor Sing[Y] x +
      star ((1 : R) ⊗ₜ[ℂ] y + δ.rTensor Sing[Y]
        (∑ i, u i ⊗ₜ[ℂ] (quantumPoincareBasis Y φ).1 i)) x
  ∀ (LX : ℕ)
      (φXq : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
      (eXq : Fin (LX + 1) → ℕ)
      (hφXq : ∀ i, ∃ a, φXq i = DirectSum.of _ (eXq i) a)
      (hunitXq : φXq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint X.over))))
    (LT : ℕ)
      (φTq : Module.Basis (Fin (LT + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) n)))
      (eTq : Fin (LT + 1) → ℕ)
      (hφTq : ∀ i, ∃ a, φTq i = DirectSum.of _ (eTq i) a)
      (hunitTq : φTq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint Xt.over))))
    (LZ : ℕ)
      (φZq : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
      (eZq : Fin (LZ + 1) → ℕ)
      (hφZq : ∀ i, ∃ a, φZq i = DirectSum.of _ (eZq i) a)
      (hunitZq : φZq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint Z.over))))
    (cX : Multiplicative Cur[X] → R) (uX : Fin (LX + 1) → R)
    (mX : (R ⊗[ℂ] Sing[X]) →+ (R ⊗[ℂ] Sing[X]) →+ (R ⊗[ℂ] Sing[X]))
    (cT : Multiplicative Cur[Xt] → R) (uT : Fin (LT + 1) → R)
    (mT : (R ⊗[ℂ] Sing[Xt]) →+ (R ⊗[ℂ] Sing[Xt]) →+ (R ⊗[ℂ] Sing[Xt]))
    (cZ : Multiplicative Cur[Z] → R) (uZ : Fin (r - 1) → Fin (LZ + 1) → R)
    (mZ : Fin (r - 1) → (R ⊗[ℂ] Sing[Z]) →+ (R ⊗[ℂ] Sing[Z]) →+ (R ⊗[ℂ] Sing[Z])),
    finiteSliceRegularProduct R gr U F₀ X φXq eXq hφXq cX (uX) (mX) →
    (∀ ξ i, (quantumPoincareBasis X φXq).1.repr (κX ξ) i ≠ 0 → eXq i = 2) →
    finiteSliceRegularProduct R gr U F₀ Xt φTq eTq hφTq cT (uT) (mT) →
    (∀ ξ i, (quantumPoincareBasis Xt φTq).1.repr (κT ξ) i ≠ 0 → eTq i = 2) →
    (∀ j, finiteSliceRegularProduct R gr U F₀ Z φZq eZq hφZq cZ (uZ j) (mZ j)) →
    (∀ ξ i, (quantumPoincareBasis Z φZq).1.repr (κZ ξ) i ≠ 0 → eZq i = 2) →
    let read (i : I) (δ : R →ₗ[ℂ] R) (tt : Sing[Xt]) (xx : Sing[X]) (zz : Sing[Z]) :=
      ∃ (w : ℤ) (q : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w)
        (G.2.1 w) (G.2.2 w)).lim) (f : L × ℤ → (J →₀ ℕ) → Polynomial Ord[Xt]),
      FourierCoefficientReindex sub (maps.blowup w q).val f ∧
      (∀ p, tensorCoefficient et.toLinearMap (c p) ((TensorProduct.comm ℂ Sing[Xt] R).symm
        (up Xt φTq uT mT δ tt (t (M (Pi.basisFun A I i))))) = (f (l p) (m p)).coeff (n p)) ∧
      (∀ p, tensorCoefficient ex.toLinearMap (c p) ((TensorProduct.comm ℂ Sing[X] R).symm
        (up X φXq uX mX δ xx (u (N (Pi.basisFun A I i))))) = ((maps.base w q).val (l p) (m p)).coeff (n p)) ∧
      ∀ j p, tensorCoefficient ez.toLinearMap (c p) ((TensorProduct.comm ℂ Sing[Z] R).symm
        (up Z φZq (uZ j) (mZ j) δ zz (v j (N (Pi.basisFun A I i))))) =
          ((maps.center j w q).val (l p) (m p)).coeff (n p)
    (∀ i, (∀ n, read i (ops.bulkDerivative n) 0 0 0) ∧
      ∀ ξ, read i (ops.curveDerivation (χ ξ) (ω ξ)) (κT ξ) (κX ξ) (κZ ξ)) →
    let cols (δ : R →ₗ[ℂ] R) (t : Sing[Xt]) (x : Sing[X]) (y : Sing[Z]) :=
      ∀ k : K, ∃ v : K → R,
        up Xt φTq uT mT δ t (1 ⊗ₜ[ℂ] bt k) = ∑ k', v k' ⊗ₜ[ℂ] bt k' ∧
        up X φXq uX mX δ x (∑ i, ψ (.inl i) k ⊗ₜ[ℂ] bx i) =
          ∑ i, (∑ k', v k' * ψ (.inl i) k') ⊗ₜ[ℂ] bx i ∧
        ∀ j, up Z φZq (uZ j) (mZ j) δ y (∑ i, ψ (.inr (j,i)) k ⊗ₜ[ℂ] bz i) =
          ∑ i, (∑ k', v k' * ψ (.inr (j,i)) k') ⊗ₜ[ℂ] bz i
    (∀ n, cols (ops.bulkDerivative n) 0 0 0) ∧
    ∀ ξ, cols (ops.curveDerivation (χ ξ) (ω ξ)) (κT ξ) (κX ξ) (κZ ξ) := by
    intro I M N hM ψ Ψ t u v hψ graph d gr _ _ U _ F₀ D _ z a₀ Q b ops hp Ξ κT κX κZ χ ω up
      LX φXq eXq hφXq hunitXq LT φTq eTq hφTq hunitTq LZ φZq eZq hφZq hunitZq
      cX uX mX cT uT mT cZ uZ mZ hrX hx hrT ht hrZ hz read rd cols
    have pr := finiteSlice_projected_cochain_columns chamber allowed wt deg θ sub h0 hd maps
      e ι₀ bT bX bZ l m n a c s hc et ex ez bt bx bz hbt hbx hbz M N hM ψ hψ graph
    have lawT := finiteSlice_regular_leibniz R d gr U F₀ (Y := Xt) (φ := φTq) (deg := eTq) (hφ := hφTq) cT uT mT hrT ops hp κT χ ω
      ht
    have lawX := finiteSlice_regular_leibniz R d gr U F₀ (Y := X) (φ := φXq) (deg := eXq) (hφ := hφXq) cX uX mX hrX ops hp κX χ ω
      hx
    have lawZ := fun j => finiteSlice_regular_leibniz R d gr U F₀ (Y := Z) (φ := φZq) (deg := eZq) (hφ := hφZq) cZ (uZ j) (mZ j)
      (hrZ j) ops hp κZ χ ω hz
    constructor
    · intro n
      have t := lawT.1 n
      have u := lawX.1 n
      have v := fun j => (lawZ j).1 n
      exact pr (fun c => z * (ops.bulkDerivative n) c) (fun c => if Odd (d n) then ops.parity c else c)
        (up Xt φTq uT mT (ops.bulkDerivative n) 0) (up X φXq uX mX (ops.bulkDerivative n) 0)
        (fun j => up Z φZq (uZ j) (mZ j) (ops.bulkDerivative n) 0)
        t.1 u.1 (fun j => (v j).1) t.2.1 u.2.1 (fun j => (v j).2.1) (fun i => (rd i).1 n)
    · intro ξ
      have t := lawT.2 ξ
      have u := lawX.2 ξ
      have v := fun j => (lawZ j).2 ξ
      let δ := ops.curveDerivation (χ ξ) (ω ξ)
      exact pr (fun c => z * δ c) id
        (up Xt φTq uT mT δ (κT ξ)) (up X φXq uX mX δ (κX ξ))
        (fun j => up Z φZq (uZ j) (mZ j) δ (κZ ξ))
        t.1 u.1 (fun j => (v j).1) t.2.1 u.2.1 (fun j => (v j).2.1) (fun i => (rd i).2 ξ)

end HodgeAtoms
