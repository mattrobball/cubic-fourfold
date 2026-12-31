module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.base_change_charpoly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.scalar_first_operator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.transported_hodge_spaces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.euler_invariance
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.NovikovSeries.Multiplication
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.scalar_first_operator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.transported_hodge_spaces.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.charpoly_of_matrix
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Basis.Basic

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical BigOperators ContDiff Manifold

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

section

attribute [local irreducible] scalarFirstEulerOperator restrictedQuantumEulerOperator
attribute [local irreducible] transportedHodgeSpaces baseChangeCharpoly
attribute [local irreducible] hodgeClassSpaces complexPointULiftToBetti
attribute [local irreducible] energyOnEffectiveNumericalClasses

set_option cleanup.letToHave false in
/-- The characteristic polynomial of the scalar-first Euler operator on the
weight-two Hodge space has the expected degree and zero-curve coefficient weights. -/
theorem baseHodgeCharpolyZeroCurveWeight
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (k : {i : Fin (s + 1) // m < i.val} → ℕ)
    (hk : ∀ i, deg i.1 = 2 * k i) :
    let IY := Option {i : Fin (s + 1) // m < i.val}
    let MY := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let energy := energyOnEffectiveNumericalClasses Y.structureMap A
    let R := TauCeti.NovikovSeries (MvPowerSeries IY ℂ) MY energy
    letI : FiniteDimensional ℂ (⨁ n : ℕ,
      Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) := Module.Finite.of_basis e
    let U := (transportedHodgeSpaces Y).2
    let κ := scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    let hκ := (scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e).2
    let g := baseChangeCharpoly (K := ℂ) (R := R) U κ hκ
    let d := Module.finrank ℂ U
    g.Monic ∧ g.natDegree = d ∧
      ∀ (j : ℕ) (ex : IY →₀ ℕ), j < d → MvPowerSeries.coeff ex ((g.coeff j).coeff 0) ≠ 0 →
        2 * (ex none : ℤ) +
          ∑ i : {i : Fin (s + 1) // m < i.val}, (2 - 2 * (k i : ℤ)) * (ex (some i) : ℤ) =
            2 * ((d - j : ℕ) : ℤ) := by
  intro IY MY energy R U κ hκ g d
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  let HC' : ℕ → Type := fun r =>
    ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op T))
  let X : Type := ⨁ r : ℕ, HC' r
  let Ybet : Type := ⨁ n : ℕ, Singular.Cohomology ℂ T n
  let W : Submodule ℂ X := (hodgeClassSpaces Y).1.2
  let toX : X ≃ₗ[ℂ] Ybet := complexPointULiftToBetti Y.over
  have hUmap : U = W.map toX.toLinearMap := congrArg Prod.snd (transportedHodgeSpaces_eq Y)
  let dY := TopologicalSpace.dim Y.scheme
  have : SmoothOfRelativeDimension dY Y.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
  have : IsManifold 𝓘(ℝ, Fin dY → ℂ) ∞ Y.analyticPoint :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin dY → ℂ) ∞ Y.analyticPoint)
  have hV : W = ⨆ (p : ℕ) (q : ℕ) (_ : p = q + 2),
      (hodgeComponentULift (E := Fin dY → ℂ) Y.analyticPoint p q).map
        (DirectSum.lof ℂ ℕ HC' (p + q)) :=
    (hodgeClassSpaces Y).property.2.2.2.2.2
  let S : Set W := {x : W | ∃ n : ℕ,
    (x : X) ∈ LinearMap.range (DirectSum.lof ℂ ℕ HC' n)}
  have hpiece_le : ∀ (p q : ℕ) (hpq : p = q + 2),
      (hodgeComponentULift (E := Fin dY → ℂ) Y.analyticPoint p q).map
        (DirectSum.lof ℂ ℕ HC' (p + q)) ≤
      Submodule.map W.subtype (Submodule.span ℂ S) := by
    intro p q hpq
    rintro z ⟨t0, ht0, rfl⟩
    have hzW : DirectSum.lof ℂ ℕ HC' (p + q) t0 ∈ W := by
      rw [hV]
      exact Submodule.mem_iSup_of_mem p
        (Submodule.mem_iSup_of_mem q
          (Submodule.mem_iSup_of_mem hpq (Submodule.mem_map.mpr ⟨t0, ht0, rfl⟩)))
    refine Submodule.mem_map.mpr ⟨⟨DirectSum.lof ℂ ℕ HC' (p + q) t0, hzW⟩, ?_, rfl⟩
    exact Submodule.subset_span (show (⟨DirectSum.lof ℂ ℕ HC' (p + q) t0, hzW⟩ : W) ∈ S from
      ⟨p + q, ⟨t0, rfl⟩⟩)
  have hspanS : Submodule.span ℂ S = ⊤ := by
    refine le_antisymm le_top ?_
    intro x _
    have hxW : (x : X) ∈ ⨆ (p : ℕ) (q : ℕ) (_ : p = q + 2),
        (hodgeComponentULift (E := Fin dY → ℂ) Y.analyticPoint p q).map
          (DirectSum.lof ℂ ℕ HC' (p + q)) :=
      hV ▸ x.2
    have hle : (⨆ (p : ℕ) (q : ℕ) (_ : p = q + 2),
        (hodgeComponentULift (E := Fin dY → ℂ) Y.analyticPoint p q).map
          (DirectSum.lof ℂ ℕ HC' (p + q))) ≤
        Submodule.map W.subtype (Submodule.span ℂ S) :=
      iSup_le fun p => iSup_le fun q => iSup_le fun hpq => hpiece_le p q hpq
    have hmem := hle hxW
    rw [Submodule.mem_map] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    have hyx' : y = x := Subtype.ext hyx
    simpa [hyx'] using hy
  obtain ⟨t, htS, htspan, htli⟩ := exists_linearIndependent ℂ S
  have hspan_t : Submodule.span ℂ t = ⊤ := htspan.trans hspanS
  let bW : Module.Basis t ℂ W := Module.Basis.mk htli (by rw [Subtype.range_coe, hspan_t])
  have hfinY : Module.Finite ℂ Ybet := Module.Finite.of_basis e
  have hfinX : Module.Finite ℂ X := Module.Finite.equiv (e := toX.symm)
  have hfinW : Module.Finite ℂ W := Submodule.finiteDimensional_of_le (le_top : W ≤ ⊤)
  have hfint : Finite t := htli.finite
  let : Fintype t := Fintype.ofFinite t
  have hdJ_exists : ∀ i : t, ∃ (n : ℕ) (x : HC' n), (bW i : X) = DirectSum.of HC' n x := by
    intro i
    obtain ⟨n, x, hx⟩ := htS i.property
    refine ⟨n, x, ?_⟩
    have hbWi : (bW i : X) = (i : X) := by simp [bW]
    rw [hbWi, ← hx, DirectSum.lof_eq_of]
  choose dJ hdJ using hdJ_exists
  let toWU : W →ₗ[ℂ] U :=
    { toFun := fun w => ⟨toX (w : X), by
        rw [hUmap]
        exact Submodule.mem_map.mpr ⟨w, w.2, rfl⟩⟩
      map_add' := fun x y => by
        apply Subtype.ext
        simp only [Submodule.coe_add, map_add]
      map_smul' := fun c x => by
        apply Subtype.ext
        simp only [Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply] }
  have h_inj : Function.Injective toWU := by
    intro x y hxy
    apply Subtype.ext
    exact toX.injective (congrArg Subtype.val hxy)
  have h_surj : Function.Surjective toWU := by
    intro u
    have hu : (u : Ybet) ∈ W.map toX.toLinearMap := hUmap ▸ u.2
    rw [Submodule.mem_map] at hu
    obtain ⟨w, hw, hwu⟩ := hu
    refine ⟨⟨w, hw⟩, ?_⟩
    apply Subtype.ext
    exact hwu
  let eWU : W ≃ₗ[ℂ] U := LinearEquiv.ofBijective toWU ⟨h_inj, h_surj⟩
  let bU : Module.Basis t ℂ U := bW.map eWU
  have hbU : ∀ j : t, (bU j : Ybet) = toX (bW j : X) := fun j => rfl
  let B : Module.Basis t R (R ⊗[ℂ] U) := Module.Basis.baseChange R bU
  let eBC := Submodule.toBaseChange.toLinearEquiv R U
  let N : Matrix t t R := fun l j =>
    B.repr (eBC.symm ⟨κ ((1 : R) ⊗ₜ[ℂ] (bU j : Ybet)),
      hκ ((1 : R) ⊗ₜ[ℂ] (bU j : Ybet))
        (Submodule.tmul_mem_baseChange_of_mem (1 : R) (bU j).2)⟩) l
  have hBl : ∀ l : t, (eBC (B l) : R ⊗[ℂ] Ybet) = (1 : R) ⊗ₜ[ℂ] (bU l : Ybet) := by
    intro l
    simp [B, eBC]
  have hscalar_eq : ∀ j : t, κ ((1 : R) ⊗ₜ[ℂ] (bU j : Ybet)) =
      ∑ l : t, N l j ⊗ₜ[ℂ] (bU l : Ybet) := by
    intro j
    let z : R ⊗[ℂ] U := eBC.symm ⟨κ ((1 : R) ⊗ₜ[ℂ] (bU j : Ybet)),
      hκ ((1 : R) ⊗ₜ[ℂ] (bU j : Ybet))
        (Submodule.tmul_mem_baseChange_of_mem (1 : R) (bU j).2)⟩
    have hz : eBC z = ⟨κ ((1 : R) ⊗ₜ[ℂ] (bU j : Ybet)),
      hκ ((1 : R) ⊗ₜ[ℂ] (bU j : Ybet))
        (Submodule.tmul_mem_baseChange_of_mem (1 : R) (bU j).2)⟩ :=
      eBC.apply_symm_apply _
    have hsum : z = ∑ l : t, (N l j) • (B l) := (B.sum_repr z).symm
    have hstep : (eBC (∑ l : t, (N l j) • (B l)) : R ⊗[ℂ] Ybet) =
        ∑ l : t, N l j ⊗ₜ[ℂ] (bU l : Ybet) := by
      simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hBl l]
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    calc κ ((1 : R) ⊗ₜ[ℂ] (bU j : Ybet))
        = (eBC z : R ⊗[ℂ] Ybet) := congrArg Subtype.val hz.symm
      _ = (eBC (∑ l : t, (N l j) • (B l)) : R ⊗[ℂ] Ybet) := by rw [hsum]
      _ = ∑ l : t, N l j ⊗ₜ[ℂ] (bU l : Ybet) := hstep
  have hgEq : g = N.charpoly :=
    baseChangeCharpoly_eq_matrix_charpoly (K := ℂ) (R := R) U κ hκ bU N hscalar_eq
  let κres := restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
  have hres : IsScalarExtensionMatrix (k := ℂ) κres (fun j : t => toX (bW j : X)) N := by
    intro j
    have h1 : κ ((1 : R) ⊗ₜ[ℂ] (bU j : Ybet)) =
        TensorProduct.comm ℂ Ybet R (κres ((bU j : Ybet) ⊗ₜ[ℂ] (1 : R))) :=
      scalarFirstEulerOperator_one_tmul Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
        (bU j : Ybet)
    have h2 : TensorProduct.comm ℂ Ybet R (κres ((bU j : Ybet) ⊗ₜ[ℂ] (1 : R))) =
        ∑ l : t, N l j ⊗ₜ[ℂ] (bU l : Ybet) :=
      h1.symm.trans (hscalar_eq j)
    have h3 : (TensorProduct.comm ℂ Ybet R).symm (∑ l : t, N l j ⊗ₜ[ℂ] (bU l : Ybet)) =
        ∑ l : t, (bU l : Ybet) ⊗ₜ[ℂ] N l j := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => TensorProduct.comm_symm_tmul ℂ Ybet R _ _
    calc κres (toX (bW j : X) ⊗ₜ[ℂ] (1 : R))
        = κres ((bU j : Ybet) ⊗ₜ[ℂ] (1 : R)) := by rw [hbU j]
      _ = (TensorProduct.comm ℂ Ybet R).symm
            (TensorProduct.comm ℂ Ybet R (κres ((bU j : Ybet) ⊗ₜ[ℂ] (1 : R)))) :=
          ((TensorProduct.comm ℂ Ybet R).symm_apply_apply _).symm
      _ = (TensorProduct.comm ℂ Ybet R).symm (∑ l : t, N l j ⊗ₜ[ℂ] (bU l : Ybet)) := by
          rw [h2]
      _ = ∑ l : t, (bU l : Ybet) ⊗ₜ[ℂ] N l j := h3
      _ = ∑ l : t, toX (bW l : X) ⊗ₜ[ℂ] N l j := by
          refine Finset.sum_congr rfl fun l _ => by rw [hbU l]
  have hentries := eulerEntriesRestricted Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
  obtain ⟨_, _, hgrade⟩ := hentries W (Or.inr rfl) t bW N hres
  obtain ⟨_, hcharGrade⟩ := hgrade dJ hdJ
  have hd : d = Fintype.card t := Module.finrank_eq_card_basis bU
  have : Nontrivial R := inferInstance
  have hmonic : g.Monic := by
    rw [hgEq]
    exact Matrix.charpoly_monic N
  have hdegG : g.natDegree = d := by
    rw [hgEq, Matrix.charpoly_natDegree_eq_dim]
    exact hd.symm
  have hkchoose : ∀ r : {i : Fin (s + 1) // m < i.val},
      Classical.choose (hdeg r.1 r.2) = k r := by
    intro r
    have h1 := (Classical.choose_spec (hdeg r.1 r.2)).2
    have h2 := hk r
    omega
  have hweight_eq : ∀ ex : IY →₀ ℕ,
      (2 * (ex none : ℤ) + ∑ r : {i : Fin (s + 1) // m < i.val},
        (2 - 2 * (k r : ℤ)) * (ex (some r) : ℤ)) =
      (2 * (ex none : ℤ) + ∑ r : {i : Fin (s + 1) // m < i.val},
        (2 - 2 * ((Classical.choose (hdeg r.1 r.2) : ℕ) : ℤ)) * (ex (some r) : ℤ)) := by
    intro ex
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hkchoose r]
  refine ⟨hmonic, hdegG, ?_⟩
  intro j ex hj hne
  have hcard : Fintype.card t = d := hd.symm
  have hi : d - j ≤ Fintype.card t := by omega
  have hw := hcharGrade (d - j) hi
  have hidx : Fintype.card t - (d - j) = j := by omega
  rw [hidx] at hw
  have hchar_eq : ∀ {d₁ d₂ : DecidableEq t} {f₁ f₂ : Fintype t},
      @Matrix.charpoly R _ t d₁ f₁ N = @Matrix.charpoly R _ t d₂ f₂ N := by
    intro d₁ d₂ f₁ f₂
    cases Subsingleton.elim d₁ d₂
    cases Subsingleton.elim f₁ f₂
    rfl
  rw [TauCeti.NovikovSeries.mem_gradeByCoeff] at hw
  have h0 := hw 0
  dsimp only at h0
  have hvar : (2 * (ex none : ℤ) + ∑ r : {i : Fin (s + 1) // m < i.val},
      (2 - 2 * ((Classical.choose (hdeg r.1 r.2) : ℕ) : ℤ)) * (ex (some r) : ℤ)) =
      2 * ((d - j : ℕ) : ℤ) := by
    by_contra hneVar
    have hmem := (Submodule.mem_iInf _).mp h0 ⟨ex, by
      intro h
      erw [AddMonoidHom.map_zero] at h
      rw [mul_zero, sub_zero] at h
      exact hneVar h⟩
    have hzero_N := LinearMap.mem_ker.mp hmem
    rw [hchar_eq (d₂ := inferInstance) (f₂ := inferInstance), ← hgEq] at hzero_N
    exact hne hzero_N
  rw [hweight_eq ex]
  exact hvar

end

end HodgeAtoms
