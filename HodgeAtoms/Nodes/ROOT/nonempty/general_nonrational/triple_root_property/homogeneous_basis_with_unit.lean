module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.total_cohomology_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped ContDiff DirectSum Manifold TensorProduct

namespace HodgeAtoms

/-- A finite homogeneous rational Hodge basis of the ambient Hodge class space, with the
degree-zero unit as its only degree-zero member. -/
@[blueprint "ROOT.nonempty.general_nonrational.triple_root_property.homogeneous_basis_with_unit"]
theorem existsHomogeneousHodgeBasisWithUnit
    (Y : SmoothProjectiveComplexVariety) [ConnectedSpace Y.scheme] :
    ∃ (ι : Type) (hι : Fintype ι)
      (φ : Module.Basis ι ℂ (hodgeClassSpaces Y).1.1)
      (p : ι → ℕ)
      (hφ : ∀ i, ∃ (a : HodgeStructure.Pure.hodgeClasses (p i)
          (pureHodgeStructureDegree Y (p i))),
        (φ i).val = DirectSum.of _ (2 * p i)
          ((complexCoefficients Y.analyticPoint (2 * p i)).1.1 a))
      (i₀ : ι)
      (hunit : (φ i₀).val = DirectSum.of _ 0
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
          (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
            (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint)))),
      ∀ i, p i = 0 ↔ i = i₀ := by
  classical
  let HC : ℕ → Type := fun n =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj
        (Opposite.op (TopCat.of Y.analyticPoint))
  letI : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
  have htotal : FiniteDimensional ℂ (DirectSum ℕ HC) := by
    obtain ⟨L, ⟨e⟩⟩ := exists_total_cohomology_basis Y
    letI : Module.Finite ℂ
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
      Module.Finite.of_basis e
    letI : Y.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨Y.structureMap⟩
    letI : IsGrothendieckProjective (Y.scheme ↘ Spec (CommRingCat.of ℂ)) :=
      _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
    exact Module.Finite.equiv (complexPointULiftToBetti Y.over).symm
  letI : FiniteDimensional ℂ (DirectSum ℕ HC) := htotal
  letI : FiniteDimensional ℂ (hodgeClassSpaces Y).1.1 := inferInstance
  obtain ⟨ι, b, hb⟩ := (hodgeClassSpaces Y).2.2.1
  have hι : Finite ι := Module.Finite.finite_basis b
  letI : Fintype ι := Fintype.ofFinite ι
  let A := (hodgeClassSpaces Y).1.1
  let HQ : ℕ → Type := fun n =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj
        (Opposite.op (TopCat.of Y.analyticPoint))
  let j : ∀ n : ℕ, HQ n →ₗ[ℚ] HC n :=
    fun n => (complexCoefficients Y.analyticPoint n).1.1
  let pure : ∀ p : ℕ, HodgeStructure.Pure (HQ (2 * p)) (2 * p) := fun p =>
    (pureHodgeStructureDegree Y p)
  let Hdg : ∀ p : ℕ, Submodule ℚ (HQ (2 * p)) := fun p =>
    HodgeStructure.Pure.hodgeClasses p (pure p)
  let gradedA : ∀ p : ℕ, Submodule ℂ (HC (2 * p)) := fun p =>
    Submodule.span ℂ (Set.range fun x : Hdg p => j (2 * p) x)
  have hAeq : A = ⨆ p : ℕ,
      (gradedA p).map (DirectSum.lof ℂ ℕ HC (2 * p)) :=
    (hodgeClassSpaces Y).2.1
  let unit : HC 0 :=
    (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
      (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
        (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint)))
  obtain ⟨xunit, hxunit⟩ := (hodgeClassSpaces Y).2.2.2.1
  have hxunit' : (complexCoefficients Y.analyticPoint 0).1.1 xunit = unit := hxunit
  have hunitA : DirectSum.lof ℂ ℕ HC 0 unit ∈ A := by
    rw [hAeq]
    apply Submodule.mem_iSup_of_mem 0
    rw [Submodule.mem_map]
    refine ⟨j 0 xunit, Submodule.subset_span ⟨xunit, rfl⟩, ?_⟩
    exact congrArg (DirectSum.lof ℂ ℕ HC 0) hxunit
  let v : A := ⟨DirectSum.lof ℂ ℕ HC 0 unit, hunitA⟩
  have hunitNe : unit ≠ 0 := by
    let d := TopologicalSpace.dim Y.scheme
    letI : SmoothOfRelativeDimension d Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
    letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
    obtain ⟨_, _, hne⟩ := singularHodgeUnitULift (E := Fin d → ℂ) Y.analyticPoint
    exact hne
  have hv : v ≠ 0 := by
    intro hv
    have hz : DirectSum.lof ℂ ℕ HC 0 unit = 0 := congrArg Subtype.val hv
    apply hunitNe
    apply (DirectSum.of_injective (β := HC) 0)
    change DirectSum.lof ℂ ℕ HC 0 unit = DirectSum.lof ℂ ℕ HC 0 0
    simpa using hz
  let S : Set A := Set.range b ∪ {v}
  let I : Set A := Set.range (fun _ : Unit => v)
  have hIS : I ⊆ S := by
    rintro x ⟨⟨⟩, rfl⟩
    exact Set.mem_union_right _ (Set.mem_singleton _)
  have hs : LinearIndepOn ℂ id I := by
    have hli : LinearIndependent ℂ (fun _ : Unit => v) :=
      LinearIndependent.of_subsingleton () hv
    exact hli.linearIndepOn_id
  let B : Set A := hs.extend hIS
  have hBli : LinearIndepOn ℂ id B := hs.linearIndepOn_extend hIS
  have hBt : B ⊆ S := hs.extend_subset hIS
  have hsB : I ⊆ B := hs.subset_extend hIS
  have hSspan : ⊤ ≤ Submodule.span ℂ S := by
    calc
      ⊤ = Submodule.span ℂ (Set.range b) := b.span_eq.symm
      _ ≤ Submodule.span ℂ S := Submodule.span_mono (by
        intro x hx
        exact Set.mem_union_left _ hx)
  have hBspan : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : B → A)) := by
    rw [Subtype.range_coe]
    exact hSspan.trans (Submodule.span_le.mpr (hs.subset_span_extend hIS))
  let e : Module.Basis B ℂ A := Module.Basis.mk hBli.linearIndependent hBspan
  have he : ∀ i, e i = i := fun i => by simp [e]
  let i₀ : B := ⟨v, hsB ⟨(), rfl⟩⟩
  have hei₀ : e i₀ = v := he i₀
  letI : PathConnectedSpace (TopCat.of Y.analyticPoint) := by
    have hconn := complexPoint_connectedSpace Y.over
    exact (AlgebraicGeometry.ComplexPoint.pathConnectedSpace_iff_connectedSpace
      (X := Y.over)).2 hconn
  let x₀ : TopCat.of Y.analyticPoint := Classical.choice inferInstance
  have hscalar (x : HC 0) : ∃ c : ℂ, x = c • unit := by
    let e₀ := (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
      (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1
    have hunit' : e₀.toLinearEquiv unit =
        TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint) :=
      LinearEquiv.apply_symm_apply e₀.toLinearEquiv _
    have hzero := TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne
      x₀ (e₀.toLinearEquiv x)
    let c := TauCeti.singularCohomologyZeroEval x₀ (e₀.toLinearEquiv x)
    refine ⟨c, ?_⟩
    apply e₀.toLinearEquiv.injective
    calc
      e₀.toLinearEquiv x = c • TopCat.singularCohomologyZeroOne
          (k := ℂ) (TopCat.of Y.analyticPoint) := by simpa [c] using hzero
      _ = c • e₀.toLinearEquiv unit := by rw [hunit']
      _ = e₀.toLinearEquiv (c • unit) := (e₀.toLinearEquiv.map_smul c unit).symm
  have hrep : ∀ i : B, ∃ q : ℕ,
      ∃ a : HodgeStructure.Pure.hodgeClasses q (pureHodgeStructureDegree Y q),
        (e i).val = DirectSum.of _ (2 * q)
          ((complexCoefficients Y.analyticPoint (2 * q)).1.1 a) := by
    intro i
    rcases hBt i.2 with hi | hi
    · obtain ⟨k, hk⟩ := hi
      obtain ⟨q, a, ha⟩ := hb k
      refine ⟨q, a, ?_⟩
      calc
        (e i).val = (b k).val := by
          exact (congrArg (fun z : A => z.val) (he i)).trans
            (congrArg (fun z : A => z.val) hk.symm)
        _ = DirectSum.lof ℂ ℕ HC (2 * q)
            ((complexCoefficients Y.analyticPoint (2 * q)).1.1 a) := ha
        _ = DirectSum.of _ (2 * q)
            ((complexCoefficients Y.analyticPoint (2 * q)).1.1 a) := rfl
    · have hik : (i : A) = v := by simpa only [Set.mem_singleton_iff] using hi
      refine ⟨0, xunit, ?_⟩
      calc
        (e i).val = DirectSum.lof ℂ ℕ HC 0 unit := by
          rw [he i, hik]
        _ = DirectSum.of _ 0 ((complexCoefficients Y.analyticPoint 0).1.1 xunit) := by
          rw [← hxunit']
          rfl
  let p : B → ℕ := fun i => if i = i₀ then 0 else (hrep i).choose
  have hφ : ∀ i, ∃ (a : HodgeStructure.Pure.hodgeClasses (p i)
      (pureHodgeStructureDegree Y (p i))),
      (e i).val = DirectSum.of _ (2 * p i)
        ((complexCoefficients Y.analyticPoint (2 * p i)).1.1 a) := by
    intro i
    by_cases hi : i = i₀
    · subst i
      have hp : p i₀ = 0 := by simp [p]
      rw [hp]
      refine ⟨xunit, ?_⟩
      calc
        (e i₀).val = DirectSum.lof ℂ ℕ HC 0 unit := by
          change (e i₀).val = (v : A).val
          exact congrArg (fun z : A => z.val) hei₀
        _ = DirectSum.of _ 0 ((complexCoefficients Y.analyticPoint 0).1.1 xunit) := by
          rw [← hxunit']
          rfl
    · obtain ⟨a, ha⟩ := (hrep i).choose_spec
      have hp : p i = (hrep i).choose := by simp [p, hi]
      rw [hp]
      exact ⟨a, ha⟩
  have hunit : (e i₀).val = DirectSum.of _ 0 unit := by
    change (e i₀).val = DirectSum.lof ℂ ℕ HC 0 unit
    exact congrArg (fun z : A => z.val) hei₀
  have hzeroAux (i : B) (hne : i ≠ i₀) (q : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses q (pureHodgeStructureDegree Y q))
      (ha : (e i).val = DirectSum.of _ (2 * q)
        ((complexCoefficients Y.analyticPoint (2 * q)).1.1 a))
      (hq : q = 0) : False := by
    cases q with
    | zero =>
      obtain ⟨c, hc⟩ := hscalar ((complexCoefficients Y.analyticPoint 0).1.1 a)
      have hEq : e i = c • e i₀ := by
        apply Subtype.ext
        change (e i).val = c • (e i₀).val
        rw [ha, hunit, ← DirectSum.of_smul]
        exact congrArg (fun z : HC 0 => DirectSum.of _ 0 z) hc
      have hrepr := congrArg e.repr hEq
      simp only [map_smul, Module.Basis.repr_self] at hrepr
      have hcoord := congrArg (fun f => f i) hrepr
      simp [hne] at hcoord
    | succ q => simp at hq
  have hzero : ∀ i, p i = 0 ↔ i = i₀ := by
    intro i
    constructor
    · intro hip
      by_contra hne
      have hq : (hrep i).choose = 0 := by simpa [p, hne] using hip
      obtain ⟨a, ha⟩ := (hrep i).choose_spec
      exact hzeroAux i hne _ a ha hq
    · intro hi
      subst i
      simp [p]
  exact ⟨B, inferInstance, e, p, hφ, i₀, hunit, hzero⟩

end HodgeAtoms
