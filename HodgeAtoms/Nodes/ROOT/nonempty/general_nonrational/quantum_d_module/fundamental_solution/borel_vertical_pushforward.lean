module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.def.iritani.master_equivariant_numerical_group.api
public import HodgeAtoms.Nodes.def.iritani.borel_global_gysin_lam_exact
import HodgeAtoms.Nodes.def.iritani.borel_global_gysin_del_exact
import HodgeAtoms.Nodes.def.iritani.borel_gysin_global.api
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_stage_component
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin.api
public import HodgeAtoms.Nodes.def.iritani.master_equivariant_numerical_group
public import Mathlib.LinearAlgebra.Basis.Defs
public import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.degree_rational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import Other.AlgebraicTopology.Singular.SupportNaturality
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Homotopy.Basic

public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- The algebraic fibre inclusion agrees with the marked orbit representative. -/
theorem borelFibre_marked {s : ℕ} {U X B : Over S} [MulAction ℂˣ (ComplexPoint X)]
    {Y : Over B.left} {π : U ⟶ B} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    {coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ))}
    {eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s}
    {eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X) s}
    (h : BorelAssociatedBundleChart s U X B Y π cover coordinates eB eY)
    (w : ComplexPoint U) (x : ComplexPoint X) :
    let p := fun w : ComplexPoint U => (Over.homMk (X.hom ≫ w.left) (by
      rw [Category.assoc, w.w]; exact Category.comp_id _) : X ⟶ U)
    let j := fun w => lift (p w) (𝟙 X) ≫ cover
    eY (Point.continuousMap (j w) x) = TauCeti.BalancedProduct.mk ℂˣ (coordinates w) x := by
  intro p j
  have hm := ((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp h).2 w
  refine Eq.trans ?_ (hm.2 x)
  have hx : x ≫ p w = w := by
    apply Over.OverMorphism.ext
    change x.left ≫ X.hom ≫ w.left = w.left
    rw [← Category.assoc, x.w]
    exact Category.id_comp _
  change eY (x ≫ lift (p w) (𝟙 X) ≫ cover) = eY (lift w x ≫ cover)
  rw [← Category.assoc, comp_lift, hx, Category.comp_id]

/-- The path in the punctured coordinate space moves one marked fibre to the other. -/
theorem borelFibre_homotopic {s : ℕ} {U X B : Over S} [MulAction ℂˣ (ComplexPoint X)]
    {Y : Over B.left} {π : U ⟶ B} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    {coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ))}
    {eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s}
    {eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X) s}
    (h : BorelAssociatedBundleChart s U X B Y π cover coordinates eB eY)
    (u v : ComplexPoint U) :
    let p := fun w : ComplexPoint U => (Over.homMk (X.hom ≫ w.left) (by
      rw [Category.assoc, w.w]; exact Category.comp_id _) : X ⟶ U)
    let j := fun w => lift (p w) (𝟙 X) ≫ cover
    (Point.continuousMap (j u)).Homotopic (Point.continuousMap (j v)) := by
  intro p j
  let E := Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ)
  have hdim : 1 < Module.finrank ℝ (Fin (s+1) → ℂ) := by
    rw [Module.finrank_pi_fintype ℝ (M := fun _ : Fin (s+1) => ℂ)]
    simp [Complex.finrank_real_complex]
    omega
  let : PathConnectedSpace E := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank hdim) 0)
  let γ := PathConnectedSpace.somePath (coordinates u) (coordinates v)
  have hj (w : ComplexPoint U) (x : ComplexPoint X) :
      eY.symm (TauCeti.BalancedProduct.mk ℂˣ (coordinates w) x) =
        Point.continuousMap (j w) x := by
    apply eY.injective
    exact (eY.apply_symm_apply _).trans (borelFibre_marked h w x).symm
  refine ⟨{ toFun := fun z => eY.symm (TauCeti.BalancedProduct.mk ℂˣ (γ z.1) z.2)
            continuous_toFun := ?_
            map_zero_left := fun x => by rw [γ.source]; exact hj u x
            map_one_left := fun x => by rw [γ.target]; exact hj v x }⟩
  have hm : Continuous (fun z : E × ComplexPoint X =>
      TauCeti.BalancedProduct.mk ℂˣ z.1 z.2) := continuous_quotient_mk'
  exact eY.symm.continuous.comp (hm.comp
    ((γ.continuous.comp continuous_fst).prodMk continuous_snd))

/-- A homotopy identifies pulled-back Chern classes, hence degrees against all cycles. -/
theorem numericalPushforward_eq_of_homotopic {X Y : Over S}
    [IsIntegral X.left] [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ S)] [IsProper Y.hom]
    (m n : ℕ) [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension n Y.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (f g : X ⟶ Y) [IsProper f.left] [IsProper g.left]
    (h : (Point.continuousMap f).Homotopic (Point.continuousMap g)) :
    properNumericalCurvePushforward f.left f.w = properNumericalCurvePushforward g.left g.w := by
  obtain ⟨H⟩ := h
  have hmap := AlgebraicTopology.Singular.cohomologyMap_eq_of_homotopy ℤ 2
    (f := TopCat.ofHom (Point.continuousMap f)) (g := TopCat.ofHom (Point.continuousMap g)) H
  apply AddMonoidHom.ext
  intro d
  induction d using QuotientAddGroup.induction_on with
  | _ z =>
    rw [properNumericalCurvePushforward_mk, properNumericalCurvePushforward_mk]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    apply AddSubgroup.mem_iInf.mpr
    intro L
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero,
      oneCyclePairing_pushforward f.left f.w, oneCyclePairing_pushforward g.left g.w]
    have hc := (algebraicLineBundleFirstChernClass_pullback X Y m n f L).symm
    rw [hmap, algebraicLineBundleFirstChernClass_pullback X Y m n g L] at hc
    have hdeg := numericalPairingDegreeRational X m
    dsimp only at hdeg
    apply Int.cast_injective (α := ℚ)
    rw [← hdeg, ← hdeg, hc]

/-- A polynomial basis forces the Gysin boundary to vanish, so every positive-degree
fibre class lifts at every finite stage. -/
theorem borelFibre_surjective_of_basis (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s k L : ℕ) :
    let H := BorelCohomologyRing Z ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda Z ℂ)).toRingHom
    ∀ _ : Module.Basis (Fin (L+1)) (Polynomial ℂ) H,
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion Z s) (k+1)).hom := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda Z ℂ)).toRingHom
  intro b a
  let O := fun j : ℕ =>
    ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)
  let A := fun j : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z j : Type)
  let x := DirectSum.of O (k+1) a
  have hx : ∀ j, j ≠ k+1 → x j = 0 := fun j hj =>
    DirectSum.of_eq_of_ne (β := O) _ j a hj
  have hd : ∀ j, j ≠ k → (borelGlobalDel Z x) j = 0 := by
    intro j hj
    dsimp only [x]
    rw [borelGlobalDel_of_succ Z k a]
    exact DirectSum.of_eq_of_ne (β := A) k j _ hj
  have hz := (borelGlobalGysinLamExact Z k _ hd).mpr ⟨x, hx, rfl⟩
  have hv : borelGlobalDel Z x = 0 := by
    have hX : (Polynomial.X : Polynomial ℂ) • (borelGlobalDel Z x : H) = 0 := by
      change Polynomial.aeval (R := ℂ) (borelLambda Z ℂ) Polynomial.X * _ = _
      rw [Polynomial.aeval_X]
      exact hz
    apply b.repr.injective
    rw [map_zero]
    apply Finsupp.ext
    intro i
    have hi := DFunLike.congr_fun (congrArg b.repr hX) i
    rw [map_smul, map_zero, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left Polynomial.X_ne_zero
  obtain ⟨v, hvs, hres⟩ := (borelGlobalGysinDelExact Z (k+1) x hx).mp hv
  have he : v = DirectSum.of A (k+1) (v (k+1)) := by
    apply DirectSum.ext
    intro j
    by_cases hj : j = k+1
    · subst j
      rw [DirectSum.of_eq_same]
    · rw [hvs j hj, DirectSum.of_eq_of_ne (β := A) _ _ _ hj]
  rw [he, borelGlobalRes_of] at hres
  refine ⟨borelStageComponent Z s (k+1) (v (k+1)), ?_⟩
  rw [← borelStageRes_apply, borelStageRes_stageComponent]
  exact DirectSum.of_injective (β := O) (k+1) hres


/-- Choose the point marked by the first coordinate vector. Its inclusion is surjective
on second cohomology by the Gysin calculation. -/
theorem borelFibre_exists_surjective {s : ℕ} {U X B : Over S} [MulAction ℂˣ (ComplexPoint X)]
    {Y : Over B.left} {π : U ⟶ B} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    {coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ))}
    {eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s}
    {eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X) s}
    (h : BorelAssociatedBundleChart s U X B Y π cover coordinates eB eY)
    [ContinuousSMul ℂˣ (ComplexPoint X)] (L : ℕ) :
    let H := BorelCohomologyRing (ComplexPoint X) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint X) ℂ)).toRingHom
    ∀ _ : Module.Basis (Fin (L+1)) (Polynomial ℂ) H,
    let p := fun w : ComplexPoint U => (Over.homMk (X.hom ≫ w.left) (by
      rw [Category.assoc, w.w]; exact Category.comp_id _) : X ⟶ U)
    let j := fun w => lift (p w) (𝟙 X) ≫ cover
    ∃ w : ComplexPoint U, Function.Surjective (TopCat.singularCohomologyMap
      (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (Point.continuousMap (j w))) 2).hom := by
  intro H b p j
  let e : Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ) :=
    ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (s+1) → ℂ); simp⟩
  obtain ⟨w, hw⟩ := coordinates.surjective e
  let g := TopCat.ofHom (Point.continuousMap (j w))
  let t := TopCat.ofHom eY.toContinuousMap
  have he : g ≫ t = borelFibreInclusion (ComplexPoint X) s := by
    ext x
    refine (borelFibre_marked h w x).trans ?_
    rw [hw]
    exact (borelFibreInclusion_apply s x).symm
  refine ⟨w, fun a => ?_⟩
  obtain ⟨y, hy⟩ := borelFibre_surjective_of_basis (ComplexPoint X) s 1 L b a
  rw [← he, TopCat.singularCohomologyMap_comp] at hy
  exact ⟨(TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
    (k := ℂ) (M := ModuleCat.of ℂ ℂ) t 2).hom y, hy⟩

end HodgeAtoms
