module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing
public import Mathlib.Topology.VectorBundle.Constructions
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_fixed_point_sectionClass_diff
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates.fundamental_class
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates.hyperplane_evaluation
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates.section_evaluation
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates.weight_one_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_point_analytic_topology.projectivization_injective

public section

open Bundle AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)

/-- With the diagonal Borel quotient convention `[e,x] = [t e,t x]`, the section at
`[1:0]` minus the section at `[0:1]` is the complex-oriented fibre class when the
weight-one divisor pairing is normalized to one. -/
@[blueprint "borel_projective_line_unit_section_difference"]
theorem borelProjectiveLineUnitSectionDifference :
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    letI : ModObj (Grp.X Ttor) Pline :=
      projectiveLineChartAction (k := ℂ) (index := Fin 1)
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Pline) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Pline) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : SmoothOfRelativeDimension 1 (Pline).hom :=
      projective_space_smooth_relative_dimension 1
    letI : IsProjective (Pline).hom := by
      have h := projectiveSpace_base_projective (𝟙 Base) complexSpecIdentity_isProjective 1
      simpa using h
    letI : ConnectedSpace (Pline).left := projective_line_connected
    let p0 : ComplexPoint Pline := scalingActionEndpoint (B := Base) (0 : Fin 2)
    let pInf : ComplexPoint Pline := scalingActionEndpoint (B := Base) (1 : Fin 2)
    ∀ (hp0 : ∀ t : ℂˣ, t • p0 = p0) (hpInf : ∀ t : ℂˣ, t • pInf = pInf),
    ∀ σ₁ : ↑(Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2),
      (∀ (hρ_one₀ : ∀ (y : PUnit.{1}) (v : ℂ),
          (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) = ⟨y, v⟩)
        (hρ_mul₀ : ∀ (s t : ℂˣ) (y : PUnit.{1}) (v : ℂ),
          (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) =
            ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
              ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩)
        (hρ_cont₀ : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) =>
          (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)))),
        equivariantDivisorPairing PUnit.{1} (fun _ => ℂ)
          (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one₀ hρ_mul₀ hρ_cont₀ σ₁ = 1) →
      let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
      let s0 := borelApproximationMap
        (ContinuousMap.const PUnit.{1} p0) (fun t _ => (hp0 t).symm) 2
      let sInf := borelApproximationMap
        (ContinuousMap.const PUnit.{1} pInf) (fun t _ => (hpInf t).symm) 2
      let fibre := borelFibreInclusion (ComplexPoint Pline) 2
      (F.map s0).hom σ₁ - (F.map sInf).hom σ₁ =
        (F.map fibre).hom
          (Classical.choose (integral_complex_fundamental_class 1 Pline)) := by
  let _ : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  let _ : ModObj (Grp.X Ttor) Pline :=
    projectiveLineChartAction (k := ℂ) (index := Fin 1)
  let _ : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Pline) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  let _ : MulAction ℂˣ (ComplexPoint Pline) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : SmoothOfRelativeDimension 1 (Pline).hom :=
    projective_space_smooth_relative_dimension 1
  let _ : IsProjective (Pline).hom := by
    have h := projectiveSpace_base_projective (𝟙 Base) complexSpecIdentity_isProjective 1
    simpa using h
  let _ : ConnectedSpace (Pline).left := projective_line_connected
  let _ : ContinuousSMul ℂˣ (ComplexPoint Pline) := complexPoint_continuousSMul Pline
  refine fun hp0 hpInf σ₁ hσ => ?_
  -- the projective line of lines in `ℂ²`, with its action in homogeneous coordinates
  let q : Projectivization ℂ (Fin 2 → ℂ) → ComplexPoint Pline :=
    ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1)
  have hq : Continuous q := ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 1)
  let h : Projectivization ℂ (Fin 2 → ℂ) ≃ₜ ComplexPoint Pline :=
    hq.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q
      ⟨projectivization_injective 1,
        ComplexProjectiveSpace.surjective_projectivizationToComplexPoint (n := 1)⟩)
  have hact : ∀ (t : ℂˣ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
      (hv' : (![v 0, t * v 1] : Fin 2 → ℂ) ≠ 0),
      t • h (Projectivization.mk ℂ v hv) = h (Projectivization.mk ℂ ![v 0, t * v 1] hv') :=
    fun t v hv hv' => projectiveLineChartAction_vector hpInf t v hv hv'
  obtain ⟨ξ, hξ0, hξInf, hξF⟩ := exists_borelLine_hyperplane_class h hact
    (fun i => Pi.single_ne_zero_iff.mpr one_ne_zero)
    (ContinuousMap.const PUnit.{1} (scalingActionEndpoint (B := Base) (0 : Fin 2) : ComplexPoint Pline))
    (ContinuousMap.const PUnit.{1} (scalingActionEndpoint (B := Base) (1 : Fin 2) : ComplexPoint Pline))
    (fun _ => scalingActionEndpoint_eq_vector 0) (fun _ => scalingActionEndpoint_eq_vector 1)
    (fun t _ => (hp0 t).symm) (fun t _ => (hpInf t).symm)
  obtain ⟨m, hm⟩ := borelStandardProjectiveLineSectionDiff hp0 hpInf σ₁
  -- the value of the class on the section at `p0`
  have hσ₁ := hσ (fun y v => by simp) (fun s t y v => by simp [mul_smul, mul_assoc]) (by
    have hc : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) => q.2.2) :=
      (continuous_snd.comp (Bundle.Trivial.homeomorphProd PUnit.{1} ℂ).continuous).comp
        continuous_snd
    refine (Bundle.Trivial.homeomorphProd PUnit.{1} ℂ).symm.continuous.comp
      (Continuous.prodMk (continuous_of_const fun _ _ => rfl) ?_)
    exact (Units.continuous_val.comp continuous_fst).smul hc)
  have hK := (equivariantDivisorPairing_point_eq_neg_hyperplane σ₁ _ _ _).symm.trans hσ₁
  have hK' := (hξ0 σ₁).trans (Int.cast_injective (α := ℂ)
    ((neg_eq_iff_eq_neg.mp hK).trans (by norm_num : (-1 : ℂ) = ((-1 : ℤ) : ℂ))))
  -- the value of the class on the fibre
  have hfund := @projectiveLine_fundamentalClass_eq_neg inferInstance inferInstance inferInstance
  have hF := (hξF _).trans hyperplaneClass_projectiveComplexFundamentalClass
  have hm1 : m = 1 := by
    let A := (TopCat.of (borelApproximation (ComplexPoint Pline) 2)).integralKronecker 2 ξ
    let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
    let φ := (H.map (borelFibreInclusion (ComplexPoint Pline) 2)).hom
    have hx : A (φ (Classical.choose (integral_complex_fundamental_class 1 Pline))) = -1 :=
      (congrArg (fun c => A (φ c)) hfund).trans
        ((congrArg A (map_neg φ _)).trans ((map_neg A _).trans (congrArg Neg.neg hF)))
    have hl := (map_sub A _ _).symm.trans (congrArg A hm)
    have hr := hl.trans ((map_zsmul A m _).trans (congrArg (fun n : ℤ => m • n) hx))
    have hs := (congrArg₂ (fun a b : ℤ => a - b) hK' (hξInf σ₁)).symm.trans hr
    have hs' : (-1 : ℤ) - 0 = m • (-1 : ℤ) := hs
    rw [smul_eq_mul] at hs'
    omega
  subst hm1
  exact hm.trans (one_smul ℤ _)

end HodgeAtoms
