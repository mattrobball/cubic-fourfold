module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.infinity_normal_function
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.closed_immersion_tangent
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.strict_transform_equations

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Bundle Manifold
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

local notation "J[" X "," I "]" =>
  ((Over.homMk (I).subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ 𝟙 Pline)
local notation "slice0[" X "," I "]" =>
  CartesianMonoidalCategory.lift (𝟙 Z[X,I])
    (toUnit Z[X,I] ≫ scalingActionEndpoint (B := S) (0 : Fin 2))

/-- A function that is near a fixed point a combination of functions of weight `-1` vanishing there
has a differential of weight `-1`. -/
theorem mfderiv_weight_neg_one_of_combination {W : Type} [TopologicalSpace W] {m k : ℕ}
    [ChartedSpace (Fin m → ℂ) W] (φ : W → W) (p : W) (hp : φ p = p) (c : ℂ) (hc : c ≠ 0)
    (hφ : MDifferentiableAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) φ p)
    (V : Set W) (hV : IsOpen V) (hpV : p ∈ V) (q : W → ℂ) (a x : Fin k → W → ℂ)
    (ha : ∀ i, MDifferentiableAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) (a i) p)
    (hx : ∀ i, MDifferentiableAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) (x i) p)
    (hx0 : ∀ i, x i p = 0) (hq : ∀ w ∈ V, q w = ∑ i, a i w * x i w)
    (hw : ∀ w, w ∈ V → φ w ∈ V → ∀ i, c * x i (φ w) = x i w) (v : Fin m → ℂ) :
    let A : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) φ p
    let D : (Fin m → ℂ) →L[ℂ] ℂ := mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) q p
    D (A v - c⁻¹ • v) = 0 := by
  intro A D
  have hxd : ∀ i, HasMFDerivAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) (x i) p
      (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) (x i) p) := fun i => (hx i).hasMFDerivAt
  let X (i : Fin k) : (Fin m → ℂ) →L[ℂ] ℂ := mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) (x i) p
  have hD : HasMFDerivAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) q p (∑ i, a i p • X i : (Fin m → ℂ) →L[ℂ] ℂ) := by
    have h1 : HasMFDerivAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) (∑ i, a i * x i) p
        (∑ i, a i p • X i : (Fin m → ℂ) →L[ℂ] ℂ) := by
      refine HasMFDerivAt.sum fun i _ => ?_
      have h := (ha i).hasMFDerivAt.mul (hxd i)
      let Y : (Fin m → ℂ) →L[ℂ] ℂ := mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) (a i) p
      have he : (a i p • X i : (Fin m → ℂ) →L[ℂ] ℂ) = a i p • X i + x i p • Y := by
        have h0 : x i p • Y = 0 := by rw [hx0 i]; exact zero_smul ℂ Y
        exact ((congrArg (a i p • X i + ·) h0).trans (add_zero _)).symm
      rw [he]
      exact h
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hpV] with w hwV
    rw [hq w hwV]
    simp
  have hXA : ∀ i, c * X i (A v) = X i v := by
    intro i
    have hx' : HasMFDerivAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) (x i) (φ p) (X i) := by rw [hp]; exact hxd i
    have h1 := (hx'.comp p hφ.hasMFDerivAt).const_smul c
    have h2 : HasMFDerivAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) (c • (x i ∘ φ)) p (X i) := by
      refine (hxd i).congr_of_eventuallyEq ?_
      have hV' : φ ⁻¹' V ∈ nhds p := hφ.continuousAt.preimage_mem_nhds (by
        rw [hp]; exact hV.mem_nhds hpV)
      filter_upwards [hV.mem_nhds hpV, hV'] with w h h'
      exact hw w h h' i
    have h3 := hasMFDerivAt_unique h1 h2
    exact DFunLike.congr_fun h3 v
  have hDe : D = ∑ i, a i p • X i := hD.mfderiv
  rw [hDe]
  simp only [sum_apply, smul_apply, map_sub, map_smul,
    smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← hXA i]
  field_simp
  ring

/-- **Normal weight of the strict transform of `Z × ℙ¹` in the master space.** At the points over the
zero of the projective line, every `t` acts on the normal space as multiplication by `t⁻¹`. -/
@[blueprint "master_strict_transform_normal_weight"]
theorem masterStrictTransform_normal_weight
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I])
    (jW : Z[X,I] ⊗ Pline ⟶ W[X,I]) [IsClosedImmersion jW.left] (hjW : jW ≫ masterBlowupBlowdown X I = J[X,I])
    (n m : ℕ) [SmoothOfRelativeDimension n (Z[X,I] ⊗ Pline).hom]
    [SmoothOfRelativeDimension m W[X,I].hom] :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    (hfix : ∀ (z : ComplexPoint Z[X,I]) (t : ℂˣ),
      t • Point.continuousMap jW (Point.continuousMap slice0[X,I] z) =
        Point.continuousMap jW (Point.continuousMap slice0[X,I] z)) →
    ∀ (z : ComplexPoint Z[X,I]) (t : ℂˣ),
      let y := Point.continuousMap slice0[X,I] z
      let A : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
        mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) (fun w : ComplexPoint W[X,I] => t • w)
          (Point.continuousMap jW y)
      let B : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ) :=
        mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) (Point.continuousMap jW) y
      ∀ v : Fin m → ℂ, ∃ u : Fin n → ℂ, A v = ((t : ℂ)⁻¹) • v + B u := by
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  intro hfix z t y A B v
  have hact : MDifferentiableAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ)
      (fun w : ComplexPoint W[X,I] => t • w) (Point.continuousMap jW y) := by
    let τ : 𝟙_ (Over S) ⟶ Grp.X T := ClosedPointAction.pointsEquiv.symm t
    let a : W[X,I] ⟶ W[X,I] := lift (toUnit _ ≫ τ) (𝟙 _) ≫ g.action.smul
    have ha : (fun y : ComplexPoint W[X,I] => t • y) = Point.map a := by
      funext z
      show lift τ z ≫ g.action.smul = z ≫ lift (toUnit _ ≫ τ) (𝟙 _) ≫ g.action.smul
      rw [comp_lift_assoc, ← Category.assoc, toUnit_unique (z ≫ toUnit _) (𝟙 _), Category.id_comp,
        Category.comp_id]
    rw [ha]
    exact (complexPoint_map_contMDiff _ _ a m m).mdifferentiableAt (by simp)
  obtain ⟨u, hu⟩ := closedImmersion_mem_range_mfderiv_of_regular_functions jW n m y
    (A v - ((t : ℂ)⁻¹) • v) (by
      intro U q hU hq
      obtain ⟨V, k, a, x, hV, hpV, ha, hx, hx0, hqe, hw⟩ :=
        masterStrictTransform_equations_weight X I r hr hcodim g jW hjW m z U q hU hq
      exact mfderiv_weight_neg_one_of_combination (fun w : ComplexPoint W[X,I] => t • w)
        (Point.continuousMap jW y) (hfix z t) t t.ne_zero hact V hV hpV _ a x
        (fun i => ((ha i).contMDiffAt (hV.mem_nhds hpV)).mdifferentiableAt (by simp))
        (fun i => ((hx i).contMDiffAt (hV.mem_nhds hpV)).mdifferentiableAt (by simp))
        hx0 hqe (fun w h h' => hw t w h h') v)
  exact ⟨u, by rw [← hu]; abel⟩

end HodgeAtoms
