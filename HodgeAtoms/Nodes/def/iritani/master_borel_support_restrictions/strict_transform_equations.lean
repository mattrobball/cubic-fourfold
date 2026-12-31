module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.infinity_normal_function
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.strict_chart
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.strict_base
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.strict_action
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.strict_zero
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.strict_cancel
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.strict_combination
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.cc_fixed_aux
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension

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

/-- **Local equations of the strict transform of `Z × ℙ¹` have weight minus one.** Near a point over
the zero of the projective line, a regular function on the master space vanishing on the strict
transform is a combination of holomorphic functions `x i` that vanish at the point and satisfy
`t * x i (t • w) = x i w`: the equations of the centre divided by the coordinate of the line. -/
@[blueprint "master_strict_transform_equations_weight"]
theorem masterStrictTransform_equations_weight
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I])
    (jW : Z[X,I] ⊗ Pline ⟶ W[X,I]) [IsClosedImmersion jW.left]
    (hjW : jW ≫ masterBlowupBlowdown X I = J[X,I])
    (m : ℕ) [SmoothOfRelativeDimension m W[X,I].hom] :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ (z : ComplexPoint Z[X,I]) (U : W[X,I].left.Opens) (q : Γ(W[X,I].left, U)),
      let p := Point.continuousMap jW (Point.continuousMap slice0[X,I] z)
      p.underlying ∈ U →
      (∀ x, (Point.continuousMap jW x).underlying ∈ U →
        Point.evaluate U q (Point.continuousMap jW x) = 0) →
      ∃ (V : Set (ComplexPoint W[X,I])) (k : ℕ) (a x : Fin k → ComplexPoint W[X,I] → ℂ),
        IsOpen V ∧ p ∈ V ∧
        (∀ i, ContMDiffOn 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) ω (a i) V) ∧
        (∀ i, ContMDiffOn 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) ω (x i) V) ∧
        (∀ i, x i p = 0) ∧
        (∀ w ∈ V, Point.evaluate U q w = ∑ i, a i w * x i w) ∧
        ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]), w ∈ V → t • w ∈ V →
          ∀ i, (t : ℂ) * x i (t • w) = x i w := by
  let := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  intro z U q p hp hq
  let bd := masterBlowupBlowdown X I
  have : IsClosedImmersion (J[X,I]).left := tensorSubIsClosedImmersion X I
  have : SmoothOfRelativeDimension 1 (Pline).hom := projective_space_smooth_relative_dimension 1
  have : Smooth (Pline).hom := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth W[X,I].hom := SmoothOfRelativeDimension.smooth m _
  have : Smooth (Z[X,I] ⊗ Pline).hom := by
    change Smooth (pullback.fst (I.subschemeι ≫ X.hom) (Pline).hom ≫ I.subschemeι ≫ X.hom)
    infer_instance
  have hq0 : jW.left.app U q = 0 := by
    refine regularSection_zero_of_evaluate (Y := Z[X,I] ⊗ Pline) _ _ ?_
    intro y hy
    rw [← Point.evaluate_map]
    exact hq y hy
  obtain ⟨hi, A, D, ha, hd, k, u, hz, hk, hc, hn⟩ := strictTransform_baseSections X I z
  have he : (masterBlowupIso X I).hom.left ≫ (C[X,I]).blowUpπ = bd.left :=
    congrArg CommaMorphism.left (masterBlowupIso_hom_comp_blowdown X I)
  obtain ⟨V, hv, x, hV, hs, hx, hker⟩ := blowUp_fractionChart (C[X,I]) bd.left
    (masterBlowupIso X I).hom.left he (J[X,I]).left hi jW.left
    (congrArg CommaMorphism.left hjW) D _ _ hk hc hn
  have hpV : p.underlying ∈ V.1 := hV (show (Point.map slice0[X,I] z).underlying ∈
    (J[X,I]).left ⁻¹ᵁ D.1 from hz)
  obtain ⟨hx0, O, a, hpO, hO, hsum⟩ := regularCombinationOnAffine jW V x hker U q hq0
    p.underlying hp hpV
  refine ⟨Point.overOpen O, k, fun i => Point.evaluate O (a i),
    fun i => Point.evaluate V.1 (x i), Point.isOpen_overOpen O, hpO,
    fun i => contMDiffOn_evaluate O (a i), fun i =>
      (contMDiffOn_evaluate V.1 (x i)).mono (fun _ hw => (hO hw).2),
    fun i => hx0 i (Point.map slice0[X,I] z) hpV, hsum, ?_⟩
  intro t w hw htw i
  let τ : 𝟙_ (Over S) ⟶ Grp.X T := ClosedPointAction.pointsEquiv.symm t
  let f : W[X,I] ⟶ W[X,I] := lift (toUnit _ ≫ τ) (𝟙 _) ≫ g.action.smul
  have hf : ∀ y : ComplexPoint W[X,I], Point.map f y = t • y := by
    intro y
    show y ≫ lift (toUnit _ ≫ τ) (𝟙 _) ≫ g.action.smul = lift τ y ≫ g.action.smul
    rw [comp_lift_assoc, ← Category.assoc, toUnit_unique (y ≫ toUnit _) (𝟙 _),
      Category.id_comp, Category.comp_id]
  rw [← hf w]
  refine weight_of_regular_product V _ (x i) hs f (t : ℂ) ?_ w (hO hw).2
    (by rw [hf]; exact (hO htw).2)
  intro y hy hy'
  rw [hf] at hy' ⊢
  obtain ⟨hs', hu'⟩ := strictTransform_actionValues X I g A D.1 ha hd (u i) V.1 hv t y hy hy'
  have hmul := congrArg (fun b => Point.evaluate V.1 b (t • y)) (hx i)
  have hmul' := congrArg (fun b => Point.evaluate V.1 b y) (hx i)
  simp only [Point.evaluate, dif_pos hy, dif_pos hy', map_mul] at hmul hmul' hs' hu' ⊢
  rw [← mul_assoc, mul_comm _ (t : ℂ), ← hs', hmul, hu', hmul']

end HodgeAtoms
