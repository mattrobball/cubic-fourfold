module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_charts
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.special_value
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.self_intersection_smooth_embedding
import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.master_normal_data

public section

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
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- **Clause 1 of the support restrictions: the special component.** The restriction to
`X̃ = Bl_Z X` of the pushforward from `X̃` is multiplication by `λ - [D]`, where `D` is the
exceptional divisor. -/
theorem masterBorelSupportGysin_fst_restriction_eq_lambda_sub_mul
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    let Z := Z[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    let O := ordinaryToBorelCohomology (ComplexPoint Xt) (fun _ _ => rfl)
    let D : OrdinaryCohomologyRing (ComplexPoint Xt) ℂ :=
      DirectSum.of _ 2 (masterExceptionalDivisorClass X I g)
    ∀ q : BorelCohomologyRing (ComplexPoint Xt) ℂ,
      (masterBorelRestriction (R := ℂ) X I g
        ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).1 q)).2.2 =
        (borelLambda (ComplexPoint Xt) ℂ - O D) * q := by
  dsimp only
  intro q
  let W := W[X,I]
  let Xt := Bl[X,I]
  let Z := Z[X,I]
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Xt) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
  letI : MulAction ℂˣ (ComplexPoint Z) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
  let H := masterBorelSupportCharts X I r hr hcodim g
  let d := H.choose
  have hData := H.choose_spec.choose_spec.choose_spec
  let smooth := hData.2.2
  letI := smooth.choose
  letI := smooth.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose_spec.choose
  have hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
  have hX := hCharts.1
  have hW := hCharts.2.2.2
  have hfemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (d + r) → ℂ) 𝓘(ℂ, Fin (d + r + 1) → ℂ) ω
      (Point.continuousMap g.special) := by
    obtain ⟨-, -, ⟨hcl, -, -⟩⟩ := seidelMasterFixedNormalData X I r hr hcodim g
    haveI := hcl
    exact closedImmersion_complexPoint_isSmoothEmbedding g.special (d + r + 1) (d + r)
  have hXt := hCharts.2.1
  have hval := finiteBorelComplexGysin_special_pullback_one_eq_lambda_sub X I r hr hcodim g
  have hgen := finiteBorelComplexGysin_selfIntersection_smoothEmbedding (d + r) (d + r + 1)
    (by omega) (by omega) (Point.continuousMap g.special)
    (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
      (iF := g.special) (by simp)) hfemb hXt hW q
  have hρ := masterBorelRestriction_apply (R := ℂ) X I g
    ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).1 q)
  have hpush := masterBorelSupportGysin_fst_apply X I r hr hcodim g q
  refine (congrArg (fun z => z.2.2) hρ).trans ?_
  show borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) _
      (((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).1) q) =
    (borelLambda (ComplexPoint Xt) ℂ - ordinaryToBorelCohomology (ComplexPoint Xt)
      (fun _ _ => rfl) (show OrdinaryCohomologyRing (ComplexPoint Xt) ℂ from
        DirectSum.of _ 2 (masterExceptionalDivisorClass X I g))) * q
  rw [hpush]
  exact hgen.trans (congrArg (· * q) hval)

end HodgeAtoms
