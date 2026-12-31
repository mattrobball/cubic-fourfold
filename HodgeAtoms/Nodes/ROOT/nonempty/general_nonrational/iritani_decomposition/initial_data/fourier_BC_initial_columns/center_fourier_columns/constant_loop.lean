module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_stable_map_target
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.restriction_compat
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.translate_rational
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- If the restriction to the center component of a class is an ordinary class times a power of the
equivariant parameter, so is the restriction of the corresponding constant loop. -/
@[blueprint "master_borel_restriction_constant_loop_center"]
theorem masterBorelRestrictionHom_constant_center
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    ∀ (c : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
      (φ : OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ) (n : ℕ),
      (masterBorelRestriction (R := ℂ) X.over I g c).2.1 =
        ordinaryToBorelCohomology (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) φ *
          borelLambda (ComplexPoint Z[X.over,I]) ℂ ^ n →
      (masterBorelRestrictionHom X.over I g
        (borelLoopToRational (ComplexPoint W[X.over,I]) (Polynomial.C c))).2.1 =
        embedOrdinaryToLocalized (ComplexPoint Z[X.over,I]) φ *
          localizedLambda (ComplexPoint Z[X.over,I]) ^ n := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  intro c φ n hφ
  refine (congrArg (fun y => y.2.1) (masterBorelRestrictionHom_apply X.over I g _)).trans ?_
  refine (localizedBorelPullback_borelLoopToRational
    (Point.continuousMap g.centerComponent) _ (Polynomial.C c)).trans ?_
  have hC : borelLoopPullback (Point.continuousMap g.centerComponent)
      (masterFixedInclusion_equivariant g Limits.coprod.inr
        (iF := g.centerComponent) (by simp)) (Polynomial.C c) =
      Polynomial.C (ordinaryToBorelCohomology (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) φ *
        borelLambda (ComplexPoint Z[X.over,I]) ℂ ^ n) := by
    refine (borelLoopPullback_eq_borelLoopMap _ _ _).trans (Polynomial.ext fun k => ?_)
    rw [borelLoopMap_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
    split_ifs
    · refine Eq.trans ?_ hφ
      exact (congrArg (fun y => y.2.1) (masterBorelRestriction_apply (R := ℂ) X.over I g c)).symm
    · exact map_zero _
  refine (congrArg (borelLoopToRational (ComplexPoint Z[X.over,I])) hC).trans ?_
  rw [Polynomial.C_mul, Polynomial.C_pow, borelLoopToRational_mul, borelLoopToRational_pow,
    borelLoopToRational_C_lambda (ComplexPoint Z[X.over,I])]
  refine congrArg (· * _) ?_
  refine (borelLoopToRational_C_ordinary (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) φ).trans ?_
  exact (embedOrdinaryToLocalized_spec.1 (ComplexPoint Z[X.over,I]) φ).symm

end HodgeAtoms
