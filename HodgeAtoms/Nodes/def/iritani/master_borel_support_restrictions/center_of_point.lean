module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterNormalChernClasses_exists_unique
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.center_relation
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.center_expansion
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.center_clause_reduction
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.hnorm_of_point_value
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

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

/-- One fibre calculation suffices for the centre support formula. -/
theorem masterBorelSupportGysin_center_of_point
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
    let cChern := (masterNormalChernClasses_exists_unique X I r hr hcodim g).exists.choose
    let e := ∑ a : Fin (r + 1),
      ordinaryToBorelCohomology (ComplexPoint Z) (fun _ _ => rfl) (cChern a) *
        (-borelLambda (ComplexPoint Z) ℂ) ^ (r - a.val)
    let U := (masterBorelRestriction (R := ℂ) X I g
      ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2
        (1 : BorelCohomologyRing (ComplexPoint Z[X,I]) ℂ))).2.1
    ∀ z : ComplexPoint Z,
      borelCohomologyRingPullback (R := ℂ) (ContinuousMap.const PUnit.{1} z)
        (fun _ _ => rfl) U = (-borelLambda PUnit.{1} ℂ) ^ r →
      ∀ c : BorelCohomologyRing (ComplexPoint Z[X,I]) ℂ,
        (masterBorelRestriction (R := ℂ) X I g
          ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2 c)).2.1 = e * c := by
  intro W Xt Z cChern e U z hpt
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
  haveI : AlgebraicGeometry.IsIntegral Z.left := inferInstanceAs (AlgebraicGeometry.IsIntegral I.subscheme)
  haveI : Smooth Z.hom := inferInstanceAs (Smooth (I.subschemeι ≫ X.hom))
  haveI : IsProjective Z.hom := by
    obtain ⟨P⟩ := (inferInstance : IsProjective X.hom).nonempty_presentation
    haveI : IsClosedImmersion P.immersion := P.isClosedImmersion
    exact ⟨⟨P.ambientDimension, I.subschemeι ≫ P.immersion, by
      rw [Category.assoc, P.immersion_toBase] <;> rfl⟩⟩
  haveI : PathConnectedSpace (ComplexPoint Z) :=
    (ComplexPoint.pathConnectedSpace_iff_connectedSpace Z).mpr (complexPoint_connectedSpace Z)
  obtain ⟨u, hdeg, hu⟩ := masterBorelSupportGysin_snd_snd_one_restriction_expansion
    X I r hr hcodim g
  have hrel := masterBorelSupportGysin_center_relation X I r hr hcodim g u hu
  have hnorm := hnorm_of_point_value (ComplexPoint Z) (fun _ _ => rfl) r u hdeg U hu z hpt
  exact masterBorelSupportGysin_snd_snd_restriction_eq_e_mul_of_relation_and_norm
    X I r hr hcodim g u hdeg hu hrel hnorm

end HodgeAtoms
