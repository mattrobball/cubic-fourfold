module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterNormalChernClasses_exists_unique
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.«def».iritani.borel_lambda_injective
import HodgeAtoms.Nodes.«def».iritani.borel_sum_injective
import HodgeAtoms.Nodes.«def».iritani.master_fixed_divisor_euler_classes.clause6_infinity
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.special_clause
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.center_of_point
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.center_point_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- Gysin self-intersection and disjointness for the three supports, before adjoining z. -/
@[blueprint "master_borel_support_restrictions"]
theorem masterBorelSupportRestrictions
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
    let ρ := masterBorelRestriction X I g
    let push := masterBorelSupportGysin X I r hr hcodim g
    let O := ordinaryToBorelCohomology (ComplexPoint Xt) (fun _ _ => rfl)
    let D : OrdinaryCohomologyRing (ComplexPoint Xt) ℂ :=
      DirectSum.of _ 2 (masterExceptionalDivisorClass X I g)
    let c := (masterNormalChernClasses_exists_unique X I r hr hcodim g).exists.choose
    let e := ∑ a : Fin (r + 1),
      ordinaryToBorelCohomology (ComplexPoint Z) (fun _ _ => rfl) (c a) *
        (-borelLambda (ComplexPoint Z) ℂ) ^ (r - a.val)
    (∀ q, (ρ (push.1 q)).2.2 = (borelLambda (ComplexPoint Xt) ℂ - O D) * q) ∧
    (∀ a, (ρ (push.2.1 a)).2.2 = 0) ∧
    (∀ c, (ρ (push.2.2 c)).2.2 = 0) ∧
    (∀ a, (ρ (push.2.1 a)).2.1 = 0) ∧
    (∀ c, (ρ (push.2.2 c)).2.1 = e * c) ∧
    (∀ a, (ρ (push.2.1 a)).1 = -borelLambda (ComplexPoint X) ℂ * a) ∧
    Function.Injective (fun x => e * x) ∧
    Function.Injective (fun x => -borelLambda (ComplexPoint X) ℂ * x) := by
  dsimp only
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact masterBorelSupportGysin_fst_restriction_eq_lambda_sub_mul X I r hr hcodim g
  · intro a
    exact (masterBorelSupportGysin_snd_fst_restriction_eq_zero X I r hr hcodim g a).1
  · intro c
    exact masterBorelSupportGysin_snd_snd_restriction_eq_zero X I r hr hcodim g c
  · intro a
    exact (masterBorelSupportGysin_snd_fst_restriction_eq_zero X I r hr hcodim g a).2
  · intro c
    haveI : AlgebraicGeometry.IsIntegral Z.left :=
      inferInstanceAs (AlgebraicGeometry.IsIntegral I.subscheme)
    haveI : Smooth Z.hom := inferInstanceAs (Smooth (I.subschemeι ≫ X.hom))
    haveI : IsProjective Z.hom := by
      obtain ⟨P⟩ := (inferInstance : IsProjective X.hom).nonempty_presentation
      haveI : IsClosedImmersion P.immersion := P.isClosedImmersion
      exact ⟨⟨P.ambientDimension, I.subschemeι ≫ P.immersion, by
        rw [Category.assoc, P.immersion_toBase] <;> rfl⟩⟩
    haveI : Nonempty (ComplexPoint Z) := (complexPoint_connectedSpace Z).toNonempty
    exact masterBorelSupportGysin_center_of_point X I r hr hcodim g (Classical.arbitrary (ComplexPoint Z))
      (masterBorelSupportGysin_center_point_value X I r hr hcodim g _) c
  · exact masterBorelSupportGysin_snd_fst_restriction_eq_neg_lambda_mul X I r hr hcodim g
  · exact borelTrivialSum_mul_injective (ComplexPoint Z) (fun _ _ => rfl) r _
      (masterNormalChernClasses_exists_unique X I r hr hcodim g).exists.choose_spec.1
  · exact borelLambdaNeg_mul_injective (ComplexPoint X) (fun _ _ => rfl)

end HodgeAtoms
