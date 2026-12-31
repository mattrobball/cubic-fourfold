module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_degree_two
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.character_components
import HodgeAtoms.Nodes.«def».iritani.borel_component_restriction
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

set_option cleanup.letToHave false in
/-- If a degree-two Borel class `D` of the master blowup restricts to `0` on `X`, to `λ` on `Z` and
to an ordinary class on `X̃`, then the numerical character of `λ - D` has value `b + m` on
`(n, a, b, m)`. -/
theorem masterNumericalCharacter_lambda_sub
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := W[X,I]
    letI : ModObj (Grp.X T) W := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    ∀ (hinf : ∀ (t : ℂˣ) (x : ComplexPoint X), Point.continuousMap g.infinityComponent (t • x) =
          t • Point.continuousMap g.infinityComponent x)
      (hcen : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]), Point.continuousMap g.centerComponent (t • z) =
          t • Point.continuousMap g.centerComponent z)
      (hspe : ∀ (t : ℂˣ) (y : ComplexPoint Bl[X,I]), Point.continuousMap g.special (t • y) =
          t • Point.continuousMap g.special y)
      (D : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2)
      (u : (TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2),
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent) hinf 2).hom D =
        0 →
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent) hcen 2).hom D =
        DirectSum.component ℂ ℕ
          (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) k : Type)) 2
          (borelLambda (ComplexPoint Z[X,I]) ℂ) →
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hspe 2).hom D =
        DirectSum.component ℂ ℕ
          (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
          (ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) (fun _ _ => rfl)
            (DirectSum.of (fun k => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 u)) →
      ∀ d : NX × (Fin 3 → ℤ),
        masterNumericalCharacter W (borelLambda (ComplexPoint W) ℂ 2 - D)
            (masterNumericalPairingKernel X I r hr hcodim g (borelLambda (ComplexPoint W) ℂ 2 - D))
            ((masterCurveCoordinates X I r hr hcodim g).symm
              ((MasterCurveCoordinate.finAddEquiv NX).symm d)) =
          (d.2 1 : ℤ) + (d.2 2 : ℤ) := by
  intro W
  let : ModObj (Grp.X T) W := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
  let : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let := trivialTorusAction_continuousSMul (ComplexPoint X)
  let : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  let := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  let := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  intro NX hinf hcen hspe D u hX hZ hT d
  have hsub {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
      (f : C(F, ComplexPoint W)) (hf : ∀ (t : ℂˣ) (x : F), f (t • x) = t • f x) :
      (borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom (borelLambda (ComplexPoint W) ℂ 2 - D) =
        borelLambda F ℂ 2 - (borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom D :=
    (map_sub _ _ _).trans (congrArg (· - _) (borelRestriction_borelLambda_two f hf))
  refine (masterNumericalCharacter_components X I r hr hcodim g hinf hcen hspe
    (borelLambda (ComplexPoint W) ℂ 2 - D) 1 0 1 0 (-u) ?_ ?_ ?_ d).trans ?_
  · exact (hsub _ hinf).trans ((congrArg (_ - ·) hX).trans
      ((sub_zero _).trans (one_smul ℂ _).symm))
  · have h0 := (hsub _ hcen).trans ((congrArg (_ - ·) hZ).trans
      (sub_eq_zero.mpr (DirectSum.apply_eq_component ℂ (borelLambda (ComplexPoint Z[X,I]) ℂ) 2)))
    refine (congrArg (DirectSum.of (fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) k : Type)) 2) h0).trans ?_
    rw [map_zero, map_zero, map_zero, zero_smul, add_zero]
  · have h0 := (hsub _ hspe).trans (congrArg (_ - ·) hT)
    refine (congrArg (DirectSum.of (fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2) h0).trans ?_
    refine (map_sub _ _ _).trans ((congrArg₂ (· - ·) (of_borelLambda_two _ ℂ)
      (of_component_ordinaryToBorelCohomology (fun _ _ => rfl) u)).trans ?_)
    rw [one_smul, sub_eq_add_neg, add_comm]
    exact congrArg (· + _) ((congrArg (ordinaryToBorelCohomology (ComplexPoint Bl[X,I])
      (fun _ _ => rfl)) (map_neg _ u)).trans (map_neg _ _)).symm
  · ring

end HodgeAtoms
