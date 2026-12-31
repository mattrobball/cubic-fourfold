module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_degree_two
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel
import HodgeAtoms.Nodes.«def».iritani.borel_component_restriction
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.character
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
/-- The numerical character of a degree-two Borel class of the master blowup from its restrictions
to the fixed components: if `ξ` restricts to `aX λ` on `X`, and to an ordinary class plus `aZ λ` on
`Z` and `aT λ` on `X̃`, then its value on `(n, a, b, m)` is `(aT - aX) a + (aT - aZ) b + aT m`. -/
theorem masterNumericalCharacter_components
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
      (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2) (aX aZ aT : ℂ)
      (uZ : (TopCat.of (ComplexPoint Z[X,I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
      (uT : (TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2),
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent) hinf 2).hom ξ =
        aX • borelLambda (ComplexPoint X) ℂ 2 →
      DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) k : Type))
          2 ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent)
            hcen 2).hom ξ) =
        ordinaryToBorelCohomology (ComplexPoint Z[X,I]) (fun _ _ => rfl)
          (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 uZ) +
          aZ • borelLambda (ComplexPoint Z[X,I]) ℂ →
      DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type))
          2 ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hspe 2).hom ξ) =
        ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) (fun _ _ => rfl)
          (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 uT) +
          aT • borelLambda (ComplexPoint Bl[X,I]) ℂ →
      ∀ d : NX × (Fin 3 → ℤ),
        masterNumericalCharacter W ξ (masterNumericalPairingKernel X I r hr hcodim g ξ)
            ((masterCurveCoordinates X I r hr hcodim g).symm
              ((MasterCurveCoordinate.finAddEquiv NX).symm d)) =
          (aT - aX) * (d.2 0 : ℤ) + (aT - aZ) * (d.2 1 : ℤ) + aT * (d.2 2 : ℤ) := by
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
  let : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  have : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  intro NX hinf hcen hspe ξ aX aZ aT uZ uT hX hZ hT
  have hX' : DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k : Type))
      2 ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent)
        hinf 2).hom ξ) =
      ordinaryToBorelCohomology (ComplexPoint X) (fun _ _ => rfl)
        (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint X)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 0) +
        aX • borelLambda (ComplexPoint X) ℂ := by
    rw [hX, map_zero, map_zero, zero_add]
    exact (DirectSum.of_smul ℂ 2 aX _).trans (congrArg (aX • ·) (of_borelLambda_two _ ℂ))
  exact masterNumericalCharacter_coordinates X I r hr hcodim g ξ aX aZ aT
    (fun x hp => borelRestriction_point_of_component (fun _ _ => rfl) _ hinf ξ 0 aX hX' x hp)
    (fun z hp => borelRestriction_point_of_component (fun _ _ => rfl) _ hcen ξ uZ aZ hZ z hp)
    (fun y hp => borelRestriction_point_of_component (fun _ _ => rfl) _ hspe ξ uT aT hT y hp)
    (borelFibre_eq_zero_of_restriction _ hinf ξ aX hX)

end HodgeAtoms
