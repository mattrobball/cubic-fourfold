module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- The center and special restrictions determine the constant term at infinity. -/
theorem masterBorel_eval_zero_infinity_eq_of_restrictions_eq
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
    let ρ := masterBorelRestriction (R := ℂ) X I g
    ∀ (eX : Polynomial (OrdinaryCohomologyRing (ComplexPoint X) ℂ) ≃+*
        BorelCohomologyRing (ComplexPoint X) ℂ),
      eX Polynomial.X = borelLambda (ComplexPoint X) ℂ →
      ∀ w w' : BorelCohomologyRing (ComplexPoint W) ℂ,
        (ρ w).2.1 = (ρ w').2.1 → (ρ w).2.2 = (ρ w').2.2 →
        (eX.symm (ρ w).1).coeff 0 = (eX.symm (ρ w').1).coeff 0 := by
  dsimp only
  intro eX heX w w' hc ht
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
  let ρ := masterBorelRestriction (R := ℂ) X I g
  have hspec : (ρ (w - w')).2.2 = 0 := by
    rw [map_sub, Prod.snd_sub, Prod.snd_sub, ht, sub_self]
  have hcen : (ρ (w - w')).2.1 = 0 := by
    rw [map_sub, Prod.snd_sub, Prod.fst_sub, hc, sub_self]
  obtain ⟨a, c, h⟩ := (masterBorelBlowupCoordinates X I r hr hcodim g).2.2 _ hspec
  obtain ⟨_, _, _, hXZ, hZZ, hXX, hinj, _⟩ :=
    masterBorelSupportRestrictions X I r hr hcodim g
  have hzero : c = 0 := by
    rw [h, map_add, Prod.snd_add, Prod.fst_add, hXZ, zero_add, hZZ] at hcen
    apply hinj
    exact hcen.trans (mul_zero _).symm
  have hx : (ρ (w - w')).1 = -borelLambda (ComplexPoint X) ℂ * a := by
    rw [h, hzero, map_zero, add_zero]
    exact hXX a
  rw [map_sub, Prod.fst_sub, neg_mul, ← mul_neg, sub_eq_iff_eq_add] at hx
  change (eX.symm (ρ w).1).coeff 0 = (eX.symm (ρ w').1).coeff 0
  rw [hx, map_add, Polynomial.coeff_add, ← heX, map_mul, RingEquiv.symm_apply_apply,
    Polynomial.coeff_X_mul_zero, zero_add]

end HodgeAtoms
