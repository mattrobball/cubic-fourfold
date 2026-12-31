module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions
import Mathlib.Data.ENat.Defs
import Mathlib.LinearAlgebra.TensorProduct.Map
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction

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

/-- The three fixed components detect classes on the master blowup before localization. -/
@[blueprint "master_borel_fixed_detection"]
theorem masterBorelFixedDetection
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    Function.Injective (masterBorelRestriction (R := ℂ) X I g) := by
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
  have hcoord := (masterBorelBlowupCoordinates X I r hr hcodim g).2.2
  have hs := masterBorelSupportRestrictions X I r hr hcodim g
  let ρ := masterBorelRestriction (R := ℂ) X I g
  let push := masterBorelSupportGysin (R := ℂ) X I r hr hcodim g
  apply (injective_iff_map_eq_zero ρ.toLinearMap).2
  intro f hf
  change ρ f = 0 at hf
  have hspecial : (ρ f).2.2 = 0 := congrArg (fun x => x.2.2) hf
  obtain ⟨a, c, hsum⟩ := hcoord f hspecial
  change f = push.2.1 a + push.2.2 c at hsum
  have hz : (ρ f).2.1 = 0 := congrArg (fun x => x.2.1) hf
  have hxz : (ρ (push.2.1 a)).2.1 = 0 := hs.2.2.2.1 a
  have hcz := hs.2.2.2.2.1 c
  have hc : c = 0 := by
    apply hs.2.2.2.2.2.2.1
    simp only [mul_zero]
    rw [hsum, map_add, Prod.snd_add, Prod.fst_add, hxz, zero_add] at hz
    exact hcz.symm.trans hz
  have hsum' : f = push.2.1 a := by simpa [hc] using hsum
  have hXf : (ρ f).1 = 0 := congrArg Prod.fst hf
  have hXa : (ρ (push.2.1 a)).1 = -borelLambda (ComplexPoint X) ℂ * a :=
    hs.2.2.2.2.2.1 a
  have ha : a = 0 := by
    apply hs.2.2.2.2.2.2.2
    simp only [mul_zero]
    rw [hsum'] at hXf
    exact hXa.symm.trans hXf
  rw [hsum', ha, map_zero]

end HodgeAtoms
