module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates
import HodgeAtoms.Nodes.«def».iritani.kirwan_polynomial_kernel
public import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin
import HodgeAtoms.Nodes.def.iritani.master_borel_support_restrictions
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
import Mathlib.RingTheory.RegularLocalRing.Polynomial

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

/-- The Kirwan kernel over the unlocalized equivariant parameter ring. -/
@[blueprint "master_borel_kirwan_kernel"]
theorem masterBorelKirwanKernel
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I])
    (h : DegenerationHyperplaneClasses g) :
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
    let push := masterBorelSupportGysin X I r hr hcodim g
    ∀ f, masterKirwanMapTotal X I g h f = 0 ↔
      ∃ q a c, f = push.1 q + push.2.1 a + push.2.2 c := by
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
  obtain ⟨hD, e, hlambda, hC, heval⟩ := masterBorelKirwanEvaluation X I r hr hcodim g h
  have hs := masterBorelSupportRestrictions X I r hr hcodim g
  have hcoord := (masterBorelBlowupCoordinates X I r hr hcodim g).2.2
  let ρ := masterBorelRestriction (R := ℂ) X I g
  let push := masterBorelSupportGysin (R := ℂ) X I r hr hcodim g
  let restriction := e.symm.toAddMonoidHom.comp
    ((AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp ρ.toRingHom.toAddMonoidHom))
  let special := push.1.toAddMonoidHom.comp e.toAddMonoidHom
  change ∀ (f : BorelCohomologyRing (ComplexPoint W) ℂ),
    masterKirwanMapTotal X I g h f = 0 ↔ ∃ q a c, f = push.1 q + push.2.1 a + push.2.2 c
  intro f
  rw [heval f]
  have hp := kirwanPolynomialKernel _ hD restriction special
    push.2.1.toAddMonoidHom push.2.2.toAddMonoidHom
    (fun q => by
      apply e.injective
      change e (e.symm (ρ (push.1 (e q))).2.2) =
        e ((Polynomial.X - Polynomial.C _) * q)
      rw [e.apply_symm_apply, hs.1, map_mul, map_sub, hlambda, hC])
    (fun a => by change e.symm (ρ (push.2.1 a)).2.2 = 0; rw [hs.2.1, map_zero])
    (fun c => by change e.symm (ρ (push.2.2 c)).2.2 = 0; rw [hs.2.2.1, map_zero])
    (fun u hu => by
      change e.symm (ρ u).2.2 = 0 at hu
      apply hcoord u
      simpa using congrArg e hu) f
  refine hp.trans ⟨?_, ?_⟩
  · rintro ⟨q, a, c, hq⟩
    exact ⟨e q, a, c, hq⟩
  · rintro ⟨q, a, c, hq⟩
    exact ⟨e.symm q, a, c, by simpa [special] using hq⟩

end HodgeAtoms
