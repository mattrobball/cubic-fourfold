module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.blowup_fourier_isomorphism.kirwan_kernel_shift_generation.actual_kirwan_kernel_components.child4
import HodgeAtoms.Nodes.def.iritani.master_borel_blowup_coordinates
public import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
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

/-- The two surjections and the three supported terms of the Kirwan kernel
coefficientwise in the loop parameter. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.blowup_fourier_isomorphism.kirwan_kernel_shift_generation.actual_kirwan_kernel_components"]
theorem actualKirwanKernelComponents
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
    let ρ := masterBorelRestriction (R := ℂ) X I g
    let push := masterBorelSupportGysin X I r hr hcodim g
    let κ := (masterKirwanMapTotal X I g h).toAddMonoidHom
    let rX := (AddMonoidHom.fst _ _).comp ρ.toRingHom.toAddMonoidHom
    let rXt := (AddMonoidHom.snd _ _).comp
      ((AddMonoidHom.snd _ _).comp ρ.toRingHom.toAddMonoidHom)
    Function.Surjective (Finsupp.mapRange rX rX.map_zero :
      (ℕ →₀ BorelCohomologyRing (ComplexPoint W) ℂ) → _) ∧
    Function.Surjective (Finsupp.mapRange rXt rXt.map_zero :
      (ℕ →₀ BorelCohomologyRing (ComplexPoint W) ℂ) → _) ∧
    ∀ (f : ℕ →₀ BorelCohomologyRing (ComplexPoint W) ℂ),
      Finsupp.mapRange κ κ.map_zero f = 0 →
      ∃ q a c, f =
        Finsupp.mapRange push.1 push.1.map_zero q +
        Finsupp.mapRange push.2.1 push.2.1.map_zero a +
        Finsupp.mapRange push.2.2 push.2.2.map_zero c := by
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
  have hcoord := masterBorelBlowupCoordinates X I r hr hcodim g
  let ρ := masterBorelRestriction (R := ℂ) X I g
  let push := masterBorelSupportGysin (R := ℂ) X I r hr hcodim g
  let κ := (masterKirwanMapTotal X I g h).toAddMonoidHom
  let rX := (AddMonoidHom.fst _ _).comp ρ.toRingHom.toAddMonoidHom
  let rXt := (AddMonoidHom.snd _ _).comp
    ((AddMonoidHom.snd _ _).comp ρ.toRingHom.toAddMonoidHom)
  have hpoly := polynomialKirwanSupport rXt rX κ push.1.toAddMonoidHom
    push.2.1.toAddMonoidHom push.2.2.toAddMonoidHom hcoord.2.1 hcoord.1
    (masterBorelKirwanKernel X I r hr hcodim g h)
  exact ⟨hpoly.2.1, hpoly.1, fun f hf => (hpoly.2.2 f).mp hf⟩

end HodgeAtoms
