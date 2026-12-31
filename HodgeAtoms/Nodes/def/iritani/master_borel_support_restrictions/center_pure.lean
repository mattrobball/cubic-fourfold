module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api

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

/-- The restriction to the center of the strict-transform Gysin pushforward of the unit
is pure of degree `2 * r`. -/
theorem masterBorelSupportGysin_snd_snd_one_restriction_pure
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
    let U := (masterBorelRestriction (R := ℂ) X I g
      ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2
        (1 : BorelCohomologyRing (ComplexPoint Z) ℂ))).2.1
    U = DirectSum.of (fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z) k : Type)) (2 * r) (U (2 * r)) := by
  dsimp only
  classical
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
  let P := masterBorelSupportGysin (R := ℂ) X I r hr hcodim g
  let U := (masterBorelRestriction (R := ℂ) X I g (P.2.2 1)).2.1
  change U = DirectSum.of (fun k : ℕ =>
    (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z) k : Type)) (2 * r) (U (2 * r))
  let HZ : ℕ → Type := fun k =>
    (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z) k : Type)
  let HW : ℕ → Type := fun k =>
    (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k : Type)
  let a : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z) 0 :=
    DirectSum.component ℂ ℕ HZ 0 (1 : BorelCohomologyRing (ComplexPoint Z) ℂ)
  have h1 : (1 : BorelCohomologyRing (ComplexPoint Z) ℂ) =
      DirectSum.lof ℂ ℕ HZ 0 a := by
    rw [DirectSum.lof_eq_of, ← DirectSum.of_zero_one]
    congr 1
  obtain ⟨ξ, hξ⟩ := masterBorelSupportGysin_snd_snd_lof (R := ℂ) X I r hr hcodim g 0 a
  have hzero : 0 + 2 * r = 2 * r := by omega
  have hcast : ∀ (β : ℕ → Type) [∀ i, AddCommMonoid (β i)] [∀ i, Module ℂ (β i)]
      (m n : ℕ) (h : m = n) (x : β m),
      DirectSum.lof ℂ ℕ β m x = DirectSum.lof ℂ ℕ β n (cast (congrArg β h) x) :=
    fun β _ _ m n h x => by cases h; rfl
  let ξ' : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) (2 * r) :=
    cast (congrArg HW hzero) ξ
  have hξ' : P.2.2 (DirectSum.lof ℂ ℕ HZ 0 a) =
      DirectSum.lof ℂ ℕ HW (2 * r) ξ' :=
    hξ.trans (hcast HW (0 + 2 * r) (2 * r) hzero ξ)
  have hpush : P.2.2 (1 : BorelCohomologyRing (ComplexPoint Z) ℂ) =
      DirectSum.lof ℂ ℕ HW (2 * r) ξ' := by
    rw [h1, hξ']
  have hcen : ∀ (t : ℂˣ) (z : ComplexPoint Z),
      Point.continuousMap g.centerComponent (t • z) =
        t • Point.continuousMap g.centerComponent z :=
    masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp)
  have hρ : (masterBorelRestriction (R := ℂ) X I g (P.2.2 1)).2.1 =
      borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hcen
        (P.2.2 1) :=
    congrArg (fun x => x.2.1) (masterBorelRestriction_apply (R := ℂ) X I g (P.2.2 1))
  have hpull : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hcen
        (DirectSum.lof ℂ ℕ HW (2 * r) ξ') =
      DirectSum.lof ℂ ℕ HZ (2 * r)
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent)
          hcen (2 * r)).hom ξ') :=
    borelCohomologyRingPullback_apply_of (R := ℂ)
      (Point.continuousMap g.centerComponent) hcen (2 * r) ξ'
  have hUeq : U = borelCohomologyRingPullback (R := ℂ)
      (Point.continuousMap g.centerComponent) hcen (P.2.2 1) := hρ
  have hcomp : U (2 * r) =
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent)
        hcen (2 * r)).hom ξ' := by
    rw [hUeq, hpush, hpull, DirectSum.lof_eq_of]
    exact DirectSum.of_eq_same _ _
  calc U = borelCohomologyRingPullback (R := ℂ)
        (Point.continuousMap g.centerComponent) hcen (P.2.2 1) := hUeq
    _ = DirectSum.lof ℂ ℕ HZ (2 * r)
          ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent)
            hcen (2 * r)).hom ξ') := by rw [hpush, hpull]
    _ = DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z) k : Type)) (2 * r)
          (U (2 * r)) := by
      rw [hcomp, DirectSum.lof_eq_of]

end HodgeAtoms
