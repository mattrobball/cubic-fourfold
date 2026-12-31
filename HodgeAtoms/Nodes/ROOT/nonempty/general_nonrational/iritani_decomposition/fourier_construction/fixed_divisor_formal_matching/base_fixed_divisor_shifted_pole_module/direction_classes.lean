module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_infinity_weight_class
import HodgeAtoms.Nodes.«def».iritani.master_borel_fixed_detection
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api

import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The infinity weight is quadratic, and its complement is killed by any
power whose restriction to the base vanishes. -/
theorem exists_master_quadratic_direction
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := masterBlowup X I
    letI : ModObj (Grp.X T) W := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.hom))) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.hom))))
    letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.hom))) :=
      trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.hom)))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.hom))) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.hom))))
    letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.hom))) :=
      trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.hom)))
    let ρ := masterBorelRestriction (R := ℂ) X I g
    let lam := borelLambda (ComplexPoint W) ℂ
    ∃ u : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2,
      let weight : BorelCohomologyRing (ComplexPoint W) ℂ := DirectSum.of
        (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k : Type)) 2 u
      (ρ weight).1 = 0 ∧ (ρ weight).2 = (ρ lam).2 ∧ weight * weight = lam * weight ∧
      ∀ (ξ : BorelCohomologyRing (ComplexPoint W) ℂ) (q : ℕ),
        (ρ ξ).1 ^ q = 0 → ξ ^ q * (lam - weight) = 0 := by
  intro W
  let : ModObj (Grp.X T) W := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
  let : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
  let : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.hom))))
  let : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.hom))) :=
    trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.hom)))
  let : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.hom))))
  let : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.hom))) :=
    trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.hom)))
  let : ModObj (Grp.X T) Pline := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Pline) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Pline) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let := complexPoint_continuousSMul Pline
  intro ρ lam
  obtain ⟨hpr, u, hu⟩ := exists_master_infinity_weight_class X I g
  rw [borelCohomologyRingPullback_apply_of] at hu
  refine ⟨(borelRestriction (ModuleCat.of ℂ ℂ)
    (Point.continuousMap (masterBlowupBlowdown X I ≫ snd X Pline)) hpr 2).hom u, ?_⟩
  intro weight
  have h1 : (ρ weight).1 = 0 := congrArg Prod.fst hu
  have h2 : (ρ weight).2 = (ρ lam).2 := by
    have h := congrArg Prod.snd hu
    unfold ρ lam
    rw [masterBorelRestriction_apply X I g (borelLambda (ComplexPoint W) ℂ)]
    refine h.trans ?_
    apply Prod.ext
    · exact (borelCohomologyRingPullback_lambda (R := ℂ) (Point.continuousMap g.centerComponent)
        (masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp))).symm
    · exact (borelCohomologyRingPullback_lambda (R := ℂ) (Point.continuousMap g.special)
        (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl) (iF := g.special)
          (by simp))).symm
  have hinj : Function.Injective ρ := masterBorelFixedDetection X I r hr hcodim g
  refine ⟨h1, h2, hinj ?_, ?_⟩
  · rw [map_mul, map_mul]
    exact Prod.ext (by simp only [Prod.fst_mul, h1, mul_zero])
      (by simp only [Prod.snd_mul, h2])
  · intro ξ q hq
    apply hinj
    rw [map_mul, map_pow, map_sub, map_zero]
    apply Prod.ext
    · simp only [Prod.fst_mul, Prod.pow_fst, hq, zero_mul, Prod.fst_zero]
    · simp only [Prod.snd_mul, Prod.snd_sub, h2, sub_self, mul_zero, Prod.snd_zero]

end HodgeAtoms
