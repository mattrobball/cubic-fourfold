module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.expansion_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.clear_denominator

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

/-- A polynomial comparison on just the center and special components after clearing the
positive factors determines the factorial-scaled coefficients at infinity. -/
theorem masterBorel_eval_zero_of_cleared_restrictions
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
      ∀ (m : ℕ) (v : LocalizedBorelLoopCohomology (ComplexPoint W) ℂ)
        (a : ℤ → BorelCohomologyRing (ComplexPoint W) ℂ)
        (q : BorelLoopCohomologyRing (ComplexPoint W) ℂ),
        BorelLoopExpansionAtInfinity (ComplexPoint W) ℂ v a →
        (masterBorelRestrictionHom X I g
          (algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology (ComplexPoint W) ℂ)
            (∏ j ∈ Finset.range m, (MvPolynomial.X true + (j + 1) • MvPolynomial.X false)) * v)).2 =
          (masterBorelRestrictionHom X I g (borelLoopToRational (ComplexPoint W) q)).2 →
        ∀ i : ℤ, m.factorial • (eX.symm (ρ (a i)).1).coeff 0 =
          if 0 ≤ i + m then (eX.symm (ρ (q.coeff (i + m).toNat)).1).coeff 0 else 0 := by
  dsimp only
  intro eX heX m v a q ha hq i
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
  let E : BorelCohomologyRing (ComplexPoint W) ℂ →+
      OrdinaryCohomologyRing (ComplexPoint X) ℂ :=
    { toFun := fun w => (eX.symm (ρ w).1).coeff 0
      map_zero' := by rw [map_zero ρ, Prod.fst_zero, map_zero eX.symm, Polynomial.coeff_zero]
      map_add' := fun x y => by rw [map_add ρ, Prod.fst_add, map_add eX.symm, Polynomial.coeff_add] }
  have hLambda : (ρ (borelLambda (ComplexPoint W) ℂ)).1 = borelLambda (ComplexPoint X) ℂ :=
    (congrArg Prod.fst (masterBorelRestriction_apply (R := ℂ) X I g
      (borelLambda (ComplexPoint W) ℂ))).trans (borelCohomologyRingPullback_lambda _ _)
  have hE : ∀ x, E (borelLambda (ComplexPoint W) ℂ * x) = 0 := by
    intro x
    change (eX.symm (ρ (borelLambda (ComplexPoint W) ℂ * x)).1).coeff 0 = 0
    rw [map_mul ρ, Prod.fst_mul, hLambda, ← heX, map_mul eX.symm, RingEquiv.symm_apply_apply]
    exact Polynomial.coeff_X_mul_zero _
  obtain ⟨b, hb, hscaled⟩ := borelLoopExpansionAtInfinity_clear_positive_factors
    (ComplexPoint W) ℂ E hE ha m
  have hpoly : BorelLoopExpansionAtInfinity (ComplexPoint W) ℂ
      (borelLoopToRational (ComplexPoint W) q)
      (fun j => if 0 ≤ j then q.coeff j.toNat else 0) := by
    rw [borelLoopToRational_apply]
    exact borelPolynomialExpansionAtInfinity (ComplexPoint W) ℂ q
  have hcmp := masterBorel_expansion_eval_zero_infinity_eq X I r hr hcodim g eX heX
    _ _ _ _ hb hpoly hq (i + m)
  have hi := hscaled (i + m)
  rw [add_sub_cancel_right] at hi
  refine hi.symm.trans (hcmp.trans ?_)
  by_cases h : 0 ≤ i + (m : ℤ)
  · simp only [if_pos h]
  · simp only [if_neg h]
    exact map_zero E

end HodgeAtoms
