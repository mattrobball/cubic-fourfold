module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_stable_map_target
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- The Kirwan maps to `X` and to the blowup `X̃` send the equivariant parameter `λ` to `0` and
to the class of the exceptional divisor. -/
@[blueprint "master_kirwan_maps_lambda"]
theorem masterKirwanMaps_borelLambda
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    (kirwanMapX g 2).hom (borelLambda (ComplexPoint W[X,I]) ℂ 2) = 0 ∧
      (kirwanMapXTilde h 2).hom (borelLambda (ComplexPoint W[X,I]) ℂ 2) =
        masterExceptionalDivisorClass X I g := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  have hall := masterBorelRestriction_apply (R := ℂ) X I g (borelLambda (ComplexPoint W[X,I]) ℂ)
  constructor
  · have hX : (masterBorelRestriction (R := ℂ) X I g (borelLambda (ComplexPoint W[X,I]) ℂ)).1 =
        borelLambda (ComplexPoint X) ℂ * 1 :=
      ((congrArg Prod.fst hall).trans (borelCohomologyRingPullback_lambda _ _)).trans
        (mul_one _).symm
    have h0 := kirwanMapX_eq_zero_of_restriction_eq_lambda_mul X I g
      (borelLambda (ComplexPoint W[X,I]) ℂ) 1 hX
    refine DirectSum.of_injective (β := fun q => ((TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) 2 ?_
    let φ : ∀ d : ℕ, (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) d : Type) →ₗ[ℂ]
        OrdinaryCohomologyRing (ComplexPoint X) ℂ := fun d =>
      (DirectSum.lof ℂ ℕ (fun q => ((TopCat.of (ComplexPoint X)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) d).comp (kirwanMapX g d).hom
    have h2 : DirectSum.toModule ℂ ℕ _ φ (DirectSum.lof ℂ ℕ
        (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) q : Type)) 2
        (borelLambda (ComplexPoint W[X,I]) ℂ 2)) =
        φ 2 (borelLambda (ComplexPoint W[X,I]) ℂ 2) := DirectSum.toModule_lof ℂ 2 _
    have h3 : DirectSum.toModule ℂ ℕ _ φ (borelLambda (ComplexPoint W[X,I]) ℂ) = 0 := h0
    exact (h2.symm.trans ((congrArg (DirectSum.toModule ℂ ℕ _ φ)
      (of_borelLambda_two (ComplexPoint W[X,I]) ℂ)).trans h3)).trans (map_zero _).symm
  · obtain ⟨hD, e, heX, -, hf⟩ := masterBorelKirwanEvaluation X I r hr hcodim g h
    have hT : (masterBorelRestriction (R := ℂ) X I g (borelLambda (ComplexPoint W[X,I]) ℂ)).2.2 =
        borelLambda (ComplexPoint Bl[X,I]) ℂ :=
      (congrArg (fun q => q.2.2) hall).trans (borelCohomologyRingPullback_lambda _ _)
    have h1 := hf (borelLambda (ComplexPoint W[X,I]) ℂ)
    have h2 : e.symm (borelLambda (ComplexPoint Bl[X,I]) ℂ) = Polynomial.X := by
      rw [RingEquiv.symm_apply_eq, heX]
    refine DirectSum.of_injective (β := fun q => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) 2 ?_
    refine (masterKirwanMapTotal_apply_of X I g h 2 (borelLambda (ComplexPoint W[X,I]) ℂ 2)).symm.trans ?_
    refine (congrArg (masterKirwanMapTotal X I g h)
      (of_borelLambda_two (ComplexPoint W[X,I]) ℂ)).trans (h1.trans ?_)
    rw [hT, h2, Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_X]

end HodgeAtoms
