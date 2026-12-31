module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial.kunneth_substitution
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass.complex_integral_class
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.api

@[expose] public noncomputable section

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


/-- Identify the existing Kirwan map with polynomial substitution after the actual
special-component restriction. -/
@[blueprint "master_borel_kirwan_evaluation"]
theorem masterBorelKirwanEvaluation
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
    let D : OrdinaryCohomologyRing (ComplexPoint Xt) ℂ :=
      DirectSum.of _ 2 (masterExceptionalDivisorClass X I g)
    let ρ := masterBorelRestriction X I g
    ∃ (hD : ∀ a, Commute a D)
      (e : Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt) ℂ) ≃+*
        BorelCohomologyRing (ComplexPoint Xt) ℂ),
      e Polynomial.X = borelLambda (ComplexPoint Xt) ℂ ∧
      (∀ a, e (Polynomial.C a) = ordinaryToBorelCohomology (ComplexPoint Xt) (fun _ _ => rfl) a) ∧
      ∀ f, masterKirwanMapTotal X I g h f =
        Polynomial.eval₂RingHom' (RingHom.id _) D hD (e.symm (ρ f).2.2) := by
  classical
  intro W Xt Z D ρ
  let := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let := complexPoint_continuousSMul W[X,I]
  let : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let := trivialTorusAction_continuousSMul (ComplexPoint X)
  let : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  let := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  let : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  let := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  have hXt : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I]),
      Point.continuousMap g.special (t • x) = t • Point.continuousMap g.special x :=
    masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl) (iF := g.special) (by simp)
  obtain ⟨e, heC, heX⟩ :=
    borelTrivialActionPolynomial (ComplexPoint Bl[X,I]) (fun _ _ => rfl)
  have hD : ∀ a : OrdinaryCohomologyRing (ComplexPoint Bl[X,I]) ℂ, Commute a D :=
    ordinaryCohomologyRing_commute_of_even (ComplexPoint Bl[X,I]) even_two
      (masterExceptionalDivisorClass X I g)
  refine ⟨hD, e, heX, heC, ?_⟩
  let φ : BorelCohomologyRing (ComplexPoint W[X,I]) ℂ →+
      OrdinaryCohomologyRing (ComplexPoint Bl[X,I]) ℂ :=
    (masterKirwanMapTotal X I g h).toAddMonoidHom
  let ψ : BorelCohomologyRing (ComplexPoint W[X,I]) ℂ →+
      OrdinaryCohomologyRing (ComplexPoint Bl[X,I]) ℂ :=
    (Polynomial.eval₂RingHom' (RingHom.id _) D hD).toAddMonoidHom.comp
      (e.symm.toRingHom.toAddMonoidHom.comp ((AddMonoidHom.snd _ _).comp
        ((AddMonoidHom.snd _ _).comp ρ.toRingHom.toAddMonoidHom)))
  suffices hφ : φ = ψ from fun f => DFunLike.congr_fun hφ f
  refine DirectSum.addHom_ext fun k a => ?_
  let b : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k :=
    (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt k).hom a
  have hall := masterBorelRestriction_apply (R := ℂ) X I g (DirectSum.of (fun q : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) q : Type)) k a)
  have hlast := congrArg (fun v => v.2.2) hall
  have hrestr : (ρ (DirectSum.of (fun q : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) q : Type)) k a)).2.2 =
      DirectSum.of (fun q : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) q : Type)) k b :=
    hlast.trans
      (borelCohomologyRingPullback_apply_of (Point.continuousMap g.special) hXt k a)
  have hdeg : (kirwanMapXTilde h k).hom a = _ :=
    ConcreteCategory.congr_hom (kirwanMapXTilde_eq_borelRestriction_comp_espec h k hXt) a
  have hsub := kunneth_evaluation_eq_eval₂ (ComplexPoint Bl[X,I]) (fun _ _ => rfl)
    (masterExceptionalDivisorClass X I g) hD e heX heC k b
  have hclass := masterExceptionalDivisorClass_eq_complexIntegralClass X I g h
  refine (masterKirwanMapTotal_apply_of X I g h k a).trans (Eq.trans ?_ (hsub.trans
    (congrArg (fun v => Polynomial.eval₂RingHom' (RingHom.id _) D hD (e.symm v)) hrestr).symm))
  refine congrArg (DirectSum.of (fun q : ℕ =>
    ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) k) (hdeg.trans ?_)
  rw [hclass]
  rfl

end HodgeAtoms
