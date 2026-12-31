module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial.kunneth_degree_two
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_degree_two
import HodgeAtoms.Nodes.«def».iritani.localized_degree_two_restriction
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX.ordinary_value.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicTopology
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj TensorProduct
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- The Kirwan map to the blowup sends a degree-two class whose restriction to the special
component is `x + c λ` to `x + c D`, with `D` the class of the exceptional divisor. -/
@[blueprint "kirwan_map_x_tilde_degree_two"]
theorem kirwanMapXTilde_of_restriction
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
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    ∀ (hXt : ∀ (t : ℂˣ) (xt : ComplexPoint Bl[X,I]),
        Point.continuousMap g.special (t • xt) = t • Point.continuousMap g.special xt)
      (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2)
      (xT : (TopCat.of (ComplexPoint Bl[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (cT : ℂ),
      DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt 2).hom ξ) =
        ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) (fun _ _ => rfl) (DirectSum.of (fun k : ℕ =>
          ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 xT) +
          cT • borelLambda (ComplexPoint Bl[X,I]) ℂ →
      (kirwanMapXTilde h 2).hom ξ = xT + cT • masterExceptionalDivisorClass X I g := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  refine fun hXt ξ xT cT hT => ?_
  let O : ℕ → Type := fun q =>
    ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q :
      Type)
  let ξt : BorelCohomologyRing (ComplexPoint W[X,I]) ℂ := DirectSum.of (fun k : ℕ =>
    (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 ξ
  obtain ⟨hD, e, heX, heC, hf⟩ := masterBorelKirwanEvaluation X I r hr hcodim g h
  have h1 : (masterBorelRestriction (R := ℂ) X I g ξt).2.2 =
      ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) (fun _ _ => rfl) (DirectSum.of O 2 xT) +
        cT • borelLambda (ComplexPoint Bl[X,I]) ℂ :=
    ((congrArg (fun q => q.2.2) (masterBorelRestriction_apply (R := ℂ) X I g ξt)).trans
      (borelCohomologyRingPullback_apply_of (R := ℂ) (Point.continuousMap g.special) hXt 2 ξ)).trans hT
  refine DirectSum.of_injective (β := O) 2 ?_
  refine (masterKirwanMapTotal_apply_of X I g h 2 ξ).symm.trans ((hf ξt).trans ?_)
  refine (borelTrivialAction_eval_add_smul_lambda (ComplexPoint Bl[X,I]) (fun _ _ => rfl) _ hD e heX
    heC (DirectSum.of O 2 xT) cT _ h1).trans ?_
  exact ((map_add (DirectSum.of O 2) xT _).trans (congrArg (DirectSum.of O 2 xT + ·)
    ((DirectSum.lof ℂ ℕ O 2).map_smul cT (masterExceptionalDivisorClass X I g)))).symm

/-- On each of the three fixed components an equivariant degree-two class of the master blowup is
an ordinary class plus a multiple of `λ`. These six data give its localized restriction and its
three Kirwan images. -/
@[blueprint "master_borel_degree_two_components"]
theorem masterBorel_degree_two_components
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    [PathConnectedSpace (ComplexPoint X)] [PathConnectedSpace (ComplexPoint Z[X,I])]
    [PathConnectedSpace (ComplexPoint Bl[X,I])]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) (ρ : (TopCat.of (ComplexPoint Z[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    ∀ (hX : ∀ (t : ℂˣ) (x : ComplexPoint X),
        Point.continuousMap g.infinityComponent (t • x) =
          t • Point.continuousMap g.infinityComponent x)
      (hZ : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
        Point.continuousMap g.centerComponent (t • z) =
          t • Point.continuousMap g.centerComponent z)
      (hXt : ∀ (t : ℂˣ) (xt : ComplexPoint Bl[X,I]),
        Point.continuousMap g.special (t • xt) = t • Point.continuousMap g.special xt)
      (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2),
      ∃ (xX : (TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (cX : ℂ)
        (xZ : (TopCat.of (ComplexPoint Z[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (cZ : ℂ)
        (xT : (TopCat.of (ComplexPoint Bl[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (cT : ℂ),
        (DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k : Type)) 2
            ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent) hX 2).hom ξ) =
          ordinaryToBorelCohomology (ComplexPoint X) (fun _ _ => rfl) (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 xX) +
            cX • borelLambda (ComplexPoint X) ℂ) ∧
        (DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) k : Type)) 2
            ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent) hZ 2).hom ξ) =
          ordinaryToBorelCohomology (ComplexPoint Z[X,I]) (fun _ _ => rfl) (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 xZ) +
            cZ • borelLambda (ComplexPoint Z[X,I]) ℂ) ∧
        (DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
            ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt 2).hom ξ) =
          ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) (fun _ _ => rfl) (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 xT) +
            cT • borelLambda (ComplexPoint Bl[X,I]) ℂ) ∧
        masterBorelRestrictionHom X I g ((1 : HomogeneousParameterLocalization ℂ)
            ⊗ₜ[MvPolynomial Bool ℂ] (Polynomial.C (DirectSum.of (fun k : ℕ =>
              (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 ξ) :
                BorelLoopCohomologyRing (ComplexPoint W[X,I]) ℂ)) =
          (embedOrdinaryToLocalized (ComplexPoint X) (DirectSum.of (fun k : ℕ =>
              ((TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                (ModuleCat.of ℂ ℂ) k : Type)) 2 xX) + cX • localizedLambda (ComplexPoint X),
            embedOrdinaryToLocalized (ComplexPoint Z[X,I]) (DirectSum.of (fun k : ℕ =>
              ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                (ModuleCat.of ℂ ℂ) k : Type)) 2 xZ) + cZ • localizedLambda (ComplexPoint Z[X,I]),
            embedOrdinaryToLocalized (ComplexPoint Bl[X,I]) (DirectSum.of (fun k : ℕ =>
              ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                (ModuleCat.of ℂ ℂ) k : Type)) 2 xT) + cT • localizedLambda (ComplexPoint Bl[X,I])) ∧
        ConcreteCategory.hom ((equivariantRestrictionMaps g h ρ r hr).1 2) ξ = xX ∧
        ConcreteCategory.hom ((equivariantRestrictionMaps g h ρ r hr).2.1 2) ξ =
          xT + cT • masterExceptionalDivisorClass X I g ∧
        ConcreteCategory.hom (equivariantRestrictionMaps g h ρ r hr).2.2 ξ =
          xZ + cZ • (((r : ℂ) - 1)⁻¹ • ρ) := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  refine fun hX hZ hXt ξ => ?_
  obtain ⟨xX, cX, hxX⟩ := borelTrivialAction_degree_two (ComplexPoint X) (fun _ _ => rfl)
    ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent) hX 2).hom ξ)
  obtain ⟨xZ, cZ, hxZ⟩ := borelTrivialAction_degree_two (ComplexPoint Z[X,I]) (fun _ _ => rfl)
    ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent) hZ 2).hom ξ)
  obtain ⟨xT, cT, hxT⟩ := borelTrivialAction_degree_two (ComplexPoint Bl[X,I]) (fun _ _ => rfl)
    ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt 2).hom ξ)
  refine ⟨xX, cX, xZ, cZ, xT, cT, hxX, hxZ, hxT, ?_, ?_, ?_, ?_⟩
  · exact (masterBorelRestrictionHom_apply X I g _).trans (Prod.ext
      (localizedBorelPullback_degree_two (ComplexPoint X) _ hX ξ xX cX hxX) (Prod.ext
        (localizedBorelPullback_degree_two (ComplexPoint Z[X,I]) _ hZ ξ xZ cZ hxZ)
        (localizedBorelPullback_degree_two (ComplexPoint Bl[X,I]) _ hXt ξ xT cT hxT)))
  · exact kirwanMapX_of_restriction X I g hX ξ xX cX hxX
  · exact kirwanMapXTilde_of_restriction X I r hr hcodim g h hXt ξ xT cT hxT
  · exact kappaZ_of_restriction Z[X,I] W[X,I] g.centerComponent _ ρ r hr hZ ξ xZ cZ hxZ

end HodgeAtoms
