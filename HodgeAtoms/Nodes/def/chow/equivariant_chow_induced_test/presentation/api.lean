module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.product_underlying.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.flatness.represented_open
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.to_point
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))

/-- The data underlying an induced test: an action `E` of the source torus over the source of
the original test, a unit of torus induction from `E`, and an identification of the quotient of
`E` with the mixed space, all compatible up to 2-isomorphism. The projection from `E` is flat of
pure relative dimension the dimension of the representation. -/
theorem IsEquivariantChowInducedTest.exists_presentation (ρ : Torus s ⟶ Torus r)
    {X : AffineEquivariantDMStack k r} (g : EquivariantChowTest (X.restrictGroup ρ))
    {j : ℤ} (a : EdidinGrahamStablePair (K := k) s j g.source.toStackOver.chowDimension)
    (w : EquivariantChowTest X)
    (e : StackOver.Hom (stackActionQuotient (Torus r) w.source.stack w.source.action)
      (a.mixed (stackActionQuotientForget (Torus s) g.source.stack g.source.action)))
    (h : IsEquivariantChowInducedTest ρ g a w e) :
    ∃ (E : AffineEquivariantDMStack k s) (p : E.action.action ⟶ g.source.action.action)
      (i : E.action.action ⟶ (w.source.action.restrictGroup (yonedaGrp.map ρ)).action)
      (q : StackOver.Hom (stackActionQuotient (Torus s) E.stack E.action)
        (a.mixed (stackActionQuotientForget (Torus s) g.source.stack g.source.action))),
      IsFlatMorphismDMStacks (coherentActionUnderlyingMap (Torus s) E.stack E.action
        g.source.stack g.source.action p).left ∧
      IsPureRelativeDimensionDMStacks (coherentActionUnderlyingMap (Torus s) E.stack E.action
        g.source.stack g.source.action p).left a.pair.dimension ∧
      IsTorusInductionUnit ρ E w.source i ∧
      Nonempty (i ≫ CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
        (A := w.source.action) (A' := X.action) w.hom ≅ p ≫ g.hom) ∧
      (∀ x : Scheme.{u}ᵒᵖ, (q.left.app ⟨x⟩).toFunctor.IsEquivalence) ∧
      Nonempty (@Iso ((stackActionQuotient (Torus s) E.stack E.action).X.toSchPseudofunctor ⟶
          (stackActionQuotient (Torus s) g.source.stack g.source.action).X.toSchPseudofunctor) _
        (q.left ≫ (a.toQuotient
          (stackActionQuotientForget (Torus s) g.source.stack g.source.action)).left)
        (stackActionQuotientMap (Torus s) E.stack g.source.stack E.action g.source.action
          p).left) ∧
      Nonempty (@Iso (E.toStackOver.X.toSchPseudofunctor ⟶
          (a.mixed (stackActionQuotientForget (Torus s) g.source.stack
            g.source.action)).X.toSchPseudofunctor) _
        ((stackActionQuotientAtlasMap (Torus s) E.stack E.action).left ≫ q.left)
        ((coherentActionUnderlyingMap (Torus s) E.stack E.action w.source.stack
            (w.source.action.restrictGroup (yonedaGrp.map ρ)) i).left ≫
          (stackActionQuotientAtlasMap (Torus r) w.source.stack w.source.action).left ≫
            e.left)) := by
  obtain ⟨U, E, hU, -, f, i, q, hf, hi, hw, hq, -, ⟨c, hc⟩, ⟨d, hd⟩⟩ := h
  have hp := equivariantChowToPoint_flat_pure U _ (representedOpen_isPureRelativeDimension a U hU)
  obtain ⟨_, hsq⟩ := exists_isTwoCartesian_underlying_coherentActionFibreProjection (Torus s)
    _ g.source.stack U.stack E.stack _ g.source.action U.action E.action
    (equivariantChowToPoint g.source) (equivariantChowToPoint U) f hf
  have hfp := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hsq) hp.1 hp.2
  exact ⟨E, _, i, q, hfp.1, hfp.2, hi, hw, hq, nonempty_iso_of_modification_isIso c hc,
    nonempty_iso_of_modification_isIso d hd⟩

end HodgeAtoms.Stack
