module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftComparisonSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftComparisonSquare.api

/-!
# The components of a restricted lift

A lift of a diagram over a thickening is restricted along a morphism of thickenings, and its diagram is then
identified with a given one. The two components of its new identification are computed.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Fibre" X:max T:max => (StackInGroupoids.toSchPseudofunctor X).obj (.mk (op T))
set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor
set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor
set_option quotPrecheck false in
/-- The functor from the fibre over the thickening to the lifting diagrams. -/
local notation "Diagrams" i:max p:max =>
  (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj (squareZeroLiftComparisonSquare i p)

/-- Cancellation of three pairs of inverse maps. -/
private theorem cancel_five {C : Type*} [Category C] {A₀ A₁ A₂ A₃ : C} (s : A₀ ⟶ A₁) (r : A₁ ⟶ A₂) (e : A₂ ⟶ A₃)
    (e' : A₃ ⟶ A₂) (r' : A₂ ⟶ A₁) (s' : A₁ ⟶ A₀) (h₂ : e ≫ e' = 𝟙 _) (h₃ : r ≫ r' = 𝟙 _) (h₄ : s ≫ s' = 𝟙 _) :
    (s ≫ r ≫ e) ≫ e' ≫ r' ≫ s' = 𝟙 A₀ := by
  simp only [Category.assoc]
  rw [reassoc_of% h₂, reassoc_of% h₃, h₄]

/-- Cancellation of the last pair of inverse maps. -/
private theorem cancel_last {C : Type*} [Category C] {A₀ A₁ A₂ A₃ : C} (s : A₀ ⟶ A₁) (r : A₁ ⟶ A₂) (e : A₂ ⟶ A₃)
    (e' : A₃ ⟶ A₂) (h₂ : e ≫ e' = 𝟙 _) : (s ≫ r ≫ e) ≫ e' = s ≫ r := by
  rw [Category.assoc, Category.assoc, h₂, Category.comp_id]

variable {X S : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'}
  {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b) (p : StackInGroupoids.Hom X S)
  (d : CategoricalPullback (component p T) (restrict S i)) (F : Fibre X T') (φ : (Diagrams i p).obj F ≅ d)
  (d' : CategoricalPullback (component p U) (restrict S j))
  (e : (squareZeroLiftingDiagramRestriction w p).obj d ≅ d')

/-- The first component of the identification of a restricted lift. -/
theorem restrictedLift_fst :
    (((squareZeroLiftComparisonRestrictionIso w p).app F).symm ≪≫
        (squareZeroLiftingDiagramRestriction w p).mapIso φ ≪≫ e).hom.fst ≫ e.inv.fst ≫
      (restrict X a).map φ.inv.fst ≫ (squareZeroRestrictionSquareIso X w).hom.app F =
    𝟙 ((restrict X j).obj ((restrict X b).obj F)) := by
  have h₁ : (((squareZeroLiftComparisonRestrictionIso w p).app F).symm ≪≫
        (squareZeroLiftingDiagramRestriction w p).mapIso φ ≪≫ e).hom.fst =
      (squareZeroRestrictionSquareIso X w).inv.app F ≫ (restrict X a).map φ.hom.fst ≫ e.hom.fst :=
    congrArg (· ≫ (restrict X a).map φ.hom.fst ≫ e.hom.fst) (squareZeroLiftComparisonRestrictionIso_inv_app_fst w p F)
  have h₂ : e.hom.fst ≫ e.inv.fst = 𝟙 _ := congrArg CategoricalPullback.Hom.fst e.hom_inv_id
  have h₃ : (restrict X a).map φ.hom.fst ≫ (restrict X a).map φ.inv.fst = 𝟙 _ :=
    ((restrict X a).map_comp _ _).symm.trans
      ((congrArg (restrict X a).map (congrArg CategoricalPullback.Hom.fst φ.hom_inv_id)).trans
        ((restrict X a).map_id _))
  have h₄ : (squareZeroRestrictionSquareIso X w).inv.app F ≫ (squareZeroRestrictionSquareIso X w).hom.app F = 𝟙 _ :=
    (squareZeroRestrictionSquareIso X w).inv_hom_id_app F
  refine (congrArg (· ≫ _) h₁).trans ?_
  exact cancel_five _ _ _ _ _ _ h₂ h₃ h₄

/-- The second component of the identification of a restricted lift. -/
theorem restrictedLift_snd :
    (((squareZeroLiftComparisonRestrictionIso w p).app F).symm ≪≫
        (squareZeroLiftingDiagramRestriction w p).mapIso φ ≪≫ e).hom.snd ≫ e.inv.snd =
      (p.naturality b.op.toLoc).hom.toNatTrans.app F ≫ (restrict S b).map φ.hom.snd := by
  have h₁ : (((squareZeroLiftComparisonRestrictionIso w p).app F).symm ≪≫
        (squareZeroLiftingDiagramRestriction w p).mapIso φ ≪≫ e).hom.snd =
      (p.naturality b.op.toLoc).hom.toNatTrans.app F ≫ (restrict S b).map φ.hom.snd ≫ e.hom.snd :=
    congrArg (· ≫ (restrict S b).map φ.hom.snd ≫ e.hom.snd) (squareZeroLiftComparisonRestrictionIso_inv_app_snd w p F)
  have h₂ : e.hom.snd ≫ e.inv.snd = 𝟙 _ := congrArg CategoricalPullback.Hom.snd e.hom_inv_id
  refine (congrArg (· ≫ _) h₁).trans ?_
  exact cancel_last _ _ _ _ h₂

end HodgeAtoms.Stack
