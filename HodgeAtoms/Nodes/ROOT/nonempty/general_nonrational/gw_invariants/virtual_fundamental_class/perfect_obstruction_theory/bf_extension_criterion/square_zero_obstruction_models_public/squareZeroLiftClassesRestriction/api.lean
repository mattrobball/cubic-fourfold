module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftClassesRestriction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftClassesRestriction

/-!
# The restriction of the class of a lift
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

variable {X S : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'}
  {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b) (p : StackInGroupoids.Hom X S)
  (g : Fibre X T) (s : Fibre S T') (γ : (component p T).obj g ≅ (restrict S i).obj s)

/-- The identification of the image of an object under a morphism of cospans of categories. -/
private theorem transform_iso_hom {A B C A' B' C' : Type*} [Category A] [Category B] [Category C]
    [Category A'] [Category B'] [Category C'] {F : A ⥤ B} {G : C ⥤ B} {F' : A' ⥤ B'} {G' : C' ⥤ B'}
    (W : CatCospanTransform F G F' G') (l : CategoricalPullback F G) :
    (((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
      (((CategoricalPullback.CatCommSqOver.transform _).obj W).obj
        ((CategoricalPullback.toCatCommSqOver _ _ _).obj (𝟭 _)))).obj l).iso.hom =
      W.squareLeft.iso.inv.app l.fst ≫ W.base.map l.iso.hom ≫ W.squareRight.iso.hom.app l.snd := by
  simp [CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback,
    CategoricalPullback.CatCommSqOver.transform, CategoricalPullback.toCatCommSqOver]
  rfl

/-- The restriction of the class of a lift is the class of the restricted object, with the restricted
identification of its diagram. -/
theorem squareZeroLiftClassesRestriction_mk
    (l : CategoricalPullback (Diagrams i p) ((Functor.const (Discrete PUnit.{1})).obj
      (⟨g, s, γ⟩ : CategoricalPullback (component p T) (restrict S i)))) :
    squareZeroLiftClassesRestriction w p g s γ
        (Quotient.mk (isIsomorphicSetoid (squareZeroLiftCategory i p g s γ)) l) =
      Quotient.mk (isIsomorphicSetoid (squareZeroLiftCategory j p _ _ _))
        (⟨(restrict X b).obj l.fst, l.snd, ((squareZeroLiftComparisonRestrictionIso w p).app l.fst).symm ≪≫
          (squareZeroLiftingDiagramRestriction w p).mapIso l.iso⟩ :
        CategoricalPullback (Diagrams j p) ((Functor.const (Discrete PUnit.{1})).obj
          ((squareZeroLiftingDiagramRestriction w p).obj ⟨g, s, γ⟩))) := by
  refine Quotient.sound ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
  refine ((congrArg (· ≫ _) ((Diagrams j p).map_id _)).trans (Category.id_comp _)).trans
    (Eq.trans ?_ ((congrArg (_ ≫ ·) (((Functor.const (Discrete PUnit.{1})).obj
      ((squareZeroLiftingDiagramRestriction w p).obj ⟨g, s, γ⟩)).map_id _)).trans (Category.comp_id _)).symm)
  let W : CatCospanTransform (Diagrams i p) ((Functor.const (Discrete PUnit.{1})).obj
        (⟨g, s, γ⟩ : CategoricalPullback (component p T) (restrict S i)))
        (Diagrams j p) ((Functor.const (Discrete PUnit.{1})).obj
          ((squareZeroLiftingDiagramRestriction w p).obj ⟨g, s, γ⟩)) :=
    { left := restrict X b
      base := squareZeroLiftingDiagramRestriction w p
      right := 𝟭 _
      squareLeft := ⟨squareZeroLiftComparisonRestrictionIso w p⟩
      squareRight := ⟨NatIso.ofComponents (fun _ => Iso.refl _)⟩ }
  have h := transform_iso_hom W l
  refine Eq.trans ?_ h.symm
  exact congrArg (((squareZeroLiftComparisonRestrictionIso w p).inv.app l.fst) ≫ ·)
    (Category.comp_id ((squareZeroLiftingDiagramRestriction w p).map l.iso.hom)).symm

end HodgeAtoms.Stack
