module
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.fixed_square
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.square_cancel
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.square_strict
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
public section

open CategoryTheory Opposite Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u v w w' v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

namespace HodgeAtoms.Stack
open AlgebraicGeometry TauCeti.AlgebraicGeometry

/-- A marked square of stacks obtained from strictly commuting functors on total categories. -/
theorem mixedSquareStackModel {S : Scheme.{0}}
    (F P H Y : StackInGroupoids.{0})
    (q : StackInGroupoids.Hom P H) (p : StackInGroupoids.Hom F Y)
    (k : StackInGroupoids.Hom F P) (t : StackInGroupoids.Hom Y H)
    {TH : Type u₇} [Category.{v₇} TH]
    {B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {D : LocallyDiscrete THᵒᵖ ⥤ᵖ Cat.{v₆,u₆}}
    (K' : B.CoGrothendieck ⥤ D.CoGrothendieck) (t' : Over S ⥤ TH)
    (cF : F.toSchPseudofunctor.CoGrothendieck ⥤ B.CoGrothendieck) (cP : P.toSchPseudofunctor.CoGrothendieck ⥤ D.CoGrothendieck)
    (cH : H.toSchPseudofunctor.CoGrothendieck ⥤ TH) (cY : Y.toSchPseudofunctor.CoGrothendieck ⥤ Over S)
    [cF.IsEquivalence] [cP.IsEquivalence] [cH.IsEquivalence] [cY.IsEquivalence]
    (eQ : CoGrothendieck.map q ⋙ cH ≅ cP ⋙ CoGrothendieck.forget D)
    (ep : CoGrothendieck.map p ⋙ cY ≅ cF ⋙ CoGrothendieck.forget B)
    (eK : CoGrothendieck.map k ⋙ cP ≅ cF ⋙ K')
    (et : CoGrothendieck.map t ⋙ cH ≅ cY ⋙ t')
    (ε : K' ⋙ CoGrothendieck.forget D = CoGrothendieck.forget B ⋙ t')
    (hep : ∀ x, ∃ h, (Over.forget S).map (ep.hom.app x) = eqToHom h)
    (full : ∀ {x y : B.CoGrothendieck} (n : K'.obj x ⟶ K'.obj y) (g : x.base ⟶ y.base),
      n.base ≫ eqToHom (Functor.congr_obj ε y) = eqToHom (Functor.congr_obj ε x) ≫ t'.map g →
        ∃! h : x ⟶ y, h.base = g ∧ K'.map h = n)
    (ess : ∀ (y : D.CoGrothendieck) (c : Over S) (ζ : y.base ≅ t'.obj c),
      ∃ (z : B.CoGrothendieck) (hz : z.base = c) (i : y ≅ K'.obj z),
        i.hom.base ≫ eqToHom (Functor.congr_obj ε z) ≫ t'.map (eqToHom hz) = ζ.hom) :
    ∃ β : k ≫ q ≅ p ≫ t, IsTwoCartesianWithCell (F := P) (X := H) (F' := F) (X' := Y)
      q t k p β ∧ ∀ x : F.toSchPseudofunctor.CoGrothendieck,
      ∃ h : (cF.obj x).base = cY.obj ((CoGrothendieck.map p).obj x),
        eQ.inv.app ((CoGrothendieck.map k).obj x) ≫
          cH.map (totalModificationComponent β x).hom ≫ et.hom.app ((CoGrothendieck.map p).obj x) =
        (eK.hom.app x).base ≫ eqToHom (Functor.congr_obj ε (cF.obj x)) ≫ t'.map (eqToHom h) := by

  refine (mixedSquareStrictModel (F := F.toSchPseudofunctor) (P := P.toSchPseudofunctor)
    (H := H.toSchPseudofunctor) (Y := Y.toSchPseudofunctor)
    (fun _ => P.isGroupoid _) (fun _ => H.isGroupoid _) (fun _ => Y.isGroupoid _)
    q p k t cF cP cH cY eQ ep eK et ε hep full ess).elim fun sq hs => ⟨sq.comm, ?_, hs⟩
  exact IsTwoCartesianWithCell.of_square sq.square sq.apex_eq sq.fst_heq sq.snd_heq
    (TwoCartesianSquareAt.comm_heq sq).symm
end HodgeAtoms.Stack
