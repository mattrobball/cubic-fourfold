module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows

import HodgeAtoms.Nodes.«def».stack_layer.total_square_transport
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.vertical

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


open Pseudofunctor

set_option backward.isDefEq.respectTransparency false in
/-- A criterion for a specified square over a scheme using total categories
modelled over its slice, with vertical comparisons on all four edges. -/
theorem twoCartesianSquareAt_of_sliceTotal {S : Scheme.{u}}
    {X Y Z : StackInGroupoids.{u}}
    (k : StackInGroupoids.Hom X Y) (p : StackInGroupoids.Hom X Z)
    (f : StackInGroupoids.Hom Y (schemeStack S)) (g : StackInGroupoids.Hom Z (schemeStack S))
    (cell : @Iso _ Pseudofunctor.StrongTrans.homCategory (k.vcomp f) (p.vcomp g))
    {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (cF : X.toSchPseudofunctor.CoGrothendieck ⥤ A)
    (cP : Y.toSchPseudofunctor.CoGrothendieck ⥤ B)
    (cY : Z.toSchPseudofunctor.CoGrothendieck ⥤ D)
    [cF.IsEquivalence] [cP.IsEquivalence] [cY.IsEquivalence]
    (K' : A ⥤ B) (p' : A ⥤ D) (Q' : B ⥤ Over S) (t' : D ⥤ Over S)
    (w : K' ⋙ Q' = p' ⋙ t')
    (eK : CoGrothendieck.map k ⋙ cP ≅ cF ⋙ K')
    (eQ : CoGrothendieck.map f ⋙ schemeStackTotalFunctor S ≅ cP ⋙ Q')
    (ep : CoGrothendieck.map p ⋙ cY ≅ cF ⋙ p')
    (et : CoGrothendieck.map g ⋙ schemeStackTotalFunctor S ≅ cY ⋙ t')
    (heK : ∀ x, ∃ b, Q'.IsHomLift (𝟙 b) (eK.hom.app x))
    (heQ : ∀ y, ∃ h, (Over.forget S).map (eQ.hom.app y) = eqToHom h)
    (hep : ∀ x, ∃ b, t'.IsHomLift (𝟙 b) (ep.hom.app x))
    (het : ∀ z, ∃ h, (Over.forget S).map (et.hom.app z) = eqToHom h)
    (full : ∀ {a b : A} (n : K'.obj a ⟶ K'.obj b) (m : p'.obj a ⟶ p'.obj b),
      Q'.map n ≫ eqToHom (Functor.congr_obj w b) = eqToHom (Functor.congr_obj w a) ≫ t'.map m →
      ∃! i : a ⟶ b, K'.map i = n ∧ p'.map i = m)
    (ess : ∀ (y : B) (q : D) (ζ : Q'.obj y ≅ t'.obj q),
      ∃ (a : A) (j : y ≅ K'.obj a) (l : q ≅ p'.obj a),
        Q'.map j.hom ≫ eqToHom (Functor.congr_obj w a) = ζ.hom ≫ t'.map l.hom) :
    ∃ sq : TwoCartesianSquareAt f g k p, sq.comm = cell := by
  obtain ⟨eta, hη⟩ := exists_iso_map_comp k f p g cell
  let ε : K' ⋙ Q' ≅ p' ⋙ t' := eqToIso w
  have hη_model : ∀ x, (schemeStackTotalFunctor S).map (eta.hom.app x) =
      eQ.hom.app ((CoGrothendieck.map k).obj x) ≫ Q'.map (eK.hom.app x) ≫
        ε.hom.app (cF.obj x) ≫ t'.map (ep.inv.app x) ≫
          et.inv.app ((CoGrothendieck.map p).obj x) := by
    intro x
    obtain ⟨b, hb⟩ := heK x
    obtain ⟨d, hd⟩ := hep x
    have hi : t'.IsHomLift (𝟙 d) (ep.app x).hom := hd
    have hm : ∃ h, (schemeStackTotalFunctor S ⋙ Over.forget S).map (eta.hom.app x) =
        eqToHom h := by
      rw [schemeStackTotalFunctor_forget]
      exact ⟨rfl, congrArg CoGrothendieck.Hom.base (hη x)⟩
    exact vertical_square_composite (Over.forget S)
      ((schemeStackTotalFunctor S).map (eta.hom.app x))
      (eQ.hom.app ((CoGrothendieck.map k).obj x)) (Q'.map (eK.hom.app x))
      (ε.hom.app (cF.obj x)) (t'.map (ep.inv.app x)) (et.app ((CoGrothendieck.map p).obj x))
      hm (heQ _) (map_eqToHom_of_isHomLift Q' (Over.forget S) (eK.hom.app x) hb)
      ⟨_, (congrArg (Over.forget S).map (CategoryTheory.eqToHom_app w (cF.obj x))).trans
        (eqToHom_map (Over.forget S) _)⟩
      (map_eqToHom_of_isHomLift t' (Over.forget S) (ep.inv.app x)
        (IsHomLift.lift_id_inv t' d (ep.app x))) (het _)
  exact exists_twoCartesianSquareAt_of_total f g k p Y.isGroupoid (schemeStack S).isGroupoid
    Z.isGroupoid cell eta (fun T y => (hη ⟨T, y⟩).symm)
    (fun β m h => full_transport eK eQ ep et ε eta hη_model
      (fun {a b} n m hn => full (a := a) (b := b) n m
        (by simpa only [ε, eqToIso.hom, CategoryTheory.eqToHom_app] using hn)) β m h)
    (fun b c i => ess_transport eK eQ ep et ε eta hη_model
      (fun y q ζ => by
        obtain ⟨z, j, l, hj⟩ := ess y q ζ
        exact ⟨z, j, l, by simpa only [ε, eqToIso.hom, CategoryTheory.eqToHom_app] using hj⟩)
      b c i)

end HodgeAtoms.Stack
