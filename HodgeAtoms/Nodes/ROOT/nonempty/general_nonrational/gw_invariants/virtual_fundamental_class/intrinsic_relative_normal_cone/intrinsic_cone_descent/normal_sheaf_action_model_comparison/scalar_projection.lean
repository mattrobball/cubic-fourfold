module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_action_comparison_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line_native
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.coordinate_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.vertical
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open Pseudofunctor.CoGrothendieck (map)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "RingOnSchemes(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj

open TauCeti.Stack.twoFiberProduct (fst snd)

/-- The two strict comparisons of section coordinates commute with
projection from the action domain to the scalar line. -/
theorem scalarProjection_of_coordinates {Base : Scheme.{0}}
    {X N : StackInGroupoids.{0}} (π : StackInGroupoids.Hom N X)
    (p : StackInGroupoids.Hom X (schemeStack Base))
    {F G : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}} (q : G ⟶ F)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck)
    (M : N.toSchPseudofunctor.CoGrothendieck ⥤ G.CoGrothendieck)
    (hE : E ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
    (hM : M ⋙ map q = map π ⋙ E) :
    let a := snd.{1,0} (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p
    let b := scalarProdSnd (RingOnSchemes(Base)) F
    ∀ (S : (HodgeAtoms.Cones.a1OfX X p).CoGrothendieck ⥤
        (scalarProdPseudofunctor (RingOnSchemes(Base)) F).CoGrothendieck)
      (D : (HodgeAtoms.Cones.actionDomain X N π p).CoGrothendieck ⥤
        (TauCeti.Stack.twoFiberProduct.{2,1,0,1} b q).CoGrothendieck),
      S ⋙ map b = map a ⋙ E →
      D ⋙ map (snd.{2,1} b q) = map (snd.{1,0} a π) ⋙ M →
      ∀ (l : ∀ x, (S.obj x).base.left = x.base) (r : ∀ x, (D.obj x).base.left = x.base),
      (∀ x, l x ▸ (show Γ((S.obj x).base.left, ⊤) from (S.obj x).fiber.1.as.down) =
        x.fiber.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit)) →
      (∀ x, r x ▸ (show Γ((D.obj x).base.left, ⊤) from (D.obj x).fiber.fst.1.as.down) =
        x.fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit)) →
      Nonempty (map (fst.{1,0} a π) ⋙ S ≅ D ⋙ map (fst.{2,1} b q)) := by
  intro a b S D hs hd l r hl hr
  let U := Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base
  let L := map (fst.{1,0} a π) ⋙ S
  let R := D ⋙ map (fst.{2,1} b q)
  obtain ⟨i,hi,-⟩ := twoFiberProduct_total_vertical.{1,0} a π
  obtain ⟨j,-,hj⟩ := twoFiberProduct_total_vertical.{2,1} b q
  have left : L ⋙ map b = (map (fst.{1,0} a π) ⋙ map a) ⋙ E :=
    congrArg (fun H => map (fst.{1,0} a π) ⋙ H) hs
  have right : (map (snd.{1,0} a π) ⋙ map π) ⋙ E = D ⋙ map (snd.{2,1} b q) ⋙ map q :=
    (congrArg (fun H => map (snd.{1,0} a π) ⋙ H) hM.symm).trans
      (congrArg (fun H => H ⋙ map q) hd.symm)
  let e : L ⋙ map b ≅ R ⋙ map b := eqToIso left ≪≫ Functor.isoWhiskerRight i E ≪≫
    eqToIso right ≪≫ Functor.isoWhiskerLeft D j.symm
  obtain ⟨hf,hm,-⟩ := scalarProdSnd_coordinates F
  obtain ⟨k,-⟩ := iso_of_section_coordinates (map b) U
    (fun x => x.fiber.1.as.down) hm L R e
    (Pseudofunctor.CoGrothendieck.forget (HodgeAtoms.Cones.actionDomain X N π p))
    (fun x => x.fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit))
    (fun x => l ((map (fst.{1,0} a π)).obj x)) r
    (fun x => hl ((map (fst.{1,0} a π)).obj x)) hr (by
      intro x
      have hi' : U.map (E.map (i.hom.app x)) = eqToHom
          (congrArg (fun H => (H.obj ((map (fst.{1,0} a π) ⋙ map a).obj x))) hE |>.trans
            (congrArg (fun H => H.obj ((map (snd.{1,0} a π) ⋙ map π).obj x)) hE).symm) := by
        have t := Functor.congr_hom hE (i.hom.app x)
        change U.map (E.map (i.hom.app x)) = _ at t
        rw [t]
        change eqToHom _ ≫ (i.hom.app x).base ≫ eqToHom _ = _
        rw [hi x]
        have aux {A B C : Scheme.{0}} (u : A = B) (v : B = C) (w : A = C) :
            eqToHom u ≫ 𝟙 B ≫ eqToHom v = eqToHom w := by
          rw [Category.id_comp, eqToHom_trans]
        exact aux _ _ _
      have hj' : U.map (j.inv.app (D.obj x)) = 𝟙 (D.obj x).base.left := by
        change (j.inv.app (D.obj x)).base.left = _
        rw [hj]
        rfl
      simp only [e, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
        Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom,
        Functor.whiskerLeft_app, Functor.whiskerRight_app, U.map_comp, eqToHom_map,
        hi', hj']
      have aux {A B C D : Scheme.{0}} (u : A = B) (v : B = C) (w : C = D) (z : A = D) :
          eqToHom u ≫ eqToHom v ≫ eqToHom w ≫ 𝟙 D = eqToHom z := by
        rw [Category.comp_id, eqToHom_trans, eqToHom_trans]
      exact aux _ _ _ _)
  exact ⟨k⟩

end HodgeAtoms.Stack
