module

public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.GuitartExact.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.SimplicialSmallEtaleDegree
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedIdealSheafInclusion
import StacksFrontier.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Exchange across an exact square, with a criterion for compatibility of
maps out of the two inverse images in terms of their adjoints on sections. -/
theorem sheafExchangeOfExactSquare
    {C D E F : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E] [SmallCategory F]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (M : GrothendieckTopology E) (N : GrothendieckTopology F)
    {P : C ⥤ D} {I : C ⥤ E} {U : D ⥤ F} {T : E ⥤ F}
    [P.IsContinuous J K] [T.IsContinuous M N]
    [I.IsContinuous J M] [U.IsContinuous K N]
    [I.IsCocontinuous J M] [U.IsCocontinuous K N]
    (s : TwoSquare P I U T) [s.GuitartExact]
    {L : Sheaf M (Type w) ⥤ Sheaf N (Type w)}
    {L' : Sheaf J (Type w) ⥤ Sheaf K (Type w)}
    (a : L ⊣ T.sheafPushforwardContinuous (Type w) M N)
    (b : L' ⊣ P.sheafPushforwardContinuous (Type w) J K)
    {A : Sheaf M (Type w)} {B : Sheaf N (Type w)} {H : Sheaf K (Type w)}
    (f : L.obj A ⟶ B) (g : L'.obj ((I.sheafPushforwardContinuous (Type w) J M).obj A) ⟶ H)
    (χ : (U.sheafPushforwardContinuous (Type w) K N).obj B ⟶ H)
    (h : ∀ (V : C) (x : A.obj.obj (op (I.obj V))),
      χ.hom.app (op (P.obj V)) (B.obj.map (s.app V).op
        ((a.homEquiv _ _ f).hom.app (op (I.obj V)) x)) = (b.homEquiv _ _ g).hom.app (op V) x) :
    ∃ e : L ⋙ U.sheafPushforwardContinuous (Type w) K N ≅
        I.sheafPushforwardContinuous (Type w) J M ⋙ L',
      e.hom.app A ≫ g = (U.sheafPushforwardContinuous (Type w) K N).map f ≫ χ := by
  let d := U.sheafAdjunctionCocontinuous (Type w) K N
  let c := I.sheafAdjunctionCocontinuous (Type w) J M
  let i := Stacks.Sites.CocontinuousExchange.sheafIsoOfTwoSquareAndMorphismsTwoSquare
    (Type w) J K M N s
  let x := (a.comp d).ofNatIsoRight i.symm
  let y := c.comp b
  refine ⟨x.leftAdjointUniq y, ?_⟩
  apply (x.homEquiv A H).injective
  rw [Stacks.CategoryTheory.Adjunction.homEquiv_leftAdjointUniq_hom_app_comp]
  dsimp only [x, y]
  rw [Stacks.AlgebraicGeometry.Space.ofNatIsoRight_homEquiv,
    Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
  let Ru := U.sheafPushforwardContinuous (Type w) K N
  let Du := U.sheafPushforwardCocontinuous (Type w) K N
  let Di := I.sheafPushforwardCocontinuous (Type w) J M
  let Rt := T.sheafPushforwardContinuous (Type w) M N
  let Rp := P.sheafPushforwardContinuous (Type w) J K
  change c.homEquiv _ _ (b.homEquiv _ _ g) =
    a.homEquiv _ _ (d.homEquiv _ _ (Ru.map f ≫ χ)) ≫ i.inv.app H
  have hiNat : Rt.map (Du.map χ) ≫ i.inv.app H =
      i.inv.app (Ru.obj B) ≫ Di.map (Rp.map χ) := i.inv.naturality χ
  rw [d.homEquiv_naturality_left f χ, a.homEquiv_naturality_right,
    c.homEquiv_unit, d.homEquiv_unit, Functor.map_comp, Category.assoc, Category.assoc,
    hiNat]
  symm
  apply Sheaf.hom_ext
  have key := Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ranBaseChange_unit_comp_eq
    (A := Type w) s (P₁ := B.obj) (P₂ := A.obj) (R := P.op ⋙ H.obj)
    (a.homEquiv _ _ f).hom (Functor.whiskerLeft P.op χ.hom) (b.homEquiv _ _ g).hom (by
      intro V
      ext z
      exact h V.unop z)
  have hi : (i.inv.app ((U.sheafPushforwardContinuous (Type w) K N).obj B)).hom =
      s.op.ranBaseChange.app (U.op ⋙ B.obj) :=
    Stacks.Sites.CocontinuousExchange.sheafIsoOfTwoSquare_inv_app_hom_andMorphismsTwoSquare
      _ _ _ _ _ s _
  change (a.homEquiv _ _ f).hom ≫ Functor.whiskerLeft T.op (d.unit.app B).hom ≫
      (i.inv.app ((U.sheafPushforwardContinuous (Type w) K N).obj B)).hom ≫ I.op.ran.map (Functor.whiskerLeft P.op χ.hom) =
    (c.unit.app A).hom ≫ I.op.ran.map (b.homEquiv _ _ g).hom
  have hd : (d.unit.app B).hom = (U.op.ranAdjunction (Type w)).unit.app B.obj :=
    Functor.sheafAdjunctionCocontinuous_unit_app_hom _ _ _ _ _
  have hc : (c.unit.app A).hom = (I.op.ranAdjunction (Type w)).unit.app A.obj :=
    Functor.sheafAdjunctionCocontinuous_unit_app_hom _ _ _ _ _
  rw [hi, hd, hc]
  exact key

end HodgeAtoms.Stack
