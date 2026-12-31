module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.neutral_total
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_cartesian
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.counit
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.test_embedding
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_torsor
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_yoneda

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A Cartesian square with a chosen classifying cone and comparison
whose value at every scheme test realizes the prescribed arrow. -/
structure MarkedSectionSquare {S : Scheme.{u}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ V, IsGroupoid (F.obj ⟨V⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (L : Over S ⥤ F.CoGrothendieck)
    (t : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
    (e : map t ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ L)
    (U B : Over S) (p : U ⟶ B) (y : F.obj ⟨op B⟩)
    (ε : L.obj U ⟶ (⟨B, y⟩ : F.CoGrothendieck))
    (c : (schemeStack B.left).toSchPseudofunctor ⟶ sliceExtension F) where
  cone : map c ⋙ sliceExtensionTotalComparison F ⟶
    (Functor.const _).obj (⟨B, y⟩ : F.CoGrothendieck)
  cell : (show (schemeStack U.left).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor
    from schemeStackMap U.hom) ≫ t ≅
    (show (schemeStack U.left).toSchPseudofunctor ⟶ (schemeStack B.left).toSchPseudofunctor
    from schemeStackMap p.left) ≫ c
  cartesian : IsTwoCartesianWithCell (F := schemeStack S) (X := (StackOver.ofSlice F hF hStk).X)
    (F' := schemeStack U.left) (X' := schemeStack B.left) t c
    (schemeStackMap U.hom) (schemeStackMap p.left) cell
  base : ∀ x, (cone.app x).base.left = eqToHom ((map c).obj x).fiber.2 ≫ x.fiber.down.as
  test :
    let D := (schemeStack U.left).toSchPseudofunctor
    let J := sliceExtensionTotalComparison F
    let s : D ⟶ (schemeStack S).toSchPseudofunctor := schemeStackMap U.hom
    let r : D ⟶ (schemeStack B.left).toSchPseudofunctor := schemeStackMap p.left
      ∀ x : D.CoGrothendieck, ∃ g : (schemeStackTotalFunctor S).obj ((map s).obj x) ⟶ U,
        (∃ h, g.left = eqToHom h ≫ x.fiber.down.as) ∧
        J.map ((ι (sliceExtension F) x.base).map
          ((cell.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)) ≫ cone.app ((map r).obj x) =
        e.hom.app ((map s).obj x) ≫ L.map g ≫ ε

/-- The Cartesian comparison for a universal arrow, with its markings. -/
theorem markedSectionSquare_of_universal {S : Scheme.{u}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ V, IsGroupoid (F.obj ⟨V⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (L : Over S ⥤ F.CoGrothendieck)
    (d : L ⋙ Pseudofunctor.CoGrothendieck.forget F ≅ 𝟭 _)
    (hd : ∀ V, ∃ h, (d.hom.app V).left = eqToHom h)
    (t : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
    (e : map t ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ L)
    (he : ∀ x, ∃ h, (totalProj F).map (e.hom.app x) = eqToHom h)
    (U B : Over S) (p : U ⟶ B) (y : F.obj ⟨op B⟩)
    (ε : L.obj U ⟶ (⟨B, y⟩ : F.CoGrothendieck))
    (hε : ε.base = d.hom.app U ≫ p)
    (univ : ∀ W (f : L.obj W ⟶ (⟨B, y⟩ : F.CoGrothendieck)),
      ∃! g : W ⟶ U, L.map g ≫ ε = f)
    (c : (schemeStack B.left).toSchPseudofunctor ⟶ sliceExtension F)
    (i : (c.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
      (show (sliceExtension F).obj ⟨op B.left⟩ from SliceExtension.mk B.hom y)) :
    Nonempty (MarkedSectionSquare F hF hStk L t e U B p y ε c) := by
  obtain ⟨b, cell, hc, hb, ht⟩ := universalSectionCartesian F hF hStk L d hd t e he
    U B p y ε hε univ c i
  exact ⟨⟨b, cell, hc, hb, ht⟩⟩

/-- Pulling a classifying map back by the marked neutral section gives
the total scheme of the torsor. Its cell is marked by the universal
arrow sending the unit section to the tautological point. -/
theorem markedTorsorProjectionSquare {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    let F := quotientSlice G.X (Over.mk (𝟙 S))
    let L := trivialTorsorFunctor G
    let R := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let J := sliceExtensionTotalComparison F
    let d : L ⋙ Pseudofunctor.CoGrothendieck.forget F ≅ 𝟭 _ :=
      eqToIso (trivialTorsorFunctor_forget G)
    ∀ (t : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (e : map t ⋙ J ≅ schemeStackTotalFunctor S ⋙ L),
      (∀ x, ∃ h, (totalProj F).map (e.hom.app x) = eqToHom h) →
    ∀ (Y : F.CoGrothendieck),
    let B := Y.base
    let y : QuotientStackObj G.X (Over.mk (𝟙 S)) B := Y.fiber
    ∀ (c : (schemeStack B.left).toSchPseudofunctor ⟶ sliceExtension F)
      (_i : (c.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
        (show (sliceExtension F).obj ⟨op B.left⟩ from SliceExtension.mk B.hom y)),
    let U := y.E
    ∃ ε : L.obj U ⟶ Y,
      (trivialTorsorPointedFamily G).sec U ≫ R.map ε = d.hom.app U ∧
      ∃ (hf : ∀ V, IsGroupoid (F.obj ⟨V⟩)) (hs : F.IsStack (Scheme.fppfTopology.over S)),
        Nonempty (MarkedSectionSquare F hf hs L t e U B y.π y ε c) := by
  intro F L R J d t e he Y B y c i U
  obtain ⟨ε, hp, hs, hu⟩ := trivialTorsorUniversalMap G
  have hd (V) : ∃ h, (d.hom.app V).left = eqToHom h := by
    refine ⟨_, (congrArg (Over.forget S).map
      (eqToHom_app (trivialTorsorFunctor_forget G) V)).trans (eqToHom_map (Over.forget S) _)⟩
  have hf : ∀ V, IsGroupoid (F.obj ⟨V⟩) := by
    intro V
    change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) V.unop)
    infer_instance
  exact ⟨ε.app Y, hs Y, hf, quotientSlice_isStack G.X (Over.mk (𝟙 S)),
    markedSectionSquare_of_universal F hf (quotientSlice_isStack G.X (Over.mk (𝟙 S))) L d hd
      t e he U B y.π y (ε.app Y) (hp Y) (fun W => hu W Y) c i⟩

/-- Two sections agree up to isomorphism if one is marked on all
tests and the other has that same marking at the identity test. -/
theorem neutralIsoOfTotalMarking {S : Scheme.{u}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (L : Over S ⥤ F.CoGrothendieck)
    (t' t : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
    (e : map t ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ L)
    (he : ∀ x, ∃ h, (totalProj F).map (e.hom.app x) = eqToHom h)
    (i : (sliceExtensionTotalComparison F).obj
      ⟨S, (t'.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩⟩ ≅ L.obj (Over.mk (𝟙 S)))
    (hi : ∃ h, (totalProj F).map i.hom = eqToHom h) :
    Nonempty (t' ≅ t) := by
  obtain ⟨hi, hi'⟩ := hi
  let x : (schemeStack S).toSchPseudofunctor.CoGrothendieck := ⟨S, ⟨⟨𝟙 S⟩⟩⟩
  obtain ⟨hj, hj'⟩ := he x
  let h := congrArg L.obj (schemeStackTotalFunctor_obj S x)
  let j := e.app x ≪≫ eqToIso h
  have hj'' : (totalProj F).map j.hom = eqToHom (hj.trans (congrArg (totalProj F).obj h)) := by
    change (totalProj F).map (e.hom.app x ≫ eqToHom h) = _
    rw [Functor.map_comp, hj', eqToHom_map, eqToHom_trans]
  refine ⟨strongTrans_iso_of_schemeStack (Over.mk (𝟙 S)) t' t ?_⟩
  let y : (totalProj F).Fiber S := (t'.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩
  let z : (totalProj F).Fiber S := (t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩
  refine sliceExtension_iso_of_total_iso (F := F) (yL := y) (yR := z) (i ≪≫ j.symm) ?_
  change (totalProj F).map (i.hom ≫ j.inv) = _
  apply (cancel_mono ((totalProj F).map j.hom)).mp
  rw [← Functor.map_comp, Category.assoc, j.inv_hom_id, Category.comp_id, hj'', eqToHom_trans]
  exact hi'

/-- A Cartesian atlas over a pointwise neutral section is Cartesian
over the naturally marked section as well. -/
theorem atlasCartesianOfNeutralMarking {S : Scheme.{u}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ V, IsGroupoid (F.obj ⟨V⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (L : Over S ⥤ F.CoGrothendieck)
    (t : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
    (e : map t ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ L)
    (he : ∀ x, ∃ h, (totalProj F).map (e.hom.app x) = eqToHom h)
    {A B : StackInGroupoids.{u}} (i : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (p : A.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (q : B.toSchPseudofunctor ⟶ sliceExtension F)
    (h : ∃ t' : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F,
      IsTwoCartesian (A := A) (B := B) (C := schemeStack S)
        (D := (StackOver.ofSlice F hF hStk).X) i p q t' ∧
      ∀ (T : Scheme.{u}) (a : T ⟶ S), ∃ j : (sliceExtensionTotalComparison F).obj
        ⟨T, (t'.app ⟨op T⟩).toFunctor.obj ⟨⟨a⟩⟩⟩ ≅ L.obj (Over.mk a),
        ∃ h, (totalProj F).map j.hom = eqToHom h) :
    IsTwoCartesian (A := A) (B := B) (C := schemeStack S)
      (D := (StackOver.ofSlice F hF hStk).X) i p q t := by
  obtain ⟨t', hc, ht⟩ := h
  obtain ⟨j, hj⟩ := ht S (𝟙 S)
  exact isTwoCartesian_of_iso_top_bot (A := A) (B := B) (C := schemeStack S)
    (D := (StackOver.ofSlice F hF hStk).X) (bot := t') (bot' := t)
    (Iso.refl i) (neutralIsoOfTotalMarking F L t' t e he j hj).some hc

end HodgeAtoms.Stack
