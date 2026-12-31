module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.chart_cell
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.local_fibre
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.local_bijective
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.transport
public section
open CategoryTheory Opposite Limits Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C]
    {Y F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v,max u v}}
local notation "M" => CoGrothendieck.map
local notation "ι" => CoGrothendieck.ι

variable (f : F ⟶ G) (g : H ⟶ G) (k : Y ⟶ F) (p : Y ⟶ H)
    (cell : k ≫ f ≅ p ≫ g) (j : M k ⋙ M f ≅ M p ⋙ M g)
    (hj : ∀ (U : C) (x : Y.obj ⟨op U⟩),
      (ι G U).map ((cell.hom.as.app ⟨op U⟩).toNatTrans.app x) = j.hom.app ⟨U, x⟩)
include hj

/-- The comparison with the two-fibre product is an equivalence if
compatible arrows lift uniquely on a covering chart and compatible objects
lift on two covering charts of the factors. -/
theorem chart_local_square (J : GrothendieckTopology C)
    [Y.IsStack J] [F.IsPrestack J] [G.IsPrestack J] [H.IsPrestack J]
    (hY : IsGroupoidValued Y) (hF : IsGroupoidValued F)
    (hG : IsGroupoidValued G) (hH : IsGroupoidValued H)
    {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (I : A ⥤ Y.CoGrothendieck) (K : B ⥤ F.CoGrothendieck) (L : D ⥤ H.CoGrothendieck)
    (hy : ∀ (U : C) (y : Y.obj ⟨op U⟩), ∃ R ∈ J U, ∀ ⦃V : C⦄ (r : V ⟶ U), R r →
      I.essImage ⟨V, (Y.map r.op.toLoc).toFunctor.obj y⟩)
    (hf : ∀ (U : C) (y : F.obj ⟨op U⟩), ∃ R ∈ J U, ∀ ⦃V : C⦄ (r : V ⟶ U), R r →
      K.essImage ⟨V, (F.map r.op.toLoc).toFunctor.obj y⟩)
    (hh : ∀ (U : C) (y : H.obj ⟨op U⟩), ∃ R ∈ J U, ∀ ⦃V : C⦄ (r : V ⟶ U), R r →
      L.essImage ⟨V, (H.map r.op.toLoc).toFunctor.obj y⟩)
    (hom : ∀ {x y : A} (n : (M k).obj (I.obj x) ⟶ (M k).obj (I.obj y))
        (m : (M p).obj (I.obj x) ⟶ (M p).obj (I.obj y)),
        (M f).map n ≫ j.hom.app (I.obj y) = j.hom.app (I.obj x) ≫ (M g).map m →
          ∃! l : I.obj x ⟶ I.obj y, (M k).map l = n ∧ (M p).map l = m)
    (obj : ∀ (y : B) (z : D) (e : (M f).obj (K.obj y) ≅ (M g).obj (L.obj z)),
      ∃ (x : Y.CoGrothendieck) (l : K.obj y ≅ (M k).obj x) (t : L.obj z ≅ (M p).obj x),
        (M f).map l.hom ≫ j.hom.app x = e.hom ≫ (M g).map t.hom) :
    Nonempty (TwoCartesianSquareAt f g k p) := by
  let Q := TauCeti.Stack.twoFiberProduct.{u,v} f g
  let T : Y ⟶ Q := TauCeti.Stack.twoFiberProduct.lift.{u,v} f g k p cell
  have hev : T.IsLocallyEssSurj J := by
    constructor
    intro U w
    obtain ⟨R, hR, hr⟩ := hf U w.fst
    obtain ⟨S, hS, hs⟩ := hh U w.snd
    refine ⟨R ⊓ S, J.intersection_covering hR hS, ?_⟩
    intro V r h
    obtain ⟨y, ⟨ey⟩⟩ := hr r h.1
    obtain ⟨z, ⟨ez⟩⟩ := hs r h.2
    let w' := (Q.map r.op.toLoc).toFunctor.obj w
    exact chart_local_obj f g k p cell j hj hY hF hH V w'
      (chart_obj_iso _ _ _ _ j ey ez (obj y z) ((ι G V).mapIso w'.iso))
  have hT : ∀ U : C, (T.app ⟨op U⟩).toFunctor.IsEquivalence := by
    have : Q.IsPrestack J := inferInstanceAs ((TauCeti.Stack.twoFiberProduct.{u,v} f g).IsPrestack J)
    apply isEquivalence_of_local_hom_bijective J T hev
    intro U x y
    obtain ⟨R, hR, hr⟩ := hy U x
    obtain ⟨S, hS, hs⟩ := hy U y
    refine ⟨R ⊓ S, J.intersection_covering hR hS, ?_⟩
    intro V r h
    obtain ⟨x', ⟨ex⟩⟩ := hr r h.1
    obtain ⟨y', ⟨ey⟩⟩ := hs r h.2
    exact chart_local_hom f g k p cell j hj V _ _ (chart_hom_iso _ _ _ _ j ex ey hom)
  exact ⟨TwoCartesianSquareAt.mk
    { isGroupoidValued_source := hF
      isGroupoidValued_target := hG
      isGroupoidValued_base := hH
      apex := Y
      fst := k
      snd := p
      comm := cell
      isEquivalence := fun U => by
        let e : (k ≫ f).app ⟨U⟩ ≅ (p ≫ g).app ⟨U⟩ :=
          ⟨cell.hom.as.app ⟨U⟩, cell.inv.as.app ⟨U⟩, congrArg (fun m => m.as.app ⟨U⟩) cell.hom_inv_id,
            congrArg (fun m => m.as.app ⟨U⟩) cell.inv_hom_id⟩
        rw [show StrongTrans.isoApp cell ⟨U⟩ = e from Iso.ext (StrongTrans.isoApp_hom _ _)]
        exact hT U.unop } rfl HEq.rfl HEq.rfl⟩
end HodgeAtoms.Stack
