module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked_parameter
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked_cone
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.total_arrow
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison stackActionQuotientForget
/-- A marked chart square supplies the parameter and its identifying arrow simultaneously. -/
theorem mixedParameterOfMarkedSquare {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    let F := quotientSlice G.X (Over.mk (𝟙 S))
    let J := sliceExtensionTotalComparison F
    let L := trivialTorsorFunctor G
    let T := schemeStackTotalFunctor S
    ∀ (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ J ≅ T ⋙ L) (B : Over S)
      (y : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
      (ε : L.obj y.E ⟶ (⟨B,y⟩ : F.CoGrothendieck))
      (hf : ∀ V, IsGroupoid (F.obj ⟨V⟩)) (hs : F.IsStack (Scheme.fppfTopology.over S))
      (c : (schemeStack B.left).toSchPseudofunctor ⟶ sliceExtension F)
      (H : MarkedSectionSquare F hf hs L n E y.E B y.π y ε c),
    let π := schemeStackMap y.π.left
    let t := schemeStackMap y.E.hom
    ∀ {P Z Q X : SchPseudofunctor.{u}}
      (v : P ⟶ Z) (w : P ⟶ (schemeStack y.E.left).toSchPseudofunctor)
      (z : Z ⟶ (schemeStack B.left).toSchPseudofunctor)
      (f : Z ⟶ Q) (q : Q ⟶ sliceExtension F) (i : X ⟶ Q)
      (l : X ⟶ (schemeStack S).toSchPseudofunctor) (p : P ⟶ X)
      (β : i ≫ q ≅ l ≫ n) (δ : v ≫ z ≅ w ≫ π) (α : f ≫ q ≅ z ≫ c)
      (γ : v ≫ f ≅ p ≫ i) (e : p ≫ l ≅ w ≫ t)
      (_ : ∀ V x, (q.app V).toFunctor.map (cellAt γ.hom V x) ≫
        cellAt β.hom V ((p.app V).toFunctor.obj x) ≫
        (n.app V).toFunctor.map (cellAt e.hom V x) ≫
        cellAt H.cell.hom V ((w.app V).toFunctor.obj x) ≫
        (c.app V).toFunctor.map (cellAt δ.inv V x) =
        cellAt α.hom V ((v.app V).toFunctor.obj x))
      {C D : Type*} [Category* C] [Category* D]
      (I : X.CoGrothendieck ⥤ C) (p₀ : C ⥤ Over S) (W : Q.CoGrothendieck ⥤ D)
      (R : D ⥤ F.CoGrothendieck) (Φ : C ⥤ D) (hΦ : Φ ⋙ R = p₀ ⋙ L)
      (eK : map i ⋙ W ≅ I ⋙ Φ) (eQ : map q ⋙ J ≅ W ⋙ R)
      (_ : ∀ x, ∃ h, (totalProj F).map (eQ.hom.app x) = eqToHom h)
      (_ : ∀ x, ∃ h : p₀.obj (I.obj x) = T.obj ((map l).obj x),
        eQ.inv.app ((map i).obj x) ≫ J.map (totalModificationComponent β x).hom ≫
          E.hom.app ((map l).obj x) = R.map (eK.hom.app x) ≫
            eqToHom (Functor.congr_obj hΦ (I.obj x)) ≫ L.map (eqToHom h)),
    ∃ ρ : map f ⋙ W ⋙ R ⟶ (Functor.const _).obj (⟨B,y⟩ : F.CoGrothendieck),
      (∀ x, (totalProj F).IsHomLift (show x.base ⟶ B.left from
        ((map z).obj x).fiber.down.as) (ρ.app x)) ∧
      ∃ ar : (map p ⋙ I) ⋙ Φ ≅ map v ⋙ map f ⋙ W, ∀ x,
      ∃ g : p₀.obj (I.obj ((map p).obj x)) ⟶ y.E,
        (∃ h, g.left = eqToHom h ≫ ((map w).obj x).fiber.down.as) ∧
        (eqToHom (Functor.congr_obj hΦ (I.obj ((map p).obj x))).symm ≫
          R.map (ar.hom.app x)) ≫ ρ.app ((map v).obj x) = L.map g ≫ ε := by
  intro F J L T n E B y ε hf hs c H π t P Z Q X v w z f q i l p β δ α γ e
    hcell C D _ _ I p₀ W R Φ hΦ eK eQ heQ hβ
  obtain ⟨ρ,hρ,hform⟩ := mixedTorsorConeOfMarking q c f z α (W ⋙ R) y eQ heQ H.cone H.base
  obtain ⟨ar,har⟩ := mixedChartTotalArrow γ I W Φ eK
  refine ⟨ρ,hρ,ar,fun x ↦ ?_⟩
  obtain ⟨κ,hκ,hκ'⟩ := har x
  obtain ⟨h, hb⟩ := hβ ((map p).obj x)
  let a := R.mapIso (eK.app ((map p).obj x)) ≪≫ eqToIso (Functor.congr_obj hΦ (I.obj ((map p).obj x)))
  have hc := mixedMarkedTorsorParameter G n E B y ε hf hs c H v w z f q i l p β δ α γ e
    hcell (W ⋙ R) eQ ρ (by
      intro u
      simpa only [coGrothendieckCellComponent_eq, totalModificationComponent_hom] using hform u) x _ h a (by
        simpa only [coGrothendieckCellComponent_eq, totalModificationComponent_hom, a, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, eqToIso.hom,
          Category.assoc] using hb) (R.map κ) (by
            rw [Functor.comp_map, ← R.map_comp,hκ,R.map_id]
            rfl)
  obtain ⟨g,hg,he⟩ := hc
  refine ⟨g,hg,?_⟩
  rw [hκ', R.map_comp, ← Category.assoc]
  exact he

end HodgeAtoms.Stack
