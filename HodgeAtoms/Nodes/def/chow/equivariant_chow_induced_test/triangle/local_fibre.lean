module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.chart_cell
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
import TauCeti.CategoryTheory.FiberedCategory.Grothendieck
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import StacksCore.CategoryTheory.FiberedInGroupoidsEquiv
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

public section
open CategoryTheory Opposite Limits Pseudofunctor
open Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C]
    {Y F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v,max u v}}
local notation "M" => CoGrothendieck.map
local notation "ι" => CoGrothendieck.ι

/-- Lifts from a covering chart put the canonical pullbacks in its essential
image, by uniqueness of the domain of a cartesian arrow. -/
theorem chart_pullback_image {A : Type*} [Category* A] (I : A ⥤ Y.CoGrothendieck)
    (hp : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (CoGrothendieck.forget Y))
    (J : GrothendieckTopology C)
    (cover : ∀ U (b : (CoGrothendieck.forget Y).Fiber U), ∃ R ∈ J U,
      ∀ ⦃V : C⦄ ⦃f : V ⟶ U⦄, R f → ∃ (a : A) (m : I.obj a ⟶ b.val),
        (CoGrothendieck.forget Y).IsHomLift f m)
    (U : C) (y : Y.obj ⟨op U⟩) :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      I.essImage ⟨V, (Y.map f.op.toLoc).toFunctor.obj y⟩ := by
  obtain ⟨R, hR, h⟩ := cover U ⟨⟨U, y⟩, rfl⟩
  refine ⟨R, hR, ?_⟩
  intro V f hf
  obtain ⟨a, m, hm⟩ := h hf
  have := hp.isStronglyCartesian_homLift f m
  have := hp.isStronglyCartesian (CoGrothendieck.cartesianLift y f)
  exact ⟨a, ⟨Functor.IsCartesian.domainUniqueUpToIso (CoGrothendieck.forget Y)
    f (CoGrothendieck.cartesianLift y f) m⟩⟩

variable (f : F ⟶ G) (g : H ⟶ G) (k : Y ⟶ F) (p : Y ⟶ H)
    (cell : k ≫ f ≅ p ≫ g) (j : M k ⋙ M f ≅ M p ⋙ M g)
    (hj : ∀ (U : C) (x : Y.obj ⟨op U⟩),
      (ι G U).map ((cell.hom.as.app ⟨op U⟩).toNatTrans.app x) = j.hom.app ⟨U, x⟩)
include hj

/-- Unique lifting on the two given total objects implies bijectivity on
arrows between them in their common fibre. -/
theorem chart_local_hom (U : C) (x y : Y.obj ⟨op U⟩)
    (h : ∀ (n : (M k).obj ⟨U,x⟩ ⟶ (M k).obj ⟨U,y⟩)
           (m : (M p).obj ⟨U,x⟩ ⟶ (M p).obj ⟨U,y⟩),
        (M f).map n ≫ j.hom.app ⟨U,y⟩ = j.hom.app ⟨U,x⟩ ≫ (M g).map m →
          ∃! l : (⟨U,x⟩ : Y.CoGrothendieck) ⟶ ⟨U,y⟩, (M k).map l = n ∧ (M p).map l = m) :
    Function.Bijective (fun l : x ⟶ y =>
      ((TauCeti.Stack.twoFiberProduct.lift.{u,v} f g k p cell).app ⟨op U⟩).toFunctor.map l) := by
  let L := ((TauCeti.Stack.twoFiberProduct.lift.{u,v} f g k p cell).app ⟨op U⟩).toFunctor
  have compat (w : L.obj x ⟶ L.obj y) :
      ∃! l : (⟨U,x⟩ : Y.CoGrothendieck) ⟶ ⟨U,y⟩,
        (M k).map l = (ι F U).map w.fst ∧ (M p).map l = (ι H U).map w.snd := by
    apply h
    rw [map_ι, map_ι, ← hj, ← hj]
    exact ((ι G U).map_comp _ _).symm.trans ((congrArg (ι G U).map w.w).trans ((ι G U).map_comp _ _))
  constructor
  · intro l l' e
    change L.map l = L.map l' at e
    apply (ι_faithful (F := Y) U).map_injective
    apply (compat (L.map l)).unique
    · exact ⟨map_ι k U l, map_ι p U l⟩
    · rw [e]
      exact ⟨map_ι k U l', map_ι p U l'⟩
  · intro w
    obtain ⟨m, ⟨h₁,h₂⟩, -⟩ := compat w
    have hv : m.base = 𝟙 U := congrArg CoGrothendieck.Hom.base h₁
    obtain ⟨l, rfl⟩ : ∃ l : x ⟶ y, (ι Y U).map l = m := by
      clear h₁ h₂
      obtain ⟨b,t⟩ := m
      obtain rfl : b = 𝟙 U := hv
      refine ⟨t ≫ (Y.mapId ⟨op U⟩).hom.toNatTrans.app y, CoGrothendieck.Hom.ext _ _ rfl ?_⟩
      refine Eq.trans ?_ (Category.comp_id _).symm
      exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·)
        (Cat.Hom.hom_inv_id_toNatTrans_app (Y.mapId ⟨op U⟩) y)).trans (Category.comp_id _))
    refine ⟨l, CategoricalPullback.hom_ext ?_ ?_⟩
    · exact (ι_faithful (F := F) U).map_injective ((map_ι k U l).symm.trans h₁)
    · exact (ι_faithful (F := H) U).map_injective ((map_ι p U l).symm.trans h₂)

/-- An object of the fibre product belongs to the comparison image when
its two components lift as a compatible pair in the total categories. -/
theorem chart_local_obj (hY : IsGroupoidValued Y) (hF : IsGroupoidValued F)
    (hH : IsGroupoidValued H) (T : C)
    (z : CategoricalPullback (f.app ⟨op T⟩).toFunctor (g.app ⟨op T⟩).toFunctor)
    (h : ∃ (a : Y.CoGrothendieck) (β : (ι F T).obj z.fst ≅ (M k).obj a)
         (γ : (ι H T).obj z.snd ≅ (M p).obj a),
        (M f).map β.hom ≫ j.hom.app a = (ι G T).map z.iso.hom ≫ (M g).map γ.hom) :
    ((TauCeti.Stack.twoFiberProduct.lift.{u,v} f g k p cell).app ⟨op T⟩).toFunctor.essImage z := by
  obtain ⟨a, β, γ, h⟩ := h
  have hbase : (j.hom.app a).base = 𝟙 a.base :=
    (congrArg CoGrothendieck.Hom.base (hj a.base a.fiber)).symm
  have hs : γ.hom.base = β.hom.base := by
    have he : β.hom.base ≫ (j.hom.app a).base = 𝟙 T ≫ γ.hom.base :=
      congrArg CoGrothendieck.Hom.base h
    rw [hbase] at he
    exact (Category.id_comp _).symm.trans (he.symm.trans (Category.comp_id _))
  have vert {B : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v,max u v}} (q : Y ⟶ B) {x : B.obj ⟨op T⟩}
      (m : (ι B T).obj x ⟶ (M q).obj a) (s : T ⟶ a.base) (hs : m.base = s) :
      ∃ φ : x ⟶ (q.app ⟨op T⟩).toFunctor.obj ((Y.map s.op.toLoc).toFunctor.obj a.fiber),
        (ι B T).map φ ≫ (M q).map (CoGrothendieck.cartesianLift a.fiber s) = m := by
    subst hs
    refine ⟨m.fiber ≫ (q.naturality m.base.op.toLoc).inv.toNatTrans.app a.fiber, ?_⟩
    refine (ι_map_comp_eq _ _).trans (CoGrothendieck.Hom.ext _ _ rfl ?_)
    refine Eq.trans ?_ (Category.comp_id _).symm
    dsimp only
    rw [CoGrothendieck.map_map_cartesianLift_fiber]
    exact (Category.assoc _ _ _).trans ((congrArg (m.fiber ≫ ·)
      (Cat.Hom.inv_hom_id_toNatTrans_app (q.naturality _) _)).trans (Category.comp_id _))
  obtain ⟨φ, hφ⟩ := vert k β.hom _ rfl
  obtain ⟨ψ, hψ⟩ := vert p γ.hom _ hs
  have := (hF T).all_isIso φ
  have := (hH T).all_isIso ψ
  refine ⟨(Y.map β.hom.base.op.toLoc).toFunctor.obj a.fiber,
    ⟨(CategoricalPullback.mkIso (asIso φ) (asIso ψ) ?_).symm⟩⟩
  change (f.app ⟨op T⟩).toFunctor.map φ ≫ (cell.hom.as.app ⟨op T⟩).toNatTrans.app _ =
    z.iso.hom ≫ (g.app ⟨op T⟩).toFunctor.map ψ
  let m := CoGrothendieck.cartesianLift a.fiber β.hom.base
  have : IsIso m := by
    have : ∀ U, IsGroupoid (Y.obj ⟨op U⟩) := by
      intro U
      exact hY U
    have he : IsIso β.hom.base := (CoGrothendieck.forget F).map_isIso β.hom
    exact Functor.IsStronglyCartesian.isIso_of_base_isIso (CoGrothendieck.forget Y) β.hom.base m
  apply (ι_faithful (F := G) T).map_injective
  apply (cancel_mono ((M g).map ((M p).map m))).mp
  rw [Functor.map_comp, Functor.map_comp, ← map_ι, ← map_ι, hj]
  have hn : (M f).map ((M k).map m) ≫ j.hom.app a =
      j.hom.app _ ≫ (M g).map ((M p).map m) := j.hom.naturality m
  erw [Category.assoc, ← hn, ← Category.assoc, ← Functor.map_comp, hφ, h,
    Category.assoc, ← (M g).map_comp, hψ]
end HodgeAtoms.Stack
