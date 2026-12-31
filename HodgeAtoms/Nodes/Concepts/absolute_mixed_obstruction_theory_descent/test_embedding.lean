module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.classifying_arrow
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.vertical_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.maps_corner
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.universal_cell
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.test_factor
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square.api

public section
open CategoryTheory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposing a test comparison with a leg of the classifying
cone preserves the specified base and distinguishes the comparisons. -/
theorem classifyingConeTestEmbedding {S : Scheme.{u}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ V, IsGroupoid (F.obj ⟨V⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    {T : Scheme.{u}} (B : Over S) (y : F.obj ⟨op B⟩)
    (x z : (sliceExtension F).obj ⟨op T⟩)
    (b : T ⟶ B.left) :
    let J := sliceExtensionTotalComparison F
    ∀ β : J.obj ⟨T, z⟩ ⟶ (⟨B, y⟩ : F.CoGrothendieck),
    β.base.left = eqToHom z.2 ≫ b →
    let k := fun θ : x ⟶ z => J.map ((ι (sliceExtension F) T).map θ) ≫ β
    Function.Injective k ∧ ∀ θ, (k θ).base.left = eqToHom x.2 ≫ b := by
  intro J β hb k
  let X := (StackOver.ofSlice F hF hStk).X
  let w : (sliceExtension F).CoGrothendieck := ⟨B.left, SliceExtension.mk B.hom y⟩
  have hJ : J.IsEquivalence := sliceExtensionTotalComparison_isEquivalence F
  let n := ι (sliceExtension F) T
  constructor
  · intro θ φ h
    let f : J.obj (n.obj x) ⟶ J.obj w := k θ
    let g : J.obj (n.obj z) ⟶ J.obj w := β
    have hp : J.preimage f = n.map θ ≫ J.preimage g := by
      apply J.map_injective
      rw [J.map_preimage, J.map_comp, J.map_preimage]
    have he : (J.preimage f).base = (J.preimage g).base := by
      rw [hp]
      exact Category.id_comp _
    have hu := (verticalFactorThroughTest (X := X) (T := T) (x := x) (y := z) (z := w)
      J f g he)
    exact hu.unique (show J.map (n.map θ) ≫ g = f from rfl) (show J.map (n.map φ) ≫ g = f from h.symm)
  · intro θ
    have hm := sliceExtensionTotalComparison_map_base_left F (n.map θ)
    have hh : (J.map (n.map θ)).base.left ≫ eqToHom z.2 = eqToHom x.2 := by
      have hv : eqToHom x.2.symm ≫ (J.map (n.map θ)).base.left ≫ eqToHom z.2 = 𝟙 T := hm
      exact ((Iso.inv_comp_eq (eqToIso x.2)).mp hv).trans (Category.comp_id _)
    change (J.map (n.map θ)).base.left ≫ β.base.left = _
    rw [hb, ← Category.assoc, hh]

set_option backward.isDefEq.respectTransparency false in
/-- A universal arrow from the marked section makes its specified
comparison with the classifying map Cartesian, retaining the formula
on all tests. -/
theorem universalSectionCartesian {S : Scheme.{u}}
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
    let D := (schemeStack U.left).toSchPseudofunctor
    let J := sliceExtensionTotalComparison F
    let s : D ⟶ (schemeStack S).toSchPseudofunctor := schemeStackMap U.hom
    let r : D ⟶ (schemeStack B.left).toSchPseudofunctor := schemeStackMap p.left
    ∃ (b : map c ⋙ J ⟶ (Functor.const _).obj (⟨B, y⟩ : F.CoGrothendieck))
      (η : s ≫ t ≅ r ≫ c),
      IsTwoCartesianWithCell (F := schemeStack S) (X := (StackOver.ofSlice F hF hStk).X)
        (F' := schemeStack U.left) (X' := schemeStack B.left) t c s r η ∧
      (∀ x, (b.app x).base.left = eqToHom ((map c).obj x).fiber.2 ≫ x.fiber.down.as) ∧
      ∀ x : D.CoGrothendieck, ∃ g : (schemeStackTotalFunctor S).obj ((map s).obj x) ⟶ U,
        (∃ h, g.left = eqToHom h ≫ x.fiber.down.as) ∧
        J.map ((ι (sliceExtension F) x.base).map
          ((η.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)) ≫ b.app ((map r).obj x) =
        e.hom.app ((map s).obj x) ≫ L.map g ≫ ε := by
  intro D J s r
  obtain ⟨β, η, hb, hη⟩ := universalSectionCell F hF hStk L d hd t e he U B p y ε hε c i
  refine ⟨β, η, ?_, hb, hη⟩
  refine schemeCornerCartesianOfMaps (D := (StackOver.ofSlice F hF hStk).X)
    t c U.hom p.left η ?_
  intro T V
  let w (a : T ⟶ S) : (schemeStack S).toSchPseudofunctor.CoGrothendieck := ⟨T, ⟨⟨a⟩⟩⟩
  let v (b : T ⟶ B.left) : (schemeStack B.left).toSchPseudofunctor.CoGrothendieck :=
    ⟨T, ⟨⟨b⟩⟩⟩
  let R := fun (a : T ⟶ S) (b : T ⟶ B.left)
      (θ : (t.app V).toFunctor.obj ⟨⟨a⟩⟩ ⟶ (c.app V).toFunctor.obj ⟨⟨b⟩⟩)
      (x : T ⟶ U.left) => ∃ g : (schemeStackTotalFunctor S).obj (w a) ⟶ U,
        (∃ h, g.left = eqToHom h ≫ x) ∧
        J.map ((ι (sliceExtension F) T).map θ) ≫ β.app (v b) =
          e.hom.app (w a) ≫ L.map g ≫ ε
  have H (a : T ⟶ S) (b : T ⟶ B.left) :
      (∀ θ, ∃! x, R a b θ x) ∧
      (∀ θ x, R a b θ x → x ≫ U.hom = a ∧ x ≫ p.left = b) ∧
      (∀ θ φ x, R a b θ x → R a b φ x → θ = φ) := by
    let x := ((map t).obj (w a)).fiber
    let z := ((map c).obj (v b)).fiber
    obtain ⟨hk, hk'⟩ := classifyingConeTestEmbedding F hF hStk B y x z b (β.app (v b)) (hb _)
    exact uniqueTestOverFactor F L d hd U B p y ε hε univ a b
      (schemeStackTotalFunctor_obj S (w a)) x.2 (e.app (w a)) (he _) _ hk hk'
  exact ⟨R, fun a b => (H a b).1, fun a b => (H a b).2.1,
    fun a b => (H a b).2.2, fun x => hη ⟨T, ⟨⟨x⟩⟩⟩⟩

end HodgeAtoms.Stack
