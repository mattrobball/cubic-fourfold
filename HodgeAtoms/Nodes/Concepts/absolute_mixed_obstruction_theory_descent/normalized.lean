module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.classifying_arrow
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.total_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public section
open CategoryTheory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A total arrow over a specified map of schemes induces the comparison
of the two classifying transformations which realizes this very arrow
on every test. -/
theorem normalizedClassifyingCell {S : Scheme.{u}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ V, IsGroupoid (F.obj ⟨V⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (U B : Over S) (y : F.obj ⟨op B⟩)
    (f : (schemeStack U.left).toSchPseudofunctor ⟶ sliceExtension F)
    (c : (schemeStack B.left).toSchPseudofunctor ⟶ sliceExtension F)
    (p : U ⟶ B) (l : F.CoGrothendieck)
    (ε : l ⟶ (⟨B, y⟩ : F.CoGrothendieck)) :
    let D := (schemeStack U.left).toSchPseudofunctor
    let J := sliceExtensionTotalComparison F
    let r : D ⟶ (schemeStack B.left).toSchPseudofunctor := schemeStackMap p.left
    ∀ (a : map f ⋙ J ⟶ (Functor.const _).obj l)
      (b : map c ⋙ J ⟶ (Functor.const _).obj (⟨B, y⟩ : F.CoGrothendieck)),
      (∀ x, (a.app x ≫ ε).base.left =
        eqToHom ((map f).obj x).fiber.2 ≫ x.fiber.down.as ≫ p.left) →
      (∀ x, (b.app x).base.left = eqToHom ((map c).obj x).fiber.2 ≫ x.fiber.down.as) →
      ∃ e : f ≅ r ≫ c, ∀ x : D.CoGrothendieck,
        J.map ((ι (sliceExtension F) x.base).map
          ((e.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)) ≫ b.app ((map r).obj x) =
        a.app x ≫ ε := by
  intro D J r a b ha hb
  let X := (StackOver.ofSlice F hF hStk).X
  let z : (sliceExtension F).CoGrothendieck := ⟨B.left, SliceExtension.mk B.hom y⟩
  have hJ : J.IsEquivalence := sliceExtensionTotalComparison_isEquivalence F
  let a' : map f ⋙ J ⟶ (Functor.const _).obj (J.obj z) :=
    a ≫ (Functor.const _).map ε
  let b' : map (r ≫ c) ⋙ J ⟶ (Functor.const _).obj (J.obj z) :=
    { app := fun x => b.app ((map r).obj x)
      naturality := by
        intro x y m
        have hm := map_vcomp_map (X := schemeStack U.left) (Y := schemeStack B.left)
          (Z := X) r c m
        exact (congrArg (fun l => J.map l ≫ b.app ((map r).obj y)) hm).trans
          (b.naturality ((map r).map m)) }
  refine totalConeComparison (X := X) J f (r ≫ c) (z := z) a' b' ?_
  intro x
  have base {w : (sliceExtension F).CoGrothendieck} (φ : J.obj w ⟶ J.obj z) :
      (J.preimage φ).base = eqToHom w.fiber.2.symm ≫ φ.base.left := by
    have e := sliceExtensionTotalComparison_map_base_left F (J.preimage φ)
    change eqToHom w.fiber.2.symm ≫ (J.map (J.preimage φ)).base.left ≫ 𝟙 B.left =
      (J.preimage φ).base at e
    rw [J.map_preimage] at e
    exact e.symm.trans (congrArg (eqToHom w.fiber.2.symm ≫ ·) (Category.comp_id φ.base.left))
  refine (base (w := (map f).obj x) (a'.app x)).trans (Eq.trans ?_
    (base (w := (map c).obj ((map r).obj x)) (b'.app x)).symm)
  change eqToHom _ ≫ (a.app x ≫ ε).base.left = eqToHom _ ≫ (b.app ((map r).obj x)).base.left
  rw [ha, hb]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

end HodgeAtoms.Stack
