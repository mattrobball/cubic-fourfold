module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data_public.Iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data_public.comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_site_over_sheaf_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_site_over_sheaf_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe w

/-- The graph of the structure morphism of an object over the sheafified
representable, as an over-category morphism to the product with the chart sheaf. -/
private noncomputable def stacks08F4SliceChartGraph {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} [HasSheafify J (Type w)] {U : C}
    (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) :
    E ⟶ (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E.left :=
  Over.homMk (CartesianMonoidalCategory.lift (𝟙 E.left) E.hom) (by
    exact CartesianMonoidalCategory.lift_snd (𝟙 E.left) E.hom)

/-- The graph of an over object is a pullback of the diagonal section along the
structure morphism: its underlying square is the pullback of the product map
along the diagonal, and the over-category square is a pullback by creation of
limits in the over category. -/
private theorem stacks08F4SliceChartGraphPullback {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} [HasSheafify J (Type w)] (U : C)
    (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) :
    IsPullback (stacks08F4SliceChartGraph E).left (terminal.from E).left
      ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left
      (chartDiagonalSection (J := J) U).left ∧
    IsPullback (stacks08F4SliceChartGraph E) (terminal.from E)
      ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom)
      (chartDiagonalSection (J := J) U) := by
  have hcommAll : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), CartesianMonoidalCategory.lift (𝟙 E.left) E.hom ≫
        ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left =
        (terminal.from E).left ≫ (chartDiagonalSection (J := J) U).left := by
      intro E
      have hδfst : (chartDiagonalSection (J := J) U).left ≫
          CartesianMonoidalCategory.fst ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) = (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom :=
        chartDiagonalSection_fst U
      have hδsnd : (chartDiagonalSection (J := J) U).left ≫
          CartesianMonoidalCategory.snd ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) = (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom := by
        have w := Over.w (chartDiagonalSection (J := J) U)
        exact w
      have hmapfst : ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left ≫
          CartesianMonoidalCategory.fst ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
          CartesianMonoidalCategory.fst E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫ E.hom :=
        CartesianMonoidalCategory.whiskerRight_fst E.hom ((presheafToSheaf J (Type w)).obj (yoneda.obj U))
      have hmapsnd : ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left ≫
          CartesianMonoidalCategory.snd ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
          CartesianMonoidalCategory.snd E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
        CartesianMonoidalCategory.whiskerRight_snd E.hom ((presheafToSheaf J (Type w)).obj (yoneda.obj U))
      have h1 : (CartesianMonoidalCategory.lift (𝟙 E.left) E.hom ≫
            ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left) ≫ CartesianMonoidalCategory.fst ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
          ((terminal.from E).left ≫ (chartDiagonalSection (J := J) U).left) ≫
            CartesianMonoidalCategory.fst ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
        (Category.assoc ..).trans ((congrArg _ hmapfst).trans
          (((Category.assoc ..).symm.trans
            (congrArg (· ≫ E.hom) (CartesianMonoidalCategory.lift_fst (𝟙 E.left) E.hom))).trans
            ((Category.id_comp E.hom).trans
              (((Category.assoc ..).trans (congrArg _ hδfst)).trans
                (Over.w (terminal.from E))).symm)))
      have h2 : (CartesianMonoidalCategory.lift (𝟙 E.left) E.hom ≫
            ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left) ≫ CartesianMonoidalCategory.snd ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
          ((terminal.from E).left ≫ (chartDiagonalSection (J := J) U).left) ≫
            CartesianMonoidalCategory.snd ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
        (Category.assoc ..).trans ((congrArg _ hmapsnd).trans
          ((CartesianMonoidalCategory.lift_snd (𝟙 E.left) E.hom).trans
            (((Category.assoc ..).trans (congrArg _ hδsnd)).trans
              (Over.w (terminal.from E))).symm))
      exact CartesianMonoidalCategory.hom_ext _ _ h1 h2
  have hconeSh : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), IsPullback (stacks08F4SliceChartGraph E).left (terminal.from E).left
        (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left) (chartDiagonalSection (J := J) U).left := by
      intro E
      haveI : IsIso (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom := by
        refine ⟨(terminal.from (Over.mk (𝟙 ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))).left, ?_, Over.w (terminal.from (Over.mk (𝟙 ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))⟩
        have h : Over.homMk ((⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom ≫ (terminal.from (Over.mk (𝟙 ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))).left)
            (by simp [Over.w (terminal.from (Over.mk (𝟙 ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))]) =
            𝟙 (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) :=
          terminal.hom_ext _ _
        have hl := congrArg Over.Hom.left h
        simpa only [Over.homMk_left, Over.id_left] using hl
      have hδfst : (chartDiagonalSection (J := J) U).left ≫
          CartesianMonoidalCategory.fst ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) = (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom :=
        chartDiagonalSection_fst U
      have hδsnd : (chartDiagonalSection (J := J) U).left ≫
          CartesianMonoidalCategory.snd ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) = (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom := by
        have w := Over.w (chartDiagonalSection (J := J) U)
        exact w
      have hmapfst : ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left ≫
          CartesianMonoidalCategory.fst ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
          CartesianMonoidalCategory.fst E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫ E.hom :=
        CartesianMonoidalCategory.whiskerRight_fst E.hom ((presheafToSheaf J (Type w)).obj (yoneda.obj U))
      have hmapsnd : ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left ≫
          CartesianMonoidalCategory.snd ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
          CartesianMonoidalCategory.snd E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
        CartesianMonoidalCategory.whiskerRight_snd E.hom ((presheafToSheaf J (Type w)).obj (yoneda.obj U))
      have hcomm := hcommAll E
      have hc1 : pullback.fst (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
            (chartDiagonalSection (J := J) U).left ≫
          CartesianMonoidalCategory.fst E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫ E.hom =
          pullback.snd (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
            (chartDiagonalSection (J := J) U).left ≫ (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom :=
        (congrArg _ hmapfst.symm).trans
          (((Category.assoc ..).symm.trans
            ((congrArg (· ≫ CartesianMonoidalCategory.fst ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
              pullback.condition).trans
              (Category.assoc ..))).trans (congrArg _ hδfst))
      have hc2 : pullback.fst (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
            (chartDiagonalSection (J := J) U).left ≫
          CartesianMonoidalCategory.snd E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
          pullback.snd (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
            (chartDiagonalSection (J := J) U).left ≫ (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom :=
        (congrArg _ hmapsnd.symm).trans
          (((Category.assoc ..).symm.trans
            ((congrArg (· ≫ CartesianMonoidalCategory.snd ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
              pullback.condition).trans
              (Category.assoc ..))).trans (congrArg _ hδsnd))
      rw [show (stacks08F4SliceChartGraph E).left = CartesianMonoidalCategory.lift (𝟙 E.left) E.hom from rfl]
      refine IsPullback.of_iso_pullback ⟨hcomm⟩
        { hom := pullback.lift (CartesianMonoidalCategory.lift (𝟙 E.left) E.hom)
            (terminal.from E).left hcomm
          inv := pullback.fst (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
            (chartDiagonalSection (J := J) U).left ≫
            CartesianMonoidalCategory.fst E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U))
          hom_inv_id := ?_
          inv_hom_id := ?_ } ?_ ?_
      · show pullback.lift (CartesianMonoidalCategory.lift (𝟙 E.left) E.hom)
            (terminal.from E).left hcomm ≫
          (pullback.fst (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
            (chartDiagonalSection (J := J) U).left ≫
            CartesianMonoidalCategory.fst E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) = 𝟙 E.left
        exact ((Category.assoc ..).symm.trans
          (congrArg (· ≫ CartesianMonoidalCategory.fst E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
            (pullback.lift_fst _ _ _))).trans
          (CartesianMonoidalCategory.lift_fst (𝟙 E.left) E.hom)
      · apply pullback.hom_ext
        · show (pullback.fst (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
              (chartDiagonalSection (J := J) U).left ≫
            CartesianMonoidalCategory.fst E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
            pullback.lift (CartesianMonoidalCategory.lift (𝟙 E.left) E.hom)
              (terminal.from E).left hcomm ≫
            pullback.fst (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
              (chartDiagonalSection (J := J) U).left =
            𝟙 (pullback (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
              (chartDiagonalSection (J := J) U).left) ≫
            pullback.fst (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
              (chartDiagonalSection (J := J) U).left
          have hf1 : ((pullback.fst (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                    (chartDiagonalSection (J := J) U).left ≫
                  CartesianMonoidalCategory.fst E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
                  CartesianMonoidalCategory.lift (𝟙 E.left) E.hom) ≫
                CartesianMonoidalCategory.fst E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
                pullback.fst (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                  (chartDiagonalSection (J := J) U).left ≫
                  CartesianMonoidalCategory.fst E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
            (Category.assoc ..).trans ((congrArg _
              (CartesianMonoidalCategory.lift_fst (𝟙 E.left) E.hom)).trans
              (Category.comp_id _))
          have hf2 : ((pullback.fst (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                    (chartDiagonalSection (J := J) U).left ≫
                  CartesianMonoidalCategory.fst E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
                  CartesianMonoidalCategory.lift (𝟙 E.left) E.hom) ≫
                CartesianMonoidalCategory.snd E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
                pullback.fst (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                  (chartDiagonalSection (J := J) U).left ≫
                  CartesianMonoidalCategory.snd E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
            (Category.assoc ..).trans ((congrArg _
              (CartesianMonoidalCategory.lift_snd (𝟙 E.left) E.hom)).trans
              ((Category.assoc ..).trans (hc1.trans hc2.symm)))
          have hfst : (pullback.fst (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                  (chartDiagonalSection (J := J) U).left ≫
                CartesianMonoidalCategory.fst E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
                CartesianMonoidalCategory.lift (𝟙 E.left) E.hom =
                pullback.fst (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                  (chartDiagonalSection (J := J) U).left :=
            CartesianMonoidalCategory.hom_ext _ _ hf1 hf2
          exact ((Category.assoc ..).trans ((congrArg _
            (pullback.lift_fst _ _ _)).trans hfst)).trans (Category.id_comp _).symm
        · apply (cancel_mono (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom).mp
          show ((pullback.fst (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                (chartDiagonalSection (J := J) U).left ≫
              CartesianMonoidalCategory.fst E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
              pullback.lift (CartesianMonoidalCategory.lift (𝟙 E.left) E.hom)
                (terminal.from E).left hcomm ≫
              pullback.snd (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                (chartDiagonalSection (J := J) U).left) ≫ (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom =
            (𝟙 (pullback (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                (chartDiagonalSection (J := J) U).left) ≫
              pullback.snd (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                (chartDiagonalSection (J := J) U).left) ≫ (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom
          calc ((pullback.fst (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                  (chartDiagonalSection (J := J) U).left ≫
                CartesianMonoidalCategory.fst E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
                pullback.lift (CartesianMonoidalCategory.lift (𝟙 E.left) E.hom)
                  (terminal.from E).left hcomm ≫
                pullback.snd (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                  (chartDiagonalSection (J := J) U).left) ≫ (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom =
              (pullback.fst (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                  (chartDiagonalSection (J := J) U).left ≫
                CartesianMonoidalCategory.fst E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
                (pullback.lift (CartesianMonoidalCategory.lift (𝟙 E.left) E.hom)
                  (terminal.from E).left hcomm ≫
                (pullback.snd (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                  (chartDiagonalSection (J := J) U).left ≫ (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom)) :=
              (Category.assoc ..).trans (Category.assoc ..)
            _ = (pullback.fst (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                  (chartDiagonalSection (J := J) U).left ≫
                CartesianMonoidalCategory.fst E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
                ((terminal.from E).left ≫ (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom) :=
              congrArg _ ((Category.assoc ..).symm.trans
                (congrArg (· ≫ (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom) (pullback.lift_snd _ _ _)))
            _ = pullback.fst (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                  (chartDiagonalSection (J := J) U).left ≫
                (CartesianMonoidalCategory.fst E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫ E.hom) :=
              (congrArg _ (Over.w (terminal.from E))).trans (Category.assoc ..)
            _ = pullback.snd (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                  (chartDiagonalSection (J := J) U).left ≫ (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom := hc1
            _ = (𝟙 (pullback (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                  (chartDiagonalSection (J := J) U).left) ≫
                pullback.snd (((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom).left)
                  (chartDiagonalSection (J := J) U).left) ≫ (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom :=
              (Category.id_comp _).symm.trans (Category.assoc ..).symm
      · exact pullback.lift_fst _ _ _
      · exact pullback.lift_snd _ _ _
  refine ⟨hconeSh E, ?_⟩
  have hconeShE := hconeSh E
  apply IsPullback.of_map (F := Over.forget ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (h := ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom))
    (i := chartDiagonalSection (J := J) U)
  · ext W x
    exact congrFun (congrArg (fun f => f.hom.app W) (hcommAll E)) x
  · exact hconeShE

/-- The graph of the structure morphism of an object over the product with
the chart sheaf composed with the product projections gives the identity and
the diagonal section. -/
private theorem stacks08F4SliceChartGraphEq {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} [HasSheafify J (Type w)] (U : C)
    (E : Sheaf J (Type w)) :
    (stacks08F4SliceChartGraph ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E) ≫
        (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map (CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
      𝟙 ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)) ∧
    (stacks08F4SliceChartGraph ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E) ≫
        (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
      terminal.from ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E) ≫ chartDiagonalSection (J := J) U) := by
  constructor
  ·
      have hf1 : (CartesianMonoidalCategory.lift (𝟙 (MonoidalCategoryStruct.tensorObj E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
            MonoidalCategory.whiskerRight (CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
          CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
          𝟙 (MonoidalCategoryStruct.tensorObj E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫ CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
        (Category.assoc ..).trans ((congrArg _
          (CartesianMonoidalCategory.whiskerRight_fst _ _)).trans
          ((Category.assoc ..).symm.trans (congrArg (· ≫ CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
            (CartesianMonoidalCategory.lift_fst (𝟙 (MonoidalCategoryStruct.tensorObj E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))))
      have hf2 : (CartesianMonoidalCategory.lift (𝟙 (MonoidalCategoryStruct.tensorObj E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
            MonoidalCategory.whiskerRight (CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
          CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
          𝟙 (MonoidalCategoryStruct.tensorObj E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫ CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
        (Category.assoc ..).trans ((congrArg _
          (CartesianMonoidalCategory.whiskerRight_snd _ _)).trans
          ((CartesianMonoidalCategory.lift_snd (𝟙 (MonoidalCategoryStruct.tensorObj E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).trans
            (Category.id_comp _).symm))
      exact Comma.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ hf1 hf2) rfl
  ·
      have hδfst : (chartDiagonalSection (J := J) U).left ≫
          CartesianMonoidalCategory.fst ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) = (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom :=
        chartDiagonalSection_fst U
      have hδsnd : (chartDiagonalSection (J := J) U).left ≫
          CartesianMonoidalCategory.snd ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) = (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom := by
        have w := Over.w (chartDiagonalSection (J := J) U)
        exact w
      have hf1 : (CartesianMonoidalCategory.lift (𝟙 (MonoidalCategoryStruct.tensorObj E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
            MonoidalCategory.whiskerRight (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
          CartesianMonoidalCategory.fst ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
          ((terminal.from ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)).left ≫
            (chartDiagonalSection (J := J) U).left) ≫
            CartesianMonoidalCategory.fst ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
        ((Category.assoc ..).trans ((congrArg _
          (CartesianMonoidalCategory.whiskerRight_fst _ _)).trans
          ((Category.assoc ..).symm.trans ((congrArg (· ≫ CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
            (CartesianMonoidalCategory.lift_fst (𝟙 (MonoidalCategoryStruct.tensorObj E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))).trans
            (Category.id_comp _))))).trans
          (((Category.assoc ..).trans (congrArg _ hδfst)).trans
            (Over.w (terminal.from ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)))).symm
      have hf2 : (CartesianMonoidalCategory.lift (𝟙 (MonoidalCategoryStruct.tensorObj E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
            MonoidalCategory.whiskerRight (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
          CartesianMonoidalCategory.snd ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
          ((terminal.from ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)).left ≫
            (chartDiagonalSection (J := J) U).left) ≫
            CartesianMonoidalCategory.snd ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
        ((Category.assoc ..).trans ((congrArg _
          (CartesianMonoidalCategory.whiskerRight_snd _ _)).trans
          (CartesianMonoidalCategory.lift_snd (𝟙 (MonoidalCategoryStruct.tensorObj E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))).trans
          (((Category.assoc ..).trans (congrArg _ hδsnd)).trans
            (Over.w (terminal.from ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)))).symm
      exact Comma.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ hf1 hf2) rfl


/-- The comparison isomorphism at the product object: the two pullback
comparisons at the product with the chart sheaf differ by the canonical
identification of the pulled-back object with the product pullback, whose
components over the two projections are the identity and the given section. -/
private theorem stacks08F4SliceChartMiddleCE {C D : Type w} [SmallCategory C]
    [SmallCategory D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    (U : C) (H : GeometricMorphism J K)
    (sH : ⊤_ (Sheaf K (Type w)) ⟶ H.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (F₁ F₂ : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⥤ Sheaf K (Type w))
    (β₁ : (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ⋙ F₁ ≅ H.L) (β₂ : (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ⋙ F₂ ≅ H.L)
    (γ₁ : F₁.obj (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≅ ⊤_ (Sheaf K (Type w)))
    (γ₂ : F₂.obj (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≅ ⊤_ (Sheaf K (Type w)))
    (eqS₁ : F₁.map (chartDiagonalSection (J := J) U) ≫ β₁.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) = γ₁.hom ≫ sH)
    (eqS₂ : F₂.map (chartDiagonalSection (J := J) U) ≫ β₂.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) = γ₂.hom ≫ sH)
    (κ₁ : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), F₁.obj E ≅ pullback (H.L.map E.hom) sH)
    (κ₂ : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), F₂.obj E ≅ pullback (H.L.map E.hom) sH)
    (hκ₁fst : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), (κ₁ E).hom ≫ pullback.fst (H.L.map E.hom) sH =
      F₁.map (stacks08F4SliceChartGraph E) ≫ β₁.hom.app E.left)
    (hκ₁snd : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), (κ₁ E).hom ≫ pullback.snd (H.L.map E.hom) sH =
      terminal.from (F₁.obj E))
    (hκ₂fst : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), (κ₂ E).hom ≫ pullback.fst (H.L.map E.hom) sH =
      F₂.map (stacks08F4SliceChartGraph E) ≫ β₂.hom.app E.left)
    (hκ₂snd : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), (κ₂ E).hom ≫ pullback.snd (H.L.map E.hom) sH =
      terminal.from (F₂.obj E)) :
    ∃ cE : ∀ (E : Sheaf J (Type w)), H.L.obj E ≅
        pullback (H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) sH,
      (∀ (E : Sheaf J (Type w)), (cE E).hom ≫
        pullback.snd (H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) sH =
          terminal.from (H.L.obj E)) ∧
      (∀ (E : Sheaf J (Type w)), (cE E).hom ≫
        pullback.fst (H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) sH ≫
          H.L.map (CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
          𝟙 (H.L.obj E)) ∧
      (∀ (E : Sheaf J (Type w)), (cE E).hom ≫
        pullback.fst (H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) sH ≫
          H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
          terminal.from (H.L.obj E) ≫ sH) ∧
      (∀ (E : Sheaf J (Type w)), κ₁ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E) = β₁.app E ≪≫ cE E) := by
    haveI : PreservesFiniteLimits H.L := H.preservesFiniteLimits
    have hgraph_fst : ∀ (E : Sheaf J (Type w)),
        stacks08F4SliceChartGraph ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E) ≫ (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map (CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
          𝟙 ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E) :=
      fun E => (stacks08F4SliceChartGraphEq (J := J) U E).1
    have hgraph_snd : ∀ (E : Sheaf J (Type w)),
        stacks08F4SliceChartGraph ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E) ≫ (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
          terminal.from ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E) ≫ chartDiagonalSection (J := J) U :=
      fun E => (stacks08F4SliceChartGraphEq (J := J) U E).2
    let cE : ∀ (E : Sheaf J (Type w)), H.L.obj E ≅
        pullback (H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) sH :=
      fun E => (β₁.app E).symm ≪≫ κ₁ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)
    have hcEs : ∀ (E : Sheaf J (Type w)), (cE E).hom ≫
        pullback.snd (H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) sH =
          terminal.from (H.L.obj E) :=
      fun E => (Category.assoc ..).trans
        ((congrArg (β₁.inv.app E ≫ ·) (hκ₁snd ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E))).trans
          (terminal.hom_ext _ _))
    have hcEf1 : ∀ (E : Sheaf J (Type w)), (cE E).hom ≫
        pullback.fst (H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) sH ≫
          H.L.map (CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
          𝟙 (H.L.obj E) := by
      intro E
      calc (cE E).hom ≫ pullback.fst (H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) sH ≫
            H.L.map (CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
          β₁.inv.app E ≫ (F₁.map (stacks08F4SliceChartGraph ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)) ≫
            β₁.hom.app ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E).left) ≫
            H.L.map (CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) :=
          (congrArg (· ≫ (pullback.fst (H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) sH ≫ H.L.map (CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) (show (cE E).hom = β₁.inv.app E ≫ (κ₁ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)).hom from by rw [show (cE E).hom = ((β₁.app E).symm ≪≫ κ₁ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)).hom from rfl, Iso.trans_hom, Iso.symm_hom]; exact congrArg (· ≫ (κ₁ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)).hom) (Iso.app_inv β₁ E))).trans
            ((Category.assoc ..).trans (congrArg (β₁.inv.app E ≫ ·)
              ((Category.assoc ..).symm.trans (congrArg (· ≫ H.L.map (CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) (hκ₁fst ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E))))))
        _ = β₁.inv.app E ≫ β₁.hom.app E :=
          ((congrArg (β₁.inv.app E ≫ ·) (Category.assoc _ _ _).symm).symm.trans
            ((congrArg (β₁.inv.app E ≫ F₁.map (stacks08F4SliceChartGraph ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)) ≫ ·) (β₁.hom.naturality (CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).symm).trans
              ((congrArg (β₁.inv.app E ≫ ·) (Category.assoc _ _ _).symm).trans
                ((congrArg (β₁.inv.app E ≫ ·) (congrArg (· ≫ β₁.hom.app E) (F₁.map_comp _ _).symm)).trans
                  ((congrArg (β₁.inv.app E ≫ ·) (congrArg (· ≫ β₁.hom.app E) (congrArg F₁.map (hgraph_fst E)))).trans
                    ((congrArg (β₁.inv.app E ≫ ·) (congrArg (· ≫ β₁.hom.app E) (F₁.map_id _))).trans
                      (congrArg (β₁.inv.app E ≫ ·) (Category.id_comp _))))))))
        _ = 𝟙 (H.L.obj E) := Iso.inv_hom_id_app β₁ E
    have hcEf2 : ∀ (E : Sheaf J (Type w)), (cE E).hom ≫
        pullback.fst (H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) sH ≫
          H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
          terminal.from (H.L.obj E) ≫ sH := by
      intro E
      calc (cE E).hom ≫ pullback.fst (H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) sH ≫
            H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
          β₁.inv.app E ≫ (F₁.map (stacks08F4SliceChartGraph ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)) ≫
            β₁.hom.app ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E).left) ≫
            H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) :=
          (congrArg (· ≫ (pullback.fst (H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) sH ≫ H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) (show (cE E).hom = β₁.inv.app E ≫ (κ₁ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)).hom from by rw [show (cE E).hom = ((β₁.app E).symm ≪≫ κ₁ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)).hom from rfl, Iso.trans_hom, Iso.symm_hom]; exact congrArg (· ≫ (κ₁ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)).hom) (Iso.app_inv β₁ E))).trans
            ((Category.assoc ..).trans (congrArg (β₁.inv.app E ≫ ·)
              ((Category.assoc ..).symm.trans (congrArg (· ≫ H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) (hκ₁fst ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E))))))
        _ = β₁.inv.app E ≫ F₁.map (terminal.from ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)) ≫ γ₁.hom ≫ sH := by
          calc β₁.inv.app E ≫ (F₁.map (stacks08F4SliceChartGraph ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)) ≫
                β₁.hom.app ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E).left) ≫
                H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
              β₁.inv.app E ≫ (F₁.map (stacks08F4SliceChartGraph ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)) ≫
                (F₁.map ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫ β₁.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) := by rw [Category.assoc]; exact (congrArg (β₁.inv.app E ≫ F₁.map (stacks08F4SliceChartGraph ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)) ≫ ·) (β₁.hom.naturality (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).symm).trans (congrArg (β₁.inv.app E ≫ ·) (Category.assoc (F₁.map (stacks08F4SliceChartGraph ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E))) (F₁.map ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) (β₁.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).symm)
            _ = β₁.inv.app E ≫ (F₁.map (terminal.from ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)) ≫
                F₁.map (chartDiagonalSection (J := J) U)) ≫ β₁.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by
              rw [congrArg (β₁.inv.app E ≫ ·) (Category.assoc (F₁.map (stacks08F4SliceChartGraph ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E))) (F₁.map ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) (β₁.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).symm, ← F₁.map_comp, hgraph_snd, F₁.map_comp]
            _ = β₁.inv.app E ≫ F₁.map (terminal.from ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)) ≫ γ₁.hom ≫ sH := by
              rw [Category.assoc, eqS₁]
        _ = terminal.from (H.L.obj E) ≫ sH :=
          by rw [← Category.assoc, ← Category.assoc, show ((β₁.inv.app E ≫ F₁.map (terminal.from ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E))) ≫ γ₁.hom) = terminal.from (H.L.obj E) from terminal.hom_ext _ _]
    have hκβ₁ : ∀ (E : Sheaf J (Type w)),
        κ₁ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E) = β₁.app E ≪≫ cE E :=
      fun E => (Iso.self_symm_id_assoc (β₁.app E) (κ₁ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E))).symm
    exact ⟨cE, hcEs, hcEf1, hcEf2, hκβ₁⟩

/-- The transported diagonal section under the slice-site equivalence, followed
by the comparison iso from the slice morphism and its square, equals the
terminal transport composed with the given section. -/
private theorem stacks08F4SliceChartMiddleEqS {C D : Type w} [SmallCategory C]
    [SmallCategory D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    (U : C) (rU : GeometricMorphism J (J.over U)) (H : GeometricMorphism J K)
    (eU : rU.L ≅ J.overPullback (Type w) U)
    (tU : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
      rU.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (htU : ∀ (B : Over U) x,
      ((tU ≫ eU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app (op B)) x =
        ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.left) B.hom)
    (sH : ⊤_ (Sheaf K (Type w)) ⟶
      H.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (eqU : Sheaf (J.over U) (Type w) ≌ Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (κU : J.overPullback (Type w) U ⋙ eqU.functor ≅ toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (hTopU : eqU.functor.obj (⊤_ (Sheaf (J.over U) (Type w))) ≅
      ⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))
    (hsec : hTopU.inv ≫ eqU.functor.map (tU ≫ eU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
        κU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) = chartDiagonalSection (J := J) U)
    (δiso : (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ⋙ eqU.inverse ≅ J.overPullback (Type w) U)
    (hδiso : δiso.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
      eqU.inverse.map (κU.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
        eqU.unitIso.inv.app ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))
    (θ : GeometricMorphism (J.over U) K)
    (sq : GeometricMorphism.Iso (GeometricMorphism.comp rU θ) H)
    (h : θ.L.map tU ≫ sq.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) = terminal.from _ ≫ sH) :
    (eqU.inverse ⋙ θ.L).map (chartDiagonalSection (J := J) U) ≫
      (((Functor.isoWhiskerRight δiso θ.L) ≪≫
        (Functor.isoWhiskerRight eU.symm θ.L) ≪≫ sq.alpha).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
      (θ.L.map (eqU.inverse.map hTopU.inv) ≫
        θ.L.map (eqU.unitIso.inv.app (⊤_ (Sheaf (J.over U) (Type w)))) ≫
        terminalComparison θ.L) ≫ sH := by
      have key : eqU.inverse.map (chartDiagonalSection U) ≫ δiso.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
          eqU.inverse.map hTopU.inv ≫
            eqU.unitIso.inv.app (⊤_ (Sheaf (J.over U) (Type w))) ≫
            (tU ≫ eU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) := by
        calc eqU.inverse.map (chartDiagonalSection U) ≫ δiso.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
              eqU.inverse.map hTopU.inv ≫
                eqU.inverse.map (eqU.functor.map (tU ≫ eU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
                eqU.unitIso.inv.app ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) := by rw [← hsec, hδiso, ← Category.assoc, ← Functor.map_comp]; simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id, Functor.comp_obj, Functor.map_id, Functor.map_comp]
          _ = eqU.inverse.map hTopU.inv ≫
              eqU.unitIso.inv.app (⊤_ (Sheaf (J.over U) (Type w))) ≫
              (tU ≫ eU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) := congrArg (fun x => eqU.inverse.map hTopU.inv ≫ x) (eqU.unitIso.inv.naturality (tU ≫ eU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))
      have hw1 : (Functor.isoWhiskerRight δiso θ.L).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
          θ.L.map (δiso.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) := by
        rw [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
      have hw2 : (Functor.isoWhiskerRight eU.symm θ.L).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
          θ.L.map (eU.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) := by
        rw [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom]
      have hβcomp : (((Functor.isoWhiskerRight δiso θ.L) ≪≫
              (Functor.isoWhiskerRight eU.symm θ.L) ≪≫ sq.alpha).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
          θ.L.map (δiso.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫ θ.L.map (eU.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
            sq.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by
        calc (((Functor.isoWhiskerRight δiso θ.L) ≪≫
                (Functor.isoWhiskerRight eU.symm θ.L) ≪≫ sq.alpha).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
              (Functor.isoWhiskerRight δiso θ.L).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
                (Functor.isoWhiskerRight eU.symm θ.L).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
                sq.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
            (congrArg (fun α => NatTrans.app α ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) (Iso.trans_hom (Functor.isoWhiskerRight δiso θ.L) (Functor.isoWhiskerRight eU.symm θ.L ≪≫ sq.alpha))).trans
              (congrArg (fun x => (Functor.isoWhiskerRight δiso θ.L).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫ x)
                (congrArg (fun α => NatTrans.app α ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) (Iso.trans_hom (Functor.isoWhiskerRight eU.symm θ.L) sq.alpha)))
          _ = θ.L.map (δiso.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫ θ.L.map (eU.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
              sq.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by rw [hw1, hw2]
      calc (eqU.inverse ⋙ θ.L).map (chartDiagonalSection U) ≫
            (((Functor.isoWhiskerRight δiso θ.L) ≪≫
              (Functor.isoWhiskerRight eU.symm θ.L) ≪≫ sq.alpha).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
          θ.L.map (eqU.inverse.map (chartDiagonalSection U)) ≫
            θ.L.map (δiso.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫ θ.L.map (eU.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
            sq.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by rw [hβcomp, Functor.comp_map]
        _ = θ.L.map (eqU.inverse.map hTopU.inv) ≫
            θ.L.map (eqU.unitIso.inv.app (⊤_ (Sheaf (J.over U) (Type w)))) ≫
            (θ.L.map tU ≫ sq.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) := by
          calc θ.L.map (eqU.inverse.map (chartDiagonalSection U)) ≫
                θ.L.map (δiso.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
                θ.L.map (eU.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
                sq.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
              θ.L.map (eqU.inverse.map (chartDiagonalSection U) ≫
                  δiso.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
                θ.L.map (eU.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
                sq.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by rw [← Category.assoc, ← θ.L.map_comp]
            _ = θ.L.map (eqU.inverse.map hTopU.inv ≫
                  eqU.unitIso.inv.app (⊤_ (Sheaf (J.over U) (Type w))) ≫
                  (tU ≫ eU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
                θ.L.map (eU.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
                sq.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by rw [key]
            _ = θ.L.map (eqU.inverse.map hTopU.inv ≫
                  eqU.unitIso.inv.app (⊤_ (Sheaf (J.over U) (Type w))) ≫ tU) ≫
                sq.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
              (Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ sq.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) (θ.L.map_comp _ _).symm).trans
                  (congrArg (· ≫ sq.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) (congrArg θ.L.map
                    (by rw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id] : (eqU.inverse.map hTopU.inv ≫
                      eqU.unitIso.inv.app (⊤_ (Sheaf (J.over U) (Type w))) ≫
                      (tU ≫ eU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫ eU.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
                    eqU.inverse.map hTopU.inv ≫
                      eqU.unitIso.inv.app (⊤_ (Sheaf (J.over U) (Type w))) ≫ tU))))
            _ = θ.L.map (eqU.inverse.map hTopU.inv) ≫
                θ.L.map (eqU.unitIso.inv.app (⊤_ (Sheaf (J.over U) (Type w)))) ≫
                (θ.L.map tU ≫ sq.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) := by
              rw [θ.L.map_comp, θ.L.map_comp]
              exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
        _ = (θ.L.map (eqU.inverse.map hTopU.inv) ≫
            θ.L.map (eqU.unitIso.inv.app (⊤_ (Sheaf (J.over U) (Type w)))) ≫
            terminalComparison θ.L) ≫ sH := by rw [h, Subsingleton.elim (terminal.from (θ.L.obj (⊤_ (Sheaf (J.over U) (Type w))))) (terminalComparison θ.L)]; simp only [Category.assoc]
    

/-- The second pullback comparison at the product object is the composite of
the comparison of the second functor with the canonical comparison
isomorphism, by cancelling the monoidal comparison and checking both product
projections. -/
private theorem stacks08F4SliceChartMiddleKBeta2 {C D : Type w} [SmallCategory C]
    [SmallCategory D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    (U : C) (H : GeometricMorphism J K)
    (sH : ⊤_ (Sheaf K (Type w)) ⟶ H.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (F₂ : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⥤ Sheaf K (Type w))
    (β₂ : (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ⋙ F₂ ≅ H.L)
    (γ₂ : F₂.obj (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≅ ⊤_ (Sheaf K (Type w)))
    (eqS₂ : F₂.map (chartDiagonalSection (J := J) U) ≫ β₂.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) = γ₂.hom ≫ sH)
    (κ₂ : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), F₂.obj E ≅ pullback (H.L.map E.hom) sH)
    (hκ₂fst : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), (κ₂ E).hom ≫ pullback.fst (H.L.map E.hom) sH =
      F₂.map (stacks08F4SliceChartGraph E) ≫ β₂.hom.app E.left)
    (hκ₂snd : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), (κ₂ E).hom ≫ pullback.snd (H.L.map E.hom) sH =
      terminal.from (F₂.obj E))
    (cE : ∀ (E : Sheaf J (Type w)), H.L.obj E ≅
      pullback (H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) sH)
    (hcEf1 : ∀ (E : Sheaf J (Type w)), (cE E).hom ≫
      pullback.fst (H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) sH ≫
        H.L.map (CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) = 𝟙 (H.L.obj E))
    (hcEf2 : ∀ (E : Sheaf J (Type w)), (cE E).hom ≫
      pullback.fst (H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) sH ≫
        H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
        terminal.from (H.L.obj E) ≫ sH)
    (hcEs : ∀ (E : Sheaf J (Type w)), (cE E).hom ≫
      pullback.snd (H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) sH =
        terminal.from (H.L.obj E)) :
    ∀ (E : Sheaf J (Type w)), κ₂ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E) = β₂.app E ≪≫ cE E := by
  intro E
  letI : PreservesFiniteLimits H.L := H.preservesFiniteLimits
  have hμfst : (CartesianMonoidalCategory.prodComparisonIso H.L E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom ≫ CartesianMonoidalCategory.fst (H.L.obj E) (H.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) = H.L.map (CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) := by simp only [CartesianMonoidalCategory.prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_fst]
  have hμsnd : (CartesianMonoidalCategory.prodComparisonIso H.L E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom ≫ CartesianMonoidalCategory.snd (H.L.obj E) (H.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) = H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) := by simp only [CartesianMonoidalCategory.prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_snd]
  have hgraphEq := stacks08F4SliceChartGraphEq (J := J) U E
  apply Iso.ext
  apply pullback.hom_ext
  · apply (cancel_mono (CartesianMonoidalCategory.prodComparisonIso H.L E ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom).mp
    apply CartesianMonoidalCategory.hom_ext
    · exact ((((Category.assoc _ _ _).trans (congrArg (((κ₂ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)).hom ≫ pullback.fst (H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) sH) ≫ ·) hμfst)).trans
        ((congrArg (· ≫ H.L.map (CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) (hκ₂fst ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E))).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (F₂.map (stacks08F4SliceChartGraph ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)) ≫ ·) (β₂.hom.naturality (CartesianMonoidalCategory.fst E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).symm).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ β₂.hom.app E) (F₂.map_comp _ _).symm).trans
                  ((congrArg (· ≫ β₂.hom.app E) (congrArg F₂.map (hgraphEq).1)).trans
                    ((congrArg (· ≫ β₂.hom.app E) (F₂.map_id _)).trans (Category.id_comp _))))))))).trans
        ((Category.assoc _ _ _).trans ((congrArg (β₂.hom.app E ≫ ·) (Category.assoc _ _ _).symm).trans ((congrArg (β₂.hom.app E ≫ ·) (hcEf1 E)).trans (Category.comp_id _)))).symm)
    · exact ((((Category.assoc _ _ _).trans (congrArg (((κ₂ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)).hom ≫ pullback.fst (H.L.map (CartesianMonoidalCategory.snd E ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) sH) ≫ ·) hμsnd)).trans ((Category.assoc _ _ _).trans ((congrArg ((κ₂ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)).hom ≫ ·) (pullback.condition)).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ sH) (hκ₂snd ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E))))))).trans (((Category.assoc _ _ _).trans ((congrArg ((β₂.app E ≪≫ cE E).hom ≫ ·) (pullback.condition)).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ sH) ((Category.assoc _ _ _).trans ((congrArg (β₂.hom.app E ≫ ·) (hcEs E)).trans (Subsingleton.elim _ _)))))))).symm)
  · exact ((hκ₂snd ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)).trans (((Category.assoc _ _ _).trans ((congrArg (β₂.hom.app E ≫ ·) (hcEs E)).trans (Subsingleton.elim _ _))).symm))

/-- Uniqueness of a geometric morphism into a slice topos over a fixed base
geometric morphism and a fixed section: two geometric morphisms `θ₁ θ₂` from the topos
of `K` into the slice topos over `U`, lying over `H` by invertible squares `sq₁ sq₂` and
carrying the tautological section `tU` to the same section `sH`, are isomorphic by an
invertible two-morphism whose left whiskering by `rU` followed by `sq₂` is `sq₁`. -/
@[blueprint "stacks_08F4_slice_geometric_uniqueness"]
theorem stacks08F4SliceGeometricUniqueness {C D : Type w} [SmallCategory C]
    [SmallCategory D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    (U : C) (rU : GeometricMorphism J (J.over U)) (H : GeometricMorphism J K)
    (eU : rU.L ≅ J.overPullback (Type w) U)
    (tU : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
      rU.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (htU : ∀ (B : Over U) x,
      ((tU ≫ eU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app (op B)) x =
        ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.left) B.hom)
    (sH : ⊤_ (Sheaf K (Type w)) ⟶
      H.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (θ₁ θ₂ : GeometricMorphism (J.over U) K)
    (sq₁ : GeometricMorphism.Iso (GeometricMorphism.comp rU θ₁) H)
    (sq₂ : GeometricMorphism.Iso (GeometricMorphism.comp rU θ₂) H)
    (h₁ : θ₁.L.map tU ≫ sq₁.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) = terminal.from _ ≫ sH)
    (h₂ : θ₂.L.map tU ≫ sq₂.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) = terminal.from _ ≫ sH) :
    ∃ α : GeometricMorphism.Iso θ₁ θ₂,
      Functor.isoWhiskerLeft rU.L α.alpha ≪≫ sq₂.alpha = sq₁.alpha := by
    haveI : PreservesFiniteLimits θ₁.L := θ₁.preservesFiniteLimits
    haveI : PreservesFiniteLimits θ₂.L := θ₂.preservesFiniteLimits
    obtain ⟨eqU, κU, hTopU, hsecU⟩ := sliceSiteOverSheafEquiv (J := J) U
    haveI : eqU.inverse.IsEquivalence := by infer_instance
    let F₁ : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⥤ Sheaf K (Type w) := eqU.inverse ⋙ θ₁.L
    let F₂ : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⥤ Sheaf K (Type w) := eqU.inverse ⋙ θ₂.L
    haveI : PreservesFiniteLimits F₁ := by infer_instance
    haveI : PreservesFiniteLimits F₂ := by infer_instance
    let δiso : (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ⋙ eqU.inverse ≅ J.overPullback (Type w) U :=
      (Functor.isoWhiskerRight κU.symm eqU.inverse) ≪≫
        (Functor.associator _ _ _) ≪≫
        (Functor.isoWhiskerLeft _ eqU.unitIso.symm) ≪≫ (Functor.rightUnitor _)
    let β₁ : (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ⋙ F₁ ≅ H.L :=
      (Functor.isoWhiskerRight δiso θ₁.L) ≪≫
        (Functor.isoWhiskerRight eU.symm θ₁.L) ≪≫ sq₁.alpha
    let β₂ : (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ⋙ F₂ ≅ H.L :=
      (Functor.isoWhiskerRight δiso θ₂.L) ≪≫
        (Functor.isoWhiskerRight eU.symm θ₂.L) ≪≫ sq₂.alpha
    let γ₁ : F₁.obj (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≅ ⊤_ (Sheaf K (Type w)) :=
      θ₁.L.mapIso (eqU.inverse.mapIso hTopU).symm ≪≫
        θ₁.L.mapIso (eqU.unitIso.app (⊤_ (Sheaf (J.over U) (Type w)))).symm ≪≫
        PreservesTerminal.iso θ₁.L
    let γ₂ : F₂.obj (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≅ ⊤_ (Sheaf K (Type w)) :=
      θ₂.L.mapIso (eqU.inverse.mapIso hTopU).symm ≪≫
        θ₂.L.mapIso (eqU.unitIso.app (⊤_ (Sheaf (J.over U) (Type w)))).symm ≪≫
        PreservesTerminal.iso θ₂.L
    have eqSgen := stacks08F4SliceChartMiddleEqS (J := J) (K := K) U rU H eU tU htU sH eqU κU
      hTopU (hsecU (tU ≫ eU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) htU) δiso (by simp [δiso, Category.assoc])
    have eqS₁ : F₁.map (chartDiagonalSection U) ≫ β₁.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) = γ₁.hom ≫ sH := by
      have h := eqSgen θ₁ sq₁ h₁
      simpa [F₁, β₁, γ₁, PreservesTerminal.iso_hom] using h
    have eqS₂ : F₂.map (chartDiagonalSection U) ≫ β₂.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) = γ₂.hom ≫ sH := by
      have h := eqSgen θ₂ sq₂ h₂
      simpa [F₂, β₂, γ₂, PreservesTerminal.iso_hom] using h
    have hcone : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), IsPullback (stacks08F4SliceChartGraph E) (terminal.from E)
        ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom) (chartDiagonalSection (J := J) U) :=
      fun E => (stacks08F4SliceChartGraphPullback (J := J) U E).2
    have hlimgen : ∀ (F : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⥤ Sheaf K (Type w)) [PreservesFiniteLimits F]
        (β : (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ⋙ F ≅ H.L)
        (γ : F.obj (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≅ ⊤_ (Sheaf K (Type w)))
        (eqS : F.map (chartDiagonalSection (J := J) U) ≫ β.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) = γ.hom ≫ sH)
        (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), IsPullback (F.map (stacks08F4SliceChartGraph E) ≫ β.hom.app E.left)
          (terminal.from (F.obj E)) (H.L.map E.hom) sH := by
      intro F _ β γ eqS E
      have h1 := (hcone E).map F
      refine h1.of_iso' (Iso.refl _) (β.app E.left).symm γ.symm (β.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).symm ?_ ?_ ?_ ?_
      · exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans ((congrArg (F.map (stacks08F4SliceChartGraph E) ≫ ·) (Iso.hom_inv_id_app β E.left)).symm.trans (Category.assoc _ _ _).symm))
      · apply (cancel_mono γ.hom).mp
        calc F.map (terminal.from E) ≫ γ.hom = terminal.from (F.obj E) :=
              terminal.hom_ext _ _
          _ = terminal.from (F.obj E) ≫ γ.inv ≫ γ.hom := by simp
      · apply (cancel_mono (β.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).mp
        calc β.inv.app E.left ≫ F.map ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map E.hom) ≫ β.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
            β.inv.app E.left ≫ (β.hom.app E.left ≫ H.L.map E.hom) :=
            congrArg _ (β.hom.naturality E.hom)
          _ = H.L.map E.hom := by
            rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
          _ = H.L.map E.hom ≫ β.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫ β.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by
            rw [Iso.inv_hom_id_app, Category.comp_id]
      · calc γ.inv ≫ F.map (chartDiagonalSection (J := J) U) =
            γ.inv ≫ (F.map (chartDiagonalSection (J := J) U) ≫ β.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
              β.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by exact (((congrArg (fun x => γ.inv ≫ x) (Category.assoc (F.map (chartDiagonalSection (J := J) U)) (β.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) (β.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))).trans (congrArg (fun x => γ.inv ≫ x) (congrArg (fun y => F.map (chartDiagonalSection (J := J) U) ≫ y) (Iso.hom_inv_id_app β ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))).trans ((Category.assoc ..).symm.trans (Category.comp_id _))).symm
          _ = γ.inv ≫ (γ.hom ≫ sH) ≫ β.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
            congrArg (fun x => γ.inv ≫ (x ≫ β.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) eqS
          _ = sH ≫ β.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by
            rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hlim₁ : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), IsPullback
        (F₁.map (stacks08F4SliceChartGraph E) ≫ β₁.hom.app E.left) (terminal.from (F₁.obj E))
        (H.L.map E.hom) sH :=
      fun E => hlimgen F₁ β₁ γ₁ eqS₁ E
    have hlim₂ : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), IsPullback
        (F₂.map (stacks08F4SliceChartGraph E) ≫ β₂.hom.app E.left) (terminal.from (F₂.obj E))
        (H.L.map E.hom) sH :=
      fun E => hlimgen F₂ β₂ γ₂ eqS₂ E
    let κ₁ : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), F₁.obj E ≅ pullback (H.L.map E.hom) sH :=
      fun E => (hlim₁ E).isoPullback
    let κ₂ : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), F₂.obj E ≅ pullback (H.L.map E.hom) sH :=
      fun E => (hlim₂ E).isoPullback
    have hκ₁fst : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))),
        (κ₁ E).hom ≫ pullback.fst (H.L.map E.hom) sH =
          F₁.map (stacks08F4SliceChartGraph E) ≫ β₁.hom.app E.left :=
        fun E => (hlim₁ E).isoPullback_hom_fst
    have hκ₁snd : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))),
        (κ₁ E).hom ≫ pullback.snd (H.L.map E.hom) sH =
          terminal.from (F₁.obj E) :=
        fun E => (hlim₁ E).isoPullback_hom_snd
    have hκ₂fst : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))),
        (κ₂ E).hom ≫ pullback.fst (H.L.map E.hom) sH =
          F₂.map (stacks08F4SliceChartGraph E) ≫ β₂.hom.app E.left :=
        fun E => (hlim₂ E).isoPullback_hom_fst
    have hκ₂snd : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))),
        (κ₂ E).hom ≫ pullback.snd (H.L.map E.hom) sH =
          terminal.from (F₂.obj E) :=
        fun E => (hlim₂ E).isoPullback_hom_snd
    obtain ⟨cE, hcEs, hcEf1, hcEf2, hκβ₁⟩ := stacks08F4SliceChartMiddleCE (J := J) (K := K) U H sH
      F₁ F₂ β₁ β₂ γ₁ γ₂ eqS₁ eqS₂ κ₁ κ₂ hκ₁fst hκ₁snd hκ₂fst hκ₂snd
    have hκβ₂ : ∀ (E : Sheaf J (Type w)),
        κ₂ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E) = β₂.app E ≪≫ cE E :=
      fun E => stacks08F4SliceChartMiddleKBeta2 (J := J) (K := K) U H sH F₂ β₂ γ₂ eqS₂ κ₂ hκ₂fst hκ₂snd
        cE hcEf1 hcEf2 hcEs E
    have hgraphnat : ∀ {E E' : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))} (φ : E ⟶ E'),
        stacks08F4SliceChartGraph E ≫ (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map φ.left = φ ≫ stacks08F4SliceChartGraph E' := by
      intro E E' φ
      apply Over.OverMorphism.ext
      show CartesianMonoidalCategory.lift (𝟙 E.left) E.hom ≫
          MonoidalCategoryStruct.whiskerRight φ.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
        φ.left ≫ CartesianMonoidalCategory.lift (𝟙 E'.left) E'.hom
      apply CartesianMonoidalCategory.hom_ext
      · calc (CartesianMonoidalCategory.lift (𝟙 E.left) E.hom ≫
              MonoidalCategoryStruct.whiskerRight φ.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
            CartesianMonoidalCategory.fst E'.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
          CartesianMonoidalCategory.lift (𝟙 E.left) E.hom ≫
            (MonoidalCategoryStruct.whiskerRight φ.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
              CartesianMonoidalCategory.fst E'.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) :=
          Category.assoc _ _ _
        _ = CartesianMonoidalCategory.lift (𝟙 E.left) E.hom ≫
            (CartesianMonoidalCategory.fst E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫ φ.left) :=
          congrArg _ (CartesianMonoidalCategory.whiskerRight_fst φ.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
        _ = φ.left ≫ CartesianMonoidalCategory.lift (𝟙 E'.left) E'.hom ≫
            CartesianMonoidalCategory.fst E'.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by
          rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp,
            CartesianMonoidalCategory.lift_fst, Category.comp_id]
      · calc (CartesianMonoidalCategory.lift (𝟙 E.left) E.hom ≫
              MonoidalCategoryStruct.whiskerRight φ.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
            CartesianMonoidalCategory.snd E'.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
          CartesianMonoidalCategory.lift (𝟙 E.left) E.hom ≫
            (MonoidalCategoryStruct.whiskerRight φ.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
              CartesianMonoidalCategory.snd E'.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) :=
          Category.assoc _ _ _
        _ = CartesianMonoidalCategory.lift (𝟙 E.left) E.hom ≫
            CartesianMonoidalCategory.snd E.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
          congrArg _ (CartesianMonoidalCategory.whiskerRight_snd φ.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
        _ = φ.left ≫ CartesianMonoidalCategory.lift (𝟙 E'.left) E'.hom ≫
            CartesianMonoidalCategory.snd E'.left ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by
          rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd, Over.w φ]
    have hG2 : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), F₂.map (stacks08F4SliceChartGraph E) =
        (κ₂ E).hom ≫ pullback.fst (H.L.map E.hom) sH ≫ β₂.inv.app E.left := by
      intro E
      rw [← Category.assoc, hκ₂fst E, Category.assoc, Iso.hom_inv_id_app]
      exact (Category.comp_id _).symm
    have hκ₂invG : ∀ (E : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), (κ₂ E).inv ≫ F₂.map (stacks08F4SliceChartGraph E) =
        pullback.fst (H.L.map E.hom) sH ≫ β₂.inv.app E.left := by
      intro E
      rw [hG2 E, ← Category.assoc (κ₂ E).inv (κ₂ E).hom
        (pullback.fst (H.L.map E.hom) sH ≫ β₂.inv.app E.left), Iso.inv_hom_id, Category.id_comp]
    have hαOverNat : ∀ {E E' : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))} (φ : E ⟶ E'),
        F₁.map φ ≫ (κ₁ E' ≪≫ (κ₂ E').symm).hom = (κ₁ E ≪≫ (κ₂ E).symm).hom ≫ F₂.map φ := by
      intro E E' φ
      have hβ₁nat : F₁.map ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map φ.left) ≫ β₁.hom.app E'.left =
          β₁.hom.app E.left ≫ H.L.map φ.left := β₁.hom.naturality φ.left
      have hβ₂nat : F₂.map ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map φ.left) ≫ β₂.hom.app E'.left =
          β₂.hom.app E.left ≫ H.L.map φ.left := β₂.hom.naturality φ.left
      have hF2κfst : F₂.map φ ≫ (κ₂ E').hom ≫ pullback.fst (H.L.map E'.hom) sH =
          F₂.map (stacks08F4SliceChartGraph E) ≫ β₂.hom.app E.left ≫ H.L.map φ.left := by
        rw [hκ₂fst E', ← Category.assoc (F₂.map φ) (F₂.map (stacks08F4SliceChartGraph E')) (β₂.hom.app E'.left),
          ← Functor.map_comp, ← hgraphnat φ, Functor.map_comp,
          Category.assoc (F₂.map (stacks08F4SliceChartGraph E)) (F₂.map ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map φ.left)) (β₂.hom.app E'.left),
          hβ₂nat]
      have hF2κsnd : F₂.map φ ≫ (κ₂ E').hom ≫ pullback.snd (H.L.map E'.hom) sH =
          terminal.from (F₂.obj E) := by
        rw [hκ₂snd E']
        exact Subsingleton.elim _ _
      have key2 : (κ₂ E).inv ≫ (F₂.map (stacks08F4SliceChartGraph E) ≫ β₂.hom.app E.left ≫ H.L.map φ.left) =
          pullback.fst (H.L.map E.hom) sH ≫ H.L.map φ.left := by
        rw [← Category.assoc (κ₂ E).inv (F₂.map (stacks08F4SliceChartGraph E)) (β₂.hom.app E.left ≫ H.L.map φ.left),
          hκ₂invG E, Category.assoc (pullback.fst (H.L.map E.hom) sH) (β₂.inv.app E.left)
            (β₂.hom.app E.left ≫ H.L.map φ.left),
          ← Category.assoc (β₂.inv.app E.left) (β₂.hom.app E.left) (H.L.map φ.left),
          Iso.inv_hom_id_app, Category.id_comp]
      have hLHSfst : ((F₁.map φ ≫ (κ₁ E' ≪≫ (κ₂ E').symm).hom) ≫ (κ₂ E').hom) ≫
          pullback.fst (H.L.map E'.hom) sH =
          F₁.map (stacks08F4SliceChartGraph E) ≫ β₁.hom.app E.left ≫ H.L.map φ.left := by
        show ((F₁.map φ ≫ ((κ₁ E').hom ≫ (κ₂ E').inv)) ≫ (κ₂ E').hom) ≫
            pullback.fst (H.L.map E'.hom) sH = _
        rw [← Category.assoc (F₁.map φ) (κ₁ E').hom (κ₂ E').inv,
          Category.assoc (F₁.map φ ≫ (κ₁ E').hom) (κ₂ E').inv (κ₂ E').hom,
          Iso.inv_hom_id, Category.comp_id,
          Category.assoc (F₁.map φ) (κ₁ E').hom (pullback.fst (H.L.map E'.hom) sH),
          hκ₁fst E', ← Category.assoc (F₁.map φ) (F₁.map (stacks08F4SliceChartGraph E')) (β₁.hom.app E'.left),
          ← Functor.map_comp, ← hgraphnat φ, Functor.map_comp,
          Category.assoc (F₁.map (stacks08F4SliceChartGraph E)) (F₁.map ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).map φ.left)) (β₁.hom.app E'.left),
          hβ₁nat]
      have hRHSfst : (((κ₁ E ≪≫ (κ₂ E).symm).hom ≫ F₂.map φ) ≫ (κ₂ E').hom) ≫
          pullback.fst (H.L.map E'.hom) sH =
          F₁.map (stacks08F4SliceChartGraph E) ≫ β₁.hom.app E.left ≫ H.L.map φ.left := by
        show ((((κ₁ E).hom ≫ (κ₂ E).inv) ≫ F₂.map φ) ≫ (κ₂ E').hom) ≫
            pullback.fst (H.L.map E'.hom) sH = _
        rw [Category.assoc (((κ₁ E).hom ≫ (κ₂ E).inv) ≫ F₂.map φ) (κ₂ E').hom
            (pullback.fst (H.L.map E'.hom) sH),
          Category.assoc ((κ₁ E).hom ≫ (κ₂ E).inv) (F₂.map φ)
            ((κ₂ E').hom ≫ pullback.fst (H.L.map E'.hom) sH),
          Category.assoc (κ₁ E).hom (κ₂ E).inv
            (F₂.map φ ≫ (κ₂ E').hom ≫ pullback.fst (H.L.map E'.hom) sH),
          hF2κfst, key2, ← Category.assoc (κ₁ E).hom (pullback.fst (H.L.map E.hom) sH) (H.L.map φ.left),
          hκ₁fst E, Category.assoc]
      have hLHSsnd : ((F₁.map φ ≫ (κ₁ E' ≪≫ (κ₂ E').symm).hom) ≫ (κ₂ E').hom) ≫
          pullback.snd (H.L.map E'.hom) sH = terminal.from (F₁.obj E) := by
        show ((F₁.map φ ≫ ((κ₁ E').hom ≫ (κ₂ E').inv)) ≫ (κ₂ E').hom) ≫
            pullback.snd (H.L.map E'.hom) sH = _
        rw [← Category.assoc (F₁.map φ) (κ₁ E').hom (κ₂ E').inv,
          Category.assoc (F₁.map φ ≫ (κ₁ E').hom) (κ₂ E').inv (κ₂ E').hom,
          Iso.inv_hom_id, Category.comp_id,
          Category.assoc (F₁.map φ) (κ₁ E').hom (pullback.snd (H.L.map E'.hom) sH),
          hκ₁snd E']
        exact Subsingleton.elim _ _
      have hRHSsnd : (((κ₁ E ≪≫ (κ₂ E).symm).hom ≫ F₂.map φ) ≫ (κ₂ E').hom) ≫
          pullback.snd (H.L.map E'.hom) sH = terminal.from (F₁.obj E) := by
        show ((((κ₁ E).hom ≫ (κ₂ E).inv) ≫ F₂.map φ) ≫ (κ₂ E').hom) ≫
            pullback.snd (H.L.map E'.hom) sH = _
        rw [Category.assoc (((κ₁ E).hom ≫ (κ₂ E).inv) ≫ F₂.map φ) (κ₂ E').hom
            (pullback.snd (H.L.map E'.hom) sH),
          Category.assoc ((κ₁ E).hom ≫ (κ₂ E).inv) (F₂.map φ)
            ((κ₂ E').hom ≫ pullback.snd (H.L.map E'.hom) sH),
          Category.assoc (κ₁ E).hom (κ₂ E).inv
            (F₂.map φ ≫ (κ₂ E').hom ≫ pullback.snd (H.L.map E'.hom) sH),
          hF2κsnd]
        exact Subsingleton.elim _ _
      apply (cancel_mono (κ₂ E').hom).mp
      apply pullback.hom_ext
      · exact hLHSfst.trans hRHSfst.symm
      · exact hLHSsnd.trans hRHSsnd.symm
    let αOver : F₁ ≅ F₂ := NatIso.ofComponents (fun E => κ₁ E ≪≫ (κ₂ E).symm) hαOverNat
    have hαLNat : ∀ {Y Z : Sheaf (J.over U) (Type w)} (f : Y ⟶ Z),
        θ₁.L.map f ≫ (θ₁.L.mapIso (eqU.unitIso.app Z) ≪≫
          αOver.app (eqU.functor.obj Z) ≪≫ θ₂.L.mapIso (eqU.unitIso.app Z).symm).hom =
          (θ₁.L.mapIso (eqU.unitIso.app Y) ≪≫
            αOver.app (eqU.functor.obj Y) ≪≫ θ₂.L.mapIso (eqU.unitIso.app Y).symm).hom ≫
            θ₂.L.map f := by
      intro Y Z f
      have hunf : f ≫ eqU.unitIso.hom.app Z =
          eqU.unitIso.hom.app Y ≫ eqU.inverse.map (eqU.functor.map f) :=
        eqU.unitIso.hom.naturality f
      have huniv : eqU.inverse.map (eqU.functor.map f) ≫ eqU.unitIso.inv.app Z =
          eqU.unitIso.inv.app Y ≫ f :=
        eqU.unitIso.inv.naturality f
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
      calc θ₁.L.map f ≫ θ₁.L.map (eqU.unitIso.hom.app Z) ≫
            (αOver.app (eqU.functor.obj Z)).hom ≫ θ₂.L.map (eqU.unitIso.inv.app Z) =
          θ₁.L.map (eqU.unitIso.hom.app Y) ≫ F₁.map (eqU.functor.map f) ≫
            (αOver.app (eqU.functor.obj Z)).hom ≫ θ₂.L.map (eqU.unitIso.inv.app Z) := by
            rw [show F₁.map (eqU.functor.map f) =
              θ₁.L.map (eqU.inverse.map (eqU.functor.map f)) from rfl]
            simp only [← Category.assoc, ← Functor.map_comp, hunf]
        _ = θ₁.L.map (eqU.unitIso.hom.app Y) ≫ (αOver.app (eqU.functor.obj Y)).hom ≫
            F₂.map (eqU.functor.map f) ≫ θ₂.L.map (eqU.unitIso.inv.app Z) :=
            congrArg (θ₁.L.map (eqU.unitIso.hom.app Y) ≫ ·)
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ θ₂.L.map (eqU.unitIso.inv.app Z))
                  (αOver.hom.naturality (eqU.functor.map f))).trans (Category.assoc _ _ _)))
        _ = θ₁.L.map (eqU.unitIso.hom.app Y) ≫ (αOver.app (eqU.functor.obj Y)).hom ≫
            θ₂.L.map (eqU.unitIso.inv.app Y) ≫ θ₂.L.map f := by
            rw [show F₂.map (eqU.functor.map f) =
              θ₂.L.map (eqU.inverse.map (eqU.functor.map f)) from rfl]
            simp only [← Category.assoc, ← Functor.map_comp, huniv]
    let αL : θ₁.L ≅ θ₂.L := NatIso.ofComponents (fun X =>
      θ₁.L.mapIso (eqU.unitIso.app X) ≪≫
        αOver.app (eqU.functor.obj X) ≪≫
        θ₂.L.mapIso (eqU.unitIso.app X).symm) hαLNat
    refine ⟨Sheaf.RingedToposMorphism.geometricIsoFromInverseImage αL, ?_⟩
    rw [(Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections αL).1]
    apply Iso.ext
    apply NatTrans.ext
    funext E
    show αL.hom.app (rU.L.obj E) ≫ sq₂.alpha.hom.app E = sq₁.alpha.hom.app E
    have hδisoE : δiso.hom.app E = eqU.inverse.map (κU.inv.app E) ≫
        eqU.unitIso.inv.app ((J.overPullback (Type w) U).obj E) := by
      simp [δiso, Category.assoc]
    have hβ₁E : β₁.hom.app E = θ₁.L.map (δiso.hom.app E) ≫ θ₁.L.map (eU.inv.app E) ≫
        sq₁.alpha.hom.app E := by
      have hw2a : (Functor.isoWhiskerRight eU.symm θ₁.L).hom.app E =
          θ₁.L.map (eU.inv.app E) := by
        rw [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom]
      have hw2 : (Functor.isoWhiskerRight eU.symm θ₁.L ≪≫ sq₁.alpha).hom.app E =
          θ₁.L.map (eU.inv.app E) ≫ sq₁.alpha.hom.app E :=
        (congrArg (fun α => NatTrans.app α E)
          (Iso.trans_hom (Functor.isoWhiskerRight eU.symm θ₁.L) sq₁.alpha)).trans
          (congrArg (· ≫ sq₁.alpha.hom.app E) hw2a)
      calc β₁.hom.app E =
            θ₁.L.map (δiso.hom.app E) ≫
              (Functor.isoWhiskerRight eU.symm θ₁.L ≪≫ sq₁.alpha).hom.app E := by
            show ((Functor.isoWhiskerRight δiso θ₁.L) ≪≫
              ((Functor.isoWhiskerRight eU.symm θ₁.L) ≪≫ sq₁.alpha)).hom.app E = _
            rw [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
              Functor.whiskerRight_app]
        _ = θ₁.L.map (δiso.hom.app E) ≫ θ₁.L.map (eU.inv.app E) ≫ sq₁.alpha.hom.app E :=
            congrArg _ hw2
    have hβ₂E : β₂.hom.app E = θ₂.L.map (δiso.hom.app E) ≫ θ₂.L.map (eU.inv.app E) ≫
        sq₂.alpha.hom.app E := by
      have hw2a : (Functor.isoWhiskerRight eU.symm θ₂.L).hom.app E =
          θ₂.L.map (eU.inv.app E) := by
        rw [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom]
      have hw2 : (Functor.isoWhiskerRight eU.symm θ₂.L ≪≫ sq₂.alpha).hom.app E =
          θ₂.L.map (eU.inv.app E) ≫ sq₂.alpha.hom.app E :=
        (congrArg (fun α => NatTrans.app α E)
          (Iso.trans_hom (Functor.isoWhiskerRight eU.symm θ₂.L) sq₂.alpha)).trans
          (congrArg (· ≫ sq₂.alpha.hom.app E) hw2a)
      calc β₂.hom.app E =
            θ₂.L.map (δiso.hom.app E) ≫
              (Functor.isoWhiskerRight eU.symm θ₂.L ≪≫ sq₂.alpha).hom.app E := by
            show ((Functor.isoWhiskerRight δiso θ₂.L) ≪≫
              ((Functor.isoWhiskerRight eU.symm θ₂.L) ≪≫ sq₂.alpha)).hom.app E = _
            rw [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
              Functor.whiskerRight_app]
        _ = θ₂.L.map (δiso.hom.app E) ≫ θ₂.L.map (eU.inv.app E) ≫ sq₂.alpha.hom.app E :=
            congrArg _ hw2
    have hαOverTO : αOver.hom.app ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E) = β₁.hom.app E ≫ β₂.inv.app E := by
      show ((κ₁ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)) ≪≫ (κ₂ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E)).symm).hom =
        β₁.hom.app E ≫ β₂.inv.app E
      rw [hκβ₁ E, hκβ₂ E]
      exact (Category.assoc _ _ _).trans
        (congrArg ((β₁.app E).hom ≫ ·)
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (β₂.app E).inv) (Iso.hom_inv_id (cE E))).trans (Category.id_comp _))))
    have hsq₂ : sq₂.alpha.hom.app E = θ₂.L.map (eU.hom.app E) ≫ θ₂.L.map (δiso.inv.app E) ≫
        β₂.hom.app E := by
      rw [hβ₂E, ← Category.assoc (θ₂.L.map (eU.hom.app E)) (θ₂.L.map (δiso.inv.app E))
        (θ₂.L.map (δiso.hom.app E) ≫ θ₂.L.map (eU.inv.app E) ≫ sq₂.alpha.hom.app E)]
      simp only [← Category.assoc, ← Functor.map_comp]
      rw [Category.assoc (eU.hom.app E) (δiso.inv.app E) (δiso.hom.app E), Iso.inv_hom_id_app,
        Category.comp_id, ← Category.assoc (θ₂.L.map (eU.hom.app E)) (θ₂.L.map (eU.inv.app E))
          (sq₂.alpha.hom.app E),
        ← Functor.map_comp, Iso.hom_inv_id_app]
      simp only [CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).symm
    let φ₂ : eqU.functor.obj (rU.L.obj E) ⟶ (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E :=
      eqU.functor.map (eU.hom.app E) ≫ κU.hom.app E
    have hφ₂def : φ₂ = eqU.functor.map (eU.hom.app E) ≫ κU.hom.app E := rfl
    have hφ₂nat : αOver.hom.app (eqU.functor.obj (rU.L.obj E)) ≫ F₂.map φ₂ =
        F₁.map φ₂ ≫ αOver.hom.app ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj E) :=
      (αOver.hom.naturality φ₂).symm
    have hunf : eqU.unitIso.hom.app (rU.L.obj E) ≫
        eqU.inverse.map (eqU.functor.map (eU.hom.app E)) =
        eU.hom.app E ≫ eqU.unitIso.hom.app ((J.overPullback (Type w) U).obj E) :=
      (eqU.unitIso.hom.naturality (eU.hom.app E)).symm
    have hunitφ₂base : (eqU.unitIso.hom.app (rU.L.obj E) ≫ eqU.inverse.map φ₂) ≫
        δiso.hom.app E = eU.hom.app E := by
      calc (eqU.unitIso.hom.app (rU.L.obj E) ≫ eqU.inverse.map φ₂) ≫ δiso.hom.app E =
            ((eqU.unitIso.hom.app (rU.L.obj E) ≫
              eqU.inverse.map (eqU.functor.map (eU.hom.app E))) ≫
              eqU.inverse.map (κU.hom.app E)) ≫ eqU.inverse.map (κU.inv.app E) ≫
              eqU.unitIso.inv.app ((J.overPullback (Type w) U).obj E) := by
            rw [hφ₂def, Functor.map_comp, hδisoE]
            simp only [← Category.assoc]
        _ = eU.hom.app E := by
            rw [Category.assoc (eqU.unitIso.hom.app (rU.L.obj E) ≫
                eqU.inverse.map (eqU.functor.map (eU.hom.app E)))
              (eqU.inverse.map (κU.hom.app E))
              (eqU.inverse.map (κU.inv.app E) ≫
                eqU.unitIso.inv.app ((J.overPullback (Type w) U).obj E)),
              hunf, Category.assoc (eU.hom.app E)
                (eqU.unitIso.hom.app ((J.overPullback (Type w) U).obj E))
                (eqU.inverse.map (κU.hom.app E) ≫ eqU.inverse.map (κU.inv.app E) ≫
                  eqU.unitIso.inv.app ((J.overPullback (Type w) U).obj E)),
              ← Category.assoc (eqU.inverse.map (κU.hom.app E)) (eqU.inverse.map (κU.inv.app E))
                (eqU.unitIso.inv.app ((J.overPullback (Type w) U).obj E)),
              ← Functor.map_comp, Iso.hom_inv_id_app]
            erw [CategoryTheory.Functor.map_id, Category.id_comp]
            rw [Iso.hom_inv_id_app]
            exact Category.comp_id _
    have hunitφ₂' : eqU.unitIso.hom.app (rU.L.obj E) ≫ eqU.inverse.map φ₂ ≫ δiso.hom.app E ≫
        eU.inv.app E = 𝟙 (rU.L.obj E) := by
      rw [← Category.assoc, ← Category.assoc, hunitφ₂base, Iso.hom_inv_id_app]
    have hunitinvφ₂ : eqU.unitIso.inv.app (rU.L.obj E) ≫ eU.hom.app E =
        eqU.inverse.map φ₂ ≫ δiso.hom.app E := by
      have hcalc : eqU.inverse.map φ₂ ≫ δiso.hom.app E =
          eqU.unitIso.inv.app (rU.L.obj E) ≫ eU.hom.app E := by
        calc eqU.inverse.map φ₂ ≫ δiso.hom.app E =
              eqU.inverse.map (eqU.functor.map (eU.hom.app E)) ≫
                eqU.unitIso.inv.app ((J.overPullback (Type w) U).obj E) := by
              rw [hφ₂def, Functor.map_comp, hδisoE]
              simp only [← Category.assoc, ← Functor.map_comp]
              rw [Category.assoc (eqU.functor.map (eU.hom.app E)) (κU.hom.app E) (κU.inv.app E),
                Iso.hom_inv_id_app]
              exact congrArg (· ≫ eqU.unitIso.inv.app ((J.overPullback (Type w) U).obj E))
                (congrArg eqU.inverse.map (Category.comp_id _))
          _ = eqU.unitIso.inv.app (rU.L.obj E) ≫ eU.hom.app E :=
              eqU.unitIso.inv.naturality (eU.hom.app E)
      exact hcalc.symm
    have key' : αOver.hom.app (eqU.functor.obj (rU.L.obj E)) ≫
        θ₂.L.map (eqU.inverse.map φ₂) ≫ β₂.hom.app E = F₁.map φ₂ ≫ β₁.hom.app E := by
      rw [show θ₂.L.map (eqU.inverse.map φ₂) = F₂.map φ₂ from rfl,
        ← Category.assoc (αOver.hom.app (eqU.functor.obj (rU.L.obj E))) (F₂.map φ₂) (β₂.hom.app E),
        hφ₂nat, hαOverTO,
        ← Category.assoc (F₁.map φ₂) (β₁.hom.app E) (β₂.inv.app E),
        Category.assoc (F₁.map φ₂ ≫ β₁.hom.app E) (β₂.inv.app E) (β₂.hom.app E),
        Iso.inv_hom_id_app, Category.comp_id]
    have htail : αOver.hom.app (eqU.functor.obj (rU.L.obj E)) ≫
        θ₂.L.map (eqU.unitIso.inv.app (rU.L.obj E)) ≫ sq₂.alpha.hom.app E =
        αOver.hom.app (eqU.functor.obj (rU.L.obj E)) ≫ θ₂.L.map (eqU.inverse.map φ₂) ≫
          β₂.hom.app E := by
      rw [hsq₂, ← Category.assoc (θ₂.L.map (eqU.unitIso.inv.app (rU.L.obj E)))
        (θ₂.L.map (eU.hom.app E))
        (θ₂.L.map (δiso.inv.app E) ≫ β₂.hom.app E),
        ← Functor.map_comp, hunitinvφ₂,
        ← Category.assoc (θ₂.L.map (eqU.inverse.map φ₂ ≫ δiso.hom.app E))
          (θ₂.L.map (δiso.inv.app E)) (β₂.hom.app E),
        ← Functor.map_comp,
        Category.assoc (eqU.inverse.map φ₂) (δiso.hom.app E) (δiso.inv.app E),
        Iso.hom_inv_id_app]
      exact congrArg (αOver.hom.app (eqU.functor.obj (rU.L.obj E)) ≫ ·)
        (congrArg (· ≫ β₂.hom.app E) (congrArg θ₂.L.map (Category.comp_id _)))
    exact ((Category.assoc (θ₁.L.map (eqU.unitIso.hom.app (rU.L.obj E)))
        (αOver.hom.app (eqU.functor.obj (rU.L.obj E)) ≫
          θ₂.L.map (eqU.unitIso.inv.app (rU.L.obj E))) (sq₂.alpha.hom.app E)).trans
        (congrArg (θ₁.L.map (eqU.unitIso.hom.app (rU.L.obj E)) ≫ ·)
          ((Category.assoc (αOver.hom.app (eqU.functor.obj (rU.L.obj E)))
            (θ₂.L.map (eqU.unitIso.inv.app (rU.L.obj E))) (sq₂.alpha.hom.app E)).symm.trans
            htail))).trans
      ((congrArg (θ₁.L.map (eqU.unitIso.hom.app (rU.L.obj E)) ≫ ·) key').trans (by
        rw [show F₁.map φ₂ = θ₁.L.map (eqU.inverse.map φ₂) from rfl, hβ₁E]
        simp only [← Category.assoc, ← Functor.map_comp]
        rw [Category.assoc (eqU.unitIso.hom.app (rU.L.obj E)) (eqU.inverse.map φ₂)
            (δiso.hom.app E),
          ← Category.assoc (θ₁.L.map (eqU.unitIso.hom.app (rU.L.obj E) ≫ eqU.inverse.map φ₂ ≫
              δiso.hom.app E)) (θ₁.L.map (eU.inv.app E)) (sq₁.alpha.hom.app E),
          ← Functor.map_comp,
          Category.assoc (eqU.unitIso.hom.app (rU.L.obj E))
            (eqU.inverse.map φ₂ ≫ δiso.hom.app E) (eU.inv.app E),
          Category.assoc (eqU.inverse.map φ₂) (δiso.hom.app E) (eU.inv.app E), hunitφ₂']
        exact (congrArg (· ≫ sq₁.alpha.hom.app E)
          (CategoryTheory.Functor.map_id θ₁.L (rU.L.obj E))).trans (Category.id_comp _)))

end HodgeAtoms.Stack
