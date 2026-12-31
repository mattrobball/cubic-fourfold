module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact.common_predecessor
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact.chart_equalizer

/-!
# Cofilteredness of `StructuredArrow U p₁` (step 3 of assessment #653)

Common predecessors are landed (`inverseImageStructuredArrow_exists_span`);
this adds equalization of parallel arrows via the chart equalizer.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- For a source chart `U`, the structured-arrow category of squares over `U`
along the first projection `p₁` is cofiltered or empty: any two squares have a
common predecessor, and any two parallel arrows between squares are equalized
by an arrow from a further square. -/
@[blueprint "def.stack_layer.users.obstruction_theory.inverse_image_exact.cofiltered"]
theorem inverseImageStructuredArrow_isCofilteredOrEmpty {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object)} :
    IsCofilteredOrEmpty (StructuredArrow U (inverseImageSquareCategory X₁ X₂ c).2.1) := by
  refine ⟨fun D E => ?_, ?_⟩
  · obtain ⟨S, f', g', -⟩ := inverseImageStructuredArrow_exists_span c D E
    exact ⟨S, f', g', trivial⟩
  · intro D D' f g
    -- `f g : D ⟶ D'`; `tD` equalizes their target components.
    have htDf : inverseImageStructuredArrowToTarget c D ≫
          (f.right.hom.right).hom.φ = inverseImageStructuredArrowToTarget c D' := by
      have hφ : EtaleSiteHom.φ (D.hom.hom ≫ (f.right.hom.left).hom) =
          EtaleSiteHom.φ D'.hom.hom :=
        congrArg (fun q : U ⟶ D'.right.obj.left => EtaleSiteHom.φ q.hom) f.w
      calc inverseImageStructuredArrowToTarget c D ≫ (f.right.hom.right).hom.φ
          = (EtaleSiteHom.φ D.hom.hom ≫ D.right.obj.hom) ≫
              (f.right.hom.right).hom.φ := by rw [inverseImageStructuredArrowToTarget_eq]
        _ = EtaleSiteHom.φ D.hom.hom ≫
              ((f.right.hom.left).hom.φ ≫ D'.right.obj.hom) := by
            rw [Category.assoc, ← f.right.hom.w]
        _ = (EtaleSiteHom.φ D.hom.hom ≫ (f.right.hom.left).hom.φ) ≫
              D'.right.obj.hom := (Category.assoc _ _ _).symm
        _ = EtaleSiteHom.φ (D.hom.hom ≫ (f.right.hom.left).hom) ≫
              D'.right.obj.hom := rfl
        _ = EtaleSiteHom.φ D'.hom.hom ≫ D'.right.obj.hom := by rw [hφ]
        _ = inverseImageStructuredArrowToTarget c D' := by
            rw [inverseImageStructuredArrowToTarget_eq]
    have htDg : inverseImageStructuredArrowToTarget c D ≫
          (g.right.hom.right).hom.φ = inverseImageStructuredArrowToTarget c D' := by
      have hφ : EtaleSiteHom.φ (D.hom.hom ≫ (g.right.hom.left).hom) =
          EtaleSiteHom.φ D'.hom.hom :=
        congrArg (fun q : U ⟶ D'.right.obj.left => EtaleSiteHom.φ q.hom) g.w
      calc inverseImageStructuredArrowToTarget c D ≫ (g.right.hom.right).hom.φ
          = (EtaleSiteHom.φ D.hom.hom ≫ D.right.obj.hom) ≫
              (g.right.hom.right).hom.φ := by rw [inverseImageStructuredArrowToTarget_eq]
        _ = EtaleSiteHom.φ D.hom.hom ≫
              ((g.right.hom.left).hom.φ ≫ D'.right.obj.hom) := by
            rw [Category.assoc, ← g.right.hom.w]
        _ = (EtaleSiteHom.φ D.hom.hom ≫ (g.right.hom.left).hom.φ) ≫
              D'.right.obj.hom := (Category.assoc _ _ _).symm
        _ = EtaleSiteHom.φ (D.hom.hom ≫ (g.right.hom.left).hom) ≫
              D'.right.obj.hom := rfl
        _ = EtaleSiteHom.φ D'.hom.hom ≫ D'.right.obj.hom := by rw [hφ]
        _ = inverseImageStructuredArrowToTarget c D' := by
            rw [inverseImageStructuredArrowToTarget_eq]
    obtain ⟨E, e, he_eq, -, hspace⟩ := inverseImageChartEqualizerSiteArrow
      D.right.obj.right D'.right.obj.right (f.right.hom.right).hom
      (g.right.hom.right).hom
    obtain ⟨l, hl, -⟩ := hspace (inverseImageStructuredArrowToTarget c D)
      (htDf.trans htDg.symm)
    have hm : l.hom ≫ homOfStrongTrans E.object.v =
        homOfStrongTrans U.object.v ≫ c.hom := by
      have he := etaleSiteHom_φ_hom_comp e
      have ht := inverseImageStructuredArrowToTarget_hom_comp c D
      calc l.hom ≫ homOfStrongTrans E.object.v
          = l.hom ≫ (e.φ.hom ≫ homOfStrongTrans D.right.obj.right.object.v) := by
            rw [← he]
        _ = (l ≫ e.φ).hom ≫ homOfStrongTrans D.right.obj.right.object.v := rfl
        _ = homOfStrongTrans U.object.v ≫ c.hom := by rw [hl]; exact ht
    have hfst : (inverseImageSquareCategory X₁ X₂ c).2.1.obj
        (inverseImageSquareMk c U E l hm) = U :=
      inverseImageSquareMk_fst c U E l hm
    let S : StructuredArrow U (inverseImageSquareCategory X₁ X₂ c).2.1 :=
      StructuredArrow.mk (eqToHom hfst.symm)
    have hwD : EtaleSiteHom.φ D.hom.hom ≫ D.right.obj.hom = l ≫ e.φ := by
      rw [← inverseImageStructuredArrowToTarget_eq]; exact hl.symm
    have htriD : S.hom ≫ (inverseImageSquareCategory X₁ X₂ c).2.1.map
        (inverseImageSquareHomMk c D.hom (InducedCategory.homMk e) hwD) = D.hom := by
      show eqToHom hfst.symm ≫ _ = D.hom
      rw [inverseImageSquareHomMk_fst_map, ← Category.assoc, eqToHom_trans]
      exact Category.id_comp _
    let h : S ⟶ D := StructuredArrow.homMk
      (inverseImageSquareHomMk c D.hom (InducedCategory.homMk e) hwD) htriD
    refine ⟨S, h, ?_⟩
    apply StructuredArrow.hom_ext
    apply inverseImageSquareHom_ext c
    · show (inverseImageSquareCategory X₁ X₂ c).2.1.map (h.right ≫ f.right) =
        (inverseImageSquareCategory X₁ X₂ c).2.1.map (h.right ≫ g.right)
      rw [Functor.map_comp, Functor.map_comp]
      have hfstmap : (inverseImageSquareCategory X₁ X₂ c).2.1.map h.right =
          eqToHom (inverseImageSquareMk_fst c U E l hm) ≫ D.hom :=
        inverseImageSquareHomMk_fst_map c D.hom (InducedCategory.homMk e) hwD
      rw [hfstmap, Category.assoc, Category.assoc, f.w, g.w]
    · show (inverseImageSquareCategory X₁ X₂ c).2.2.map (h.right ≫ f.right) =
        (inverseImageSquareCategory X₁ X₂ c).2.2.map (h.right ≫ g.right)
      rw [Functor.map_comp, Functor.map_comp]
      have hsndmap : (inverseImageSquareCategory X₁ X₂ c).2.2.map h.right =
          eqToHom (inverseImageSquareMk_snd c U E l hm) ≫ InducedCategory.homMk e :=
        inverseImageSquareHomMk_snd_map c D.hom (InducedCategory.homMk e) hwD
      rw [hsndmap, Category.assoc, Category.assoc,
        inverseImageSquareSnd_map_hom_right, inverseImageSquareSnd_map_hom_right]
      congr 1
      show InducedCategory.homMk (e ≫ (f.right.hom.right).hom) =
        InducedCategory.homMk (e ≫ (g.right.hom.right).hom)
      rw [he_eq]

end HodgeAtoms.Stack
