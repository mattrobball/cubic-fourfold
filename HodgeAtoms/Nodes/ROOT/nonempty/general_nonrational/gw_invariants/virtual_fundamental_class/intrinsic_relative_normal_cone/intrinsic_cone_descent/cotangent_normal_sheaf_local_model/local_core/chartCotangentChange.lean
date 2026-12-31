module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartEtaleCotangentIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_transitions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

/-- Pasting the triangle of chart maps with the two identity squares over the base. -/
theorem chartSourceCell_paste {C : Type*} [Bicategory C] {F L X D : C}
    (j : F ⟶ L) (i : L ⟶ X) (m : F ⟶ X) (x : X ⟶ D) (α : m ≅ j ≫ i) :
    let l := i ≫ x
    let f := m ≫ x
    let ci := (ρ_ l).symm
    let cj := (α_ j i x).symm ≪≫ whiskerRightIso α.symm x ≪≫ (ρ_ f).symm
    whiskerRightIso α x ≪≫
      (((α_ j i x) ≪≫ whiskerLeftIso j ci ≪≫
        (α_ j l (𝟙 D)).symm ≪≫ whiskerRightIso cj (𝟙 D) ≪≫
        α_ f (𝟙 D) (𝟙 D)) ≪≫ whiskerLeftIso f (λ_ (𝟙 D))) = (ρ_ f).symm := by
  dsimp only
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  simp [whiskerLeft_rightUnitor_inv, whiskerRight_id]

/- The composition cell of represented stacks, written as in the normal-sheaf local model. -/
set_option quotPrecheck false in
local notation "mapComp" =>
  (fun {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y) =>
    (eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) (yoneda.map_comp f g)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map f) (yoneda.map g) :
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from HodgeAtoms.schemeStackMap (f ≫ g)) ≅
        HodgeAtoms.schemeStackMap f ≫ HodgeAtoms.schemeStackMap g))

set_option backward.isDefEq.respectTransparency false in
/-- The étale cotangent isomorphisms commute with a chart change. -/
theorem normalChartEtaleCotangentIso_change {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (A : RelativeDmCotangentPresentation p) (u v : RelativeConeEmbeddingChart p)
    (kc : NormalSheafChartChange p mapComp v u)
    (hU : IsDeligneMumford (schemeStack u.U)) (hV : IsDeligneMumford (schemeStack v.U))
    (U : RelativeDmCotangentPresentation (u.toSource.vcomp p))
    (V : RelativeDmCotangentPresentation (v.toSource.vcomp p))
    [locX : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [locU : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack u.U).toSchPseudofunctor)))]
    [locV : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack v.U).toSchPseudofunctor)))] :
    let f : (schemeStack v.U).toSchPseudofunctor ⟶ (schemeStack u.U).toSchPseudofunctor := schemeStackMap kc.ambient.chartMap
    let e : f ≫ (u.toSource.vcomp p) ≅ (v.toSource.vcomp p) ≫ (𝟙 S.toSchPseudofunctor) :=
      (Bicategory.associator (a := (schemeStack v.U).toSchPseudofunctor) (b := (schemeStack u.U).toSchPseudofunctor) (c := X.toSchPseudofunctor) (d := S.toSchPseudofunctor) f u.toSource p).symm ≪≫ (whiskerRightIso kc.sourceCell.symm p) ≪≫
        (Bicategory.rightUnitor (a := (schemeStack v.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) (v.toSource.vcomp p)).symm
    let δU := (RelativeDmCotangentDescent hU hV hS hS (u.toSource.vcomp p)
      (v.toSource.vcomp p) f (𝟙 S.toSchPseudofunctor) e U V).val

    (dmEtaleDerivedTwoMorphism hX hV kc.sourceCell).hom.app (A.cotangentObject hX hS) ≫
      (dmDerivedPullbackCompIso u.toSource f hX hU hV).hom.app (A.cotangentObject hX hS) ≫
      (dmStackDerivedPullback f hU hV).map (normalChartEtaleCotangentIso hX hS u hU A U).hom ≫
      δU = (normalChartEtaleCotangentIso hX hS v hV A V).hom := by
  intro f e δU
  unfold δU
  rw [normalChartEtaleCotangentIso_hom, normalChartEtaleCotangentIso_hom,
    ← relativeDmCotangentDescent_comp hX hU hV hS hS hS (e' := e) A U V]
  refine (congrArg (_ ≫ ·) (relativeDmCotangentDescent_val_congr_bottom _ _ _ A V hX hV hS hS
    (β := Bicategory.leftUnitor (𝟙 S.toSchPseudofunctor)) rfl)).trans ?_
  exact relativeDmCotangentDescent_val_congr_left _ _ _ A V hX hV hS hS (α := kc.sourceCell)
    (chartSourceCell_paste f u.toSource v.toSource p kc.sourceCell)

end HodgeAtoms.Stack.CotangentLocal
