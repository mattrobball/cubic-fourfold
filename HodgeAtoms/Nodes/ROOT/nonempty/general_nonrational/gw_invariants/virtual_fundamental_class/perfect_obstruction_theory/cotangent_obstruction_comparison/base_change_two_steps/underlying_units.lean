module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_simplicial_map_of_eta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
import TauCeti.CategoryTheory.Adjunction.Mates

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

section Modules

variable {C D B : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory B]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [H.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify H AddCommGrpCat.{u + 1}] [H.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
  {T : Sheaf H CommRingCat.{u + 1}}


/-- The underlying scalar-extension maps compose through the canonical
composition constraint of module pullback. -/
theorem modulePullbackCompIso_underlyingUnit
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    (M : SheafOfModules.{u+1} (ringCatSheaf R)) :
    let U := SheafOfModules.toSheaf (ringCatSheaf T) ⋙ sheafCompose H (forget AddCommGrpCat.{u+1})
    modulePullbackUnitUnderlyingMap (f.comp g) M ≫ U.map ((modulePullbackCompIso f g).hom.app M) =
      g.geometric.L.map (modulePullbackUnitUnderlyingMap f M) ≫
        modulePullbackUnitUnderlyingMap g ((modulePullback R S f).obj M) := by
  intro U
  apply ((f.comp g).geometric.adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, ← modulePullbackUnitOnTypes_geometricMate,
    ← modulePullbackMateOnTypes_unit]
  have h : modulePullbackMateOnTypes (f.comp g) M _ ((modulePullbackCompIso f g).hom.app M) =
      modulePullbackUnitOnTypes f M ≫
        f.geometric.R.map (modulePullbackUnitOnTypes g ((modulePullback R S f).obj M)) := by
    ext V m
    exact modulePullbackCompIso_mate_section f g M V.unop m
  rw [h, modulePullbackUnitOnTypes_geometricMate, modulePullbackUnitOnTypes_geometricMate]
  change _ = ((f.geometric.adj.comp g.geometric.adj).homEquiv _ _)
    (g.geometric.L.map (modulePullbackUnitUnderlyingMap f M) ≫
      modulePullbackUnitUnderlyingMap g ((modulePullback R S f).obj M))
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right]

/-- Scalar extension is compatible with the inverse-image comparison of
an invertible cell of ringed topoi. -/
theorem modulePullbackTwoIso_underlyingUnit {f₁ f₂ : RingedToposMorphism R S}
    (e : RingedToposMorphism.Iso f₁ f₂) (M : SheafOfModules.{u+1} (ringCatSheaf R)) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})
    let W := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{u+1})
    modulePullbackUnitUnderlyingMap f₁ M ≫ W.map ((modulePullbackTwoIso e).hom.app M) =
      e.toGeometricIso.alpha.hom.app (U.obj M) ≫ modulePullbackUnitUnderlyingMap f₂ M := by
  intro U W
  apply (f₁.geometric.adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, ← modulePullbackUnitOnTypes_geometricMate,
    ← modulePullbackMateOnTypes_unit, ← Adjunction.homEquiv_conjugateEquiv,
    ← modulePullbackUnitOnTypes_geometricMate]
  ext Q x
  let V := Q.unop
  let m : M.val.obj (op V) := x
  let F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{u + 1})).obj ((modulePullback R S f₂).obj M)
  let y : (f₁.geometric.R.obj F).obj.obj (op V) :=
    (modulePullbackMateOnTypes f₁ M _ ((modulePullbackTwoIso e).hom.app M)).hom.app (op V) m
  have hy1 : y = (((moduleDirectImage f₁).map ((modulePullbackTwoIso e).hom.app M)).val.app
      (op V)).hom ((((modulePullbackDirectImageAdjunction R S f₁).unit.app M).val.app
        (op V)).hom m) := by
    refine (modulePullbackMateOnTypes_section f₁ M _ _ (op V) m).trans ?_
    rw [modulePullbackUnitOnTypes_section]
    exact (CategoryTheory.Sheaf.moduleDirectImage_map_app f₁ _ (op V) _).symm
  have h := congrArg (fun φ => (φ.val.app (op V)).hom m) (modulePullbackTwoIso_unit_pub e M)
  have h' : (((moduleDirectImageTwoIso e).inv.app ((modulePullback R S f₂).obj M)).val.app
        (op V)).hom ((((moduleDirectImage f₁).map ((modulePullbackTwoIso e).hom.app M)).val.app
          (op V)).hom ((((modulePullbackDirectImageAdjunction R S f₁).unit.app M).val.app
            (op V)).hom m)) =
      (((modulePullbackDirectImageAdjunction R S f₂).unit.app M).val.app (op V)).hom m := h
  rw [← hy1, sheafMod_directImageTwoIso_inv_app_pub] at h'
  have hu : (e.toGeometricIso.beta.hom.app F).hom.app (op V) y =
      (modulePullbackUnitOnTypes f₂ M).hom.app (op V) m :=
    h'.trans (modulePullbackUnitOnTypes_section f₂ M V m).symm
  have hy : ((conjugateEquiv f₂.geometric.adj f₁.geometric.adj
        e.toGeometricIso.alpha.hom).app F).hom.app (op V)
        ((modulePullbackUnitOnTypes f₂ M).hom.app (op V) m) = y := by
    rw [← hu]
    exact ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
        (geometricIso_beta_conjugate e.toGeometricIso F)) (op V)) y
  exact hy.symm

end Modules
end HodgeAtoms.Stack
