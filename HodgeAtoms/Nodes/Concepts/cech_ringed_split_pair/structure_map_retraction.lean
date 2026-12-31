module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedSquare_of_transpose_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialRingedComp_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialRingedToposMorphism_underlying_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification.api
import Mathlib.CategoryTheory.Sites.Continuous
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.PseudonaturalityClosure
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.RightAdjointComparison
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism

/-!
# The structure sheaf map of a retraction
-/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

open SimplicialSpaceEtaleSite (pullbackFunctor topology pullbackObj)

/-- For `d ≫ p = 𝟙`, the structure sheaf map of `d ≫ p` is restriction along the projections from the
base change of an étale object along `d ≫ p` to the object. -/
@[blueprint "simplicial_structure_sheaf_map_retraction"]
theorem simplicialStructureSheafMap_retraction {W U : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (p : W ⟶ U) (d : U ⟶ W)
    (hd : d ≫ p = 𝟙 U) :
    ∃ θ : ∀ E : SimplicialSpaceEtaleSite U, pullbackObj (d ≫ p) E ⟶ E,
      (∀ E, (θ E).hom.left.hom =
        pullback.snd ((d ≫ p).app E.obj.right).hom E.obj.hom.hom ∧
        (θ E).hom.right = 𝟙 E.obj.right) ∧
      (∀ {E F : SimplicialSpaceEtaleSite U} (s : E ⟶ F),
        (pullbackFunctor (d ≫ p)).map s ≫ θ F = θ E ≫ s) ∧
      ∀ (E : SimplicialSpaceEtaleSite U)
        (x : (SimplicialSpaceEtaleSite.structureSheaf U).obj.obj (op E)),
        (ConcreteCategory.hom ((simplicialStructureSheafMap (d ≫ p)).hom.app (op E))) x =
          (SimplicialSpaceEtaleSite.structureSheaf U).obj.map (θ E).op x := by
  have hba : ∀ n, (d.app n).hom ≫ (p.app n).hom = 𝟙 ((U.obj n).obj) := by
    intro n
    have h := congrArg (fun f => (f.app n).hom) hd
    simpa using h
  let θ : ∀ E : SimplicialSpaceEtaleSite U, pullbackObj (d ≫ p) E ⟶ E := fun E =>
    ObjectProperty.homMk {
      left := ObjectProperty.homMk
        (pullback.snd ((d ≫ p).app E.obj.right).hom E.obj.hom.hom)
      right := 𝟙 E.obj.right
      w := by
        apply ObjectProperty.hom_ext
        show pullback.snd ((d ≫ p).app E.obj.right).hom E.obj.hom.hom ≫ E.obj.hom.hom =
          pullback.fst ((d ≫ p).app E.obj.right).hom E.obj.hom.hom ≫
            (U.map (𝟙 E.obj.right)).hom
        have h1 : ((d ≫ p).app E.obj.right).hom = 𝟙 ((U.obj E.obj.right).obj) :=
          hba E.obj.right
        rw [← pullback.condition, h1]
        simp
    }
  have hθ : ∀ E, (θ E).hom.left.hom =
      pullback.snd ((d ≫ p).app E.obj.right).hom E.obj.hom.hom ∧
      (θ E).hom.right = 𝟙 E.obj.right := fun E => ⟨rfl, rfl⟩
  have hθnat : ∀ {E F : SimplicialSpaceEtaleSite U} (s : E ⟶ F),
      (pullbackFunctor (d ≫ p)).map s ≫ θ F = θ E ≫ s := by
    intro E F s
    apply ObjectProperty.hom_ext
    apply CommaMorphism.ext
    · apply ObjectProperty.hom_ext
      change pullback.map ((d ≫ p).app E.obj.right).hom E.obj.hom.hom
          ((d ≫ p).app F.obj.right).hom F.obj.hom.hom
          (U.map s.hom.right).hom s.hom.left.hom (U.map s.hom.right).hom
          (by
            have h := congrArg (fun f => f.hom) ((d ≫ p).naturality s.hom.right)
            exact h.symm)
          (by
            have h := congrArg (fun f => InducedCategory.Hom.hom f) s.hom.w
            simpa using h.symm) ≫
          pullback.snd ((d ≫ p).app F.obj.right).hom F.obj.hom.hom =
        pullback.snd ((d ≫ p).app E.obj.right).hom E.obj.hom.hom ≫ s.hom.left.hom
      exact Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _
    · show s.hom.right ≫ (θ F).hom.right = (θ E).hom.right ≫ s.hom.right
      rw [hθ F |>.2, hθ E |>.2]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine ⟨θ, hθ, hθnat, ?_⟩
  intro E x
  letI := (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (d ≫ p)).1
  letI := (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (d ≫ p)).2
  let T : Sheaf (topology U) CommRingCat.{u + 1} :=
    ((pullbackFunctor (d ≫ p)).sheafPushforwardContinuous CommRingCat.{u + 1}
      (topology U) (topology U)).obj (SimplicialSpaceEtaleSite.structureSheaf U)
  let ρ : SimplicialSpaceEtaleSite.structureSheaf U ⟶ T :=
    ⟨{ app := fun V => (SimplicialSpaceEtaleSite.structureSheaf U).obj.map (θ V.unop).op,
        naturality := by
          intro V V' φ
          show (SimplicialSpaceEtaleSite.structureSheaf U).obj.map φ ≫
              (SimplicialSpaceEtaleSite.structureSheaf U).obj.map (θ V'.unop).op =
            (SimplicialSpaceEtaleSite.structureSheaf U).obj.map (θ V.unop).op ≫
              (SimplicialSpaceEtaleSite.structureSheaf U).obj.map
                ((pullbackFunctor (d ≫ p)).map φ.unop).op
          have hθop : (θ V.unop).op ≫ ((pullbackFunctor (d ≫ p)).map φ.unop).op =
              φ ≫ (θ V'.unop).op := by
            have h := congrArg Opposite.op (hθnat φ.unop)
            change (θ V.unop).op ≫ ((pullbackFunctor (d ≫ p)).map φ.unop).op =
              φ ≫ (θ V'.unop).op at h
            exact h
          exact ((Functor.map_comp _ _ _).symm.trans
            (congrArg _ hθop.symm)).trans (Functor.map_comp _ _ _) }⟩
  let ψ : (SimplicialSpaceEtaleSite.structurePresheaf U ⋙
        HodgeAtoms.commRingUniverseLift.{0, u + 1}) ⟶ T.obj :=
    Functor.whiskerRight (SimplicialSpaceEtaleSite.structurePresheafMap (d ≫ p))
        HodgeAtoms.commRingUniverseLift.{0, u + 1} ≫
      Functor.whiskerLeft (pullbackFunctor (d ≫ p)).op
        (toSheafify (topology U)
          (SimplicialSpaceEtaleSite.structurePresheaf U ⋙
            HodgeAtoms.commRingUniverseLift.{0, u + 1}))
  have hstruct : simplicialStructureSheafMap (d ≫ p) =
      ((sheafificationAdjunction (topology U) CommRingCat.{u + 1}).homEquiv _ T).symm ψ := by
    rw [simplicialStructureSheafMap_def]
    have hsm : (Ringed (d ≫ p)).structureMap =
        ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          (Ringed (d ≫ p)).geometric).homEquiv _ _).symm
          ((((sheafificationAdjunction (topology U) CommRingCat.{u + 1}).homEquiv _ T).symm ψ) ≫
            (SimplicialSpaceEtaleSite.ringedDirectImageIsoGeneral (d ≫ p)
              (SimplicialSpaceEtaleSite.structureSheaf U)).1.hom) := rfl
    rw [hsm]
    simp only [SimplicialSpaceEtaleSite.structureSheaf]
    set e := ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
            (Ringed (d ≫ p)).geometric).homEquiv
          ((presheafToSheaf (topology U) CommRingCat.{u + 1}).obj
            (SimplicialSpaceEtaleSite.structurePresheaf U ⋙
              HodgeAtoms.commRingUniverseLift.{0, u + 1}))
          ((presheafToSheaf (topology U) CommRingCat.{u + 1}).obj
            (SimplicialSpaceEtaleSite.structurePresheaf U ⋙
              HodgeAtoms.commRingUniverseLift.{0, u + 1}))) with he
    have h1 := Equiv.apply_symm_apply e
      ((((sheafificationAdjunction (topology U) CommRingCat.{u + 1}).homEquiv _ T).symm ψ) ≫
        (SimplicialSpaceEtaleSite.ringedDirectImageIsoGeneral (d ≫ p)
          ((presheafToSheaf (topology U) CommRingCat.{u + 1}).obj
            (SimplicialSpaceEtaleSite.structurePresheaf U ⋙
              HodgeAtoms.commRingUniverseLift.{0, u + 1}))).1.hom)
    exact (congrArg (· ≫ (SimplicialSpaceEtaleSite.ringedDirectImageIsoGeneral (d ≫ p)
        ((presheafToSheaf (topology U) CommRingCat.{u + 1}).obj
          (SimplicialSpaceEtaleSite.structurePresheaf U ⋙
            HodgeAtoms.commRingUniverseLift.{0, u + 1}))).1.inv) h1).trans
      ((Category.assoc _ _ _).trans ((congrArg _ (Iso.hom_inv_id _)).trans
        (Category.comp_id _)))
  have hρ : (sheafificationAdjunction (topology U) CommRingCat.{u + 1}).homEquiv _ _ ρ = ψ := by
    show (sheafificationAdjunction (topology U) CommRingCat.{u + 1}).unit.app _ ≫
        (sheafToPresheaf (topology U) CommRingCat.{u + 1}).map ρ = ψ
    refine NatTrans.ext (funext fun V => ?_)
    have hmap : (SimplicialSpaceEtaleSite.structurePresheafMap (d ≫ p)).app V =
        (SimplicialSpaceEtaleSite.structurePresheaf U).map (θ V.unop).op := by
      rw [SimplicialSpaceEtaleSite.structurePresheafMap_app]
      rfl
    exact ((toSheafify (topology U)
      (SimplicialSpaceEtaleSite.structurePresheaf U ⋙
        HodgeAtoms.commRingUniverseLift.{0, u + 1})).naturality (θ V.unop).op).symm.trans
      (congrArg (fun m => HodgeAtoms.commRingUniverseLift.{0, u + 1}.map m ≫
        (toSheafify (topology U) (SimplicialSpaceEtaleSite.structurePresheaf U ⋙
          HodgeAtoms.commRingUniverseLift.{0, u + 1})).app
            (op (pullbackObj (d ≫ p) V.unop))) hmap.symm)
  have hmor : simplicialStructureSheafMap (d ≫ p) = ρ := by
    rw [hstruct]
    exact (Equiv.symm_apply_eq _).mpr hρ.symm
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hmor) (op E)) x

end HodgeAtoms.Stack
