module
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ringed_isos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreeRingedRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.simplicialDegreeProjectionCell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack
universe w u

theorem epi_inverseImage_of_square {C D C' D' : Type w}
    [Category.{w} C] [Category.{w} D] [Category.{w} C'] [Category.{w} D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (f : RingedToposMorphism R S)
    (f' : RingedToposMorphism R' S')
    (h : RingedToposMorphism R R')
    (g : RingedToposMorphism S S')
    (e : RingedToposMorphism.Iso (f.comp g) (h.comp f')) [IsIso h.structureMap]
    [IsIso g.structureMap] (hf : Sheaf.IsLocallySurjective f'.structureMap) :
    Epi (g.geometric.L.map ((sheafCompose K (forget CommRingCat.{w})).map f.structureMap)) := by
  let a := RingedToposMorphism.squareBaseRingMap f f' h g e
  have ha : IsIso a.1 := isIso_squareBaseRingMap_of_structureMap f f' h g e
  let U := sheafCompose K' (forget CommRingCat.{w})
  have he : Epi (U.map ((ringedInverseImage g.geometric).map f.structureMap) ≫ U.map g.structureMap) := by
    rw [← Functor.map_comp, a.2, Functor.map_comp]
    have : Epi (U.map f'.structureMap) := by unfold U; infer_instance
    exact epi_comp _ _
  have aux {X Y Z : Sheaf K' (Type w)} (l : X ⟶ Y) (r : Y ⟶ Z)
      [IsIso r] (h : Epi (l ≫ r)) : Epi l := by
    have ht := epi_comp (l ≫ r) (inv r)
    simpa using ht
  have he' : Epi (U.map ((ringedInverseImage g.geometric).map f.structureMap)) :=
    aux _ (U.map g.structureMap) he
  let i := RingedToposMorphism.underlyingInverseImageIdentification g.geometric
  have hn := i.hom.naturality f.structureMap
  dsimp only [Functor.comp_map] at hn
  have epiIso {X Y : Sheaf K' (Type w)} (e : X ≅ Y) : Epi e.hom := by
    constructor
    intro Z x y hxy
    simpa only [Iso.inv_hom_id_assoc] using congrArg (fun v => e.inv ≫ v) hxy
  have hi := epiIso (i.app ((ringedInverseImage f.geometric).obj R))
  have hr := @epi_comp _ _ _ _ _ _ hi _ he'
  have heq := (congrArg Epi hn).mpr hr
  exact @aux _ _ _ _ _ (Iso.isIso_hom (i.app S)) heq

open SimplicialSpaceEtaleSite
theorem isLocallySurjective_structureMap_of_levelClosed
    {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (b : D ⟶ E)
    (hb : ∀ n, IsClosedImmersion (X := ofAlgSpace (D.obj n)) (Y := ofAlgSpace (E.obj n))
      (ofPresheafHom (b.app n).hom)) :
    Sheaf.IsLocallySurjective (ringedToposMorphism b (pullbackFunctor_isSiteMorphism b)).structureMap := by
  let f := ringedToposMorphism b (pullbackFunctor_isSiteMorphism b)
  let U := sheafCompose (topology D) (forget CommRingCat.{u+1})
  have h : Epi (U.map f.structureMap) := by
    constructor
    intro Z x y he
    apply degreeRestriction_jointly_faithful D
    intro n
    let p := simplicialDegreeRingedRestriction D n
    let q := simplicialDegreeRingedRestriction E n
    have hp := simplicialDegreeRingedRestriction_isRestriction D n
    have hq := simplicialDegreeRingedRestriction_isRestriction E n
    obtain ⟨e⟩ := simplicialDegreeProjectionCell b n p q hp hq
    have hp' : IsIso p.structureMap := hp.structureMap_isIso
    have hq' : IsIso q.structureMap := hq.structureMap_isIso
    have hl := HodgeAtoms.isLocallySurjective_structureMap_of_isClosedImmersion
      (algebraicSpace_isDeligneMumford (E.obj n)) (algebraicSpace_isDeligneMumford (D.obj n)) (hb n)
    have ht := epi_inverseImage_of_square f _ q p e hl
    have ht' : Epi ((degreeRestriction D n).map (U.map f.structureMap)) := by
      unfold p at ht
      rw [simplicialDegreeRingedRestriction_eq] at ht
      exact ht
    apply (cancel_epi ((degreeRestriction D n).map (U.map f.structureMap))).mp
    rw [← Functor.map_comp, ← Functor.map_comp, he]
  exact (Presheaf.isLocallySurjective_iff_whisker_forget _ f.structureMap.hom).2
    ((Sheaf.isLocallySurjective_iff_epi (U.map f.structureMap)).2 h)

end HodgeAtoms.Stack
