module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import StacksFrontier.Cotangent.SheavesOfRings.FundamentalTriangle
public import StacksFrontier.Cotangent.SheavesOfRings.CotangentComplex
public import StacksFrontier.CategoryTheory.Sites.Modules.ConormalSequence.Sheaf
import StacksFrontier.CategoryTheory.Sites.Modules.ConormalIdealRestriction
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExtendScalarsRestrictTensor
import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonArrow
import StacksFrontier.CategoryTheory.Sites.Modules.FreeAlgebraConormalDescent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.is_dm_conormal_differential.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivation_transpose
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.presentation_descent
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.derivation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.dm_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_differential_nat_on_classes
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.cotangent_epi_neg_one.tower

public section

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Stacks.CategoryTheory.Sheaf Stacks.Sites.Conormal
open PresheafOfModulesOfCommRing
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
universe w

attribute [local instance] smallEtaleHasDerivedCategory

/-- A functor sends `g` to an epimorphism if it does so after composing with isomorphisms. -/
private theorem epi_map_of_iso_comp {A B : Type*} [Category A] [Category B] (G : A ⥤ B)
    {P P' Q Q' : A} (e : P' ≅ P) (g : P ⟶ Q) (k : Q' ≅ Q)
    (h : Epi (G.map (e.hom ≫ g ≫ k.inv))) : Epi (G.map g) := by
  have hg : G.map g = G.map e.inv ≫ G.map (e.hom ≫ g ≫ k.inv) ≫ G.map k.hom := by
    simp only [← G.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [hg]
  exact epi_comp' inferInstance (epi_comp' h inferInstance)

set_option backward.isDefEq.respectTransparency false in
/-- Over a fixed base scheme `S`, the map of cotangent complexes `i^* L_{X/S} ⟶ L_{F/S}` is, up to
isomorphisms, the first map of the cotangent triangle of `O_S ⟶ i⁻¹O_X ⟶ O_F` on the étale site
of `F`; so it is onto in degree `-1` as soon as that map is. -/
theorem relativeDmCotangentDescent_epi_neg_one_of_tower {S : Scheme.{u}} (X F : StackOver S)
    (hX : IsDeligneMumford X.X) (hF : IsDeligneMumford F.X) (i : StackInGroupoids.Hom F.X X.X)
    (hS : IsDeligneMumford (schemeStack S))
    (cell : (i ≫ X.toBase : F.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      F.toBase ≫ 𝟙 (schemeStack S).toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation X.toBase) (C : RelativeDmCotangentPresentation F.toBase) :
    let g1 := inducedEtaleRingedToposMorphism X.toBase hS hX
    let η := inducedEtaleRingedToposMorphism i hX hF
    let : HasDerivedCategory.{u + 1} (targetModules.{u + 1, u + 1, u + 1}
      (etaleTopology F.X.toSchPseudofunctor) (structureSheafCommRing F.X.toSchPseudofunctor)) :=
      smallEtaleHasDerivedCategory F.X
    ∃ (R' : Sheaf (etaleTopology F.X.toSchPseudofunctor) CommRingCat.{u + 1})
      (a : (ringedInverseImage η.geometric).obj ((ringedInverseImage g1.geometric).obj
        (structureSheafCommRing (schemeStack S).toSchPseudofunctor)) ⟶ R') (_ : IsIso a)
      (t : R' ⟶ (ringedInverseImage η.geometric).obj
        (structureSheafCommRing X.X.toSchPseudofunctor)),
      (ringedInverseImage η.geometric).map g1.structureMap = a ≫ t ∧
      (Epi ((DerivedCategory.homologyFunctor _ (-1)).map (DerivedCategory.Q.map
          (towerCotangentBaseChange.{u + 1, u + 1, u + 1}
            (etaleTopology F.X.toSchPseudofunctor) t η.structureMap))) →
        Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules F.X) (-1)).map
          (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hS.isAlgebraicStack
            X.toBase F.toBase i (𝟙 (schemeStack S).toSchPseudofunctor) cell A C).val)) := by
  let g1 := inducedEtaleRingedToposMorphism X.toBase hS hX
  let g2 := inducedEtaleRingedToposMorphism F.toBase hS hF
  let η := inducedEtaleRingedToposMorphism i hX hF
  let ηB := inducedEtaleRingedToposMorphism (𝟙 (schemeStack S).toSchPseudofunctor) hS hS
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))) :=
    smallEtaleHasDerivedCategory X.X
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing F.X.toSchPseudofunctor))) :=
    smallEtaleHasDerivedCategory F.X
  let δtop : RingedToposMorphism.Iso (g1.comp η) (ηB.comp g2) :=
    (ringedToposIsoSymm (etaleRingedToposCompositionIso X.toBase i hS hX hF)).trans
      ((etaleRingedToposTwoCellIso hS hF cell).trans
        (etaleRingedToposCompositionIso (𝟙 (schemeStack S).toSchPseudofunctor) F.toBase hS hS hF))
  have hpres := dmCotangentPresentationIso_descent hX hS hF hS cell A C
  let a := RingedToposMorphism.squareBaseRingMap g1 g2 ηB η δtop
  have hηB : IsIso ηB.structureMap :=
    affineObstruction_identity_structure ηB (etaleRingedToposIdentityIso (schemeStack S) hS)
  let := hηB
  have ha : IsIso a.val := affineObstruction_atlas_base_iso g1 g2 ηB η δtop
  let := ha
  let t := inv a.1 ≫ (ringedInverseImage η.geometric).map g1.structureMap
  have ht : (ringedInverseImage η.geometric).map g1.structureMap ≫ 𝟙 _ = a.1 ≫ t := by
    simp only [t, Category.comp_id, IsIso.hom_inv_id_assoc]
  have he : g2.structureMap = t ≫ η.structureMap := by
    simp only [t, Category.assoc, a.2, IsIso.inv_hom_id_assoc]
  obtain ⟨j, v, hm⟩ := ringedToposCotangentMap_eq_tower_of_isoBase
    g1.structureMap η a.1 t ht a.2 he
  have hk : IsIso ((ringedToposPullbackCochainComparison _ _ η).app
      (cotangentCochainComplexOfSheafMap.{u + 1} g1.structureMap)) :=
    isIso_pullbackCochainComparison_cotangent g1.structureMap η
  let := hk
  have key := hpres.trans ((ringedToposCotangentBaseChange_def g1 g2 ηB η δtop).trans hm)
  refine ⟨_, a.1, ha, t, (Category.comp_id _).symm.trans ht, fun htower => ?_⟩
  have hepi : Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules F.X) (-1)).map
      ((dmStackDerivedPullback i hX hF).map (dmCotangentPresentationIso hX hS X.toBase A).hom ≫
        (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hS.isAlgebraicStack
          X.toBase F.toBase i (𝟙 (schemeStack S).toSchPseudofunctor) cell A C).val ≫
        (dmCotangentPresentationIso hF hS F.toBase C).inv)) := by
    rw [key]
    simp only [Functor.map_comp]
    have htower' : Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules F.X) (-1)).map
        (DerivedCategory.Q.map (towerCotangentBaseChange.{u + 1, u + 1, u + 1}
          (etaleTopology F.X.toSchPseudofunctor) t η.structureMap))) := htower
    exact epi_comp' (epi_comp' inferInstance inferInstance)
      (epi_comp' htower' (epi_comp' inferInstance inferInstance))
  exact epi_map_of_iso_comp (DerivedCategory.homologyFunctor (DifferentialStackModules F.X) (-1))
    ((dmStackDerivedPullback i hX hF).mapIso (dmCotangentPresentationIso hX hS X.toBase A)) _
    (dmCotangentPresentationIso hF hS F.toBase C) hepi

end HodgeAtoms
