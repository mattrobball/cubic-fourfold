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

set_option backward.isDefEq.respectTransparency false in
/-- The cotangent map of a square of ringed topoi whose base comparison is an
isomorphism equals, up to the pullback cochain comparison and the transfer
isomorphisms, the first arrow of the tower triangle on the target site. -/
theorem ringedToposCotangentMap_eq_tower_of_isoBase
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A') [IsIso a]
    (t : A' ⟶ (ringedInverseImage g.geometric).obj B)
    (ht : (ringedInverseImage g.geometric).map φ ≫ 𝟙 _ = a ≫ t)
    {φ' : A' ⟶ B'}
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    (heφ' : φ' = t ≫ g.structureMap)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))] :
    let _ : (modulePullback B B' g).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso B B' g).choose
    ∃ (j : ((modulePullback B B' g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (cotangentCochainComplexOfSheafMap.{w} φ) ≅
        baseChangedCotangentComplex.{w, w, w} K t g.structureMap)
      (v : cotangentCochainComplexOfSheafMap.{w} (t ≫ g.structureMap) ≅
        cotangentComplex.{w, w, w} K (t ≫ g.structureMap)),
      ringedToposCotangentMap φ φ' g a comm =
        ((ringedToposPullbackCochainComparison B B' g).app
            (cotangentCochainComplexOfSheafMap.{w} φ) ≫
          DerivedCategory.Q.map j.hom) ≫
          DerivedCategory.Q.map (towerCotangentBaseChange.{w, w, w} K t g.structureMap) ≫
          DerivedCategory.Q.map v.inv ≫
          DerivedCategory.Q.map (eqToHom (congrArg cotangentCochainComplexOfSheafMap heφ'.symm)) := by
  subst heφ'
  obtain ⟨j, v, hv⟩ := affineObstruction_transfer_triangle φ g a t ht
  refine ⟨j, v, ?_⟩
  simp only [eqToHom_refl, DerivedCategory.Q.map_id, Category.comp_id]
  let Q := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf B'))
  let k := (ringedToposPullbackCochainComparison B B' g).app
    (cotangentCochainComplexOfSheafMap.{w} φ)
  rw [ringedToposCotangentMap_eq_transferMap]
  change k ≫ Q.map _ =
    (k ≫ Q.map j.hom) ≫
      Q.map (towerCotangentBaseChange.{w, w, w} K t g.structureMap) ≫
      Q.map v.inv
  have hh : Q.map (cotangentTransferComplexMap φ (t ≫ g.structureMap) g a comm) ≫
      Q.map v.hom =
      Q.map j.hom ≫
        Q.map (towerCotangentBaseChange.{w, w, w} K t g.structureMap) := by
    rw [← Q.map_comp, ← Q.map_comp]
    exact congrArg Q.map hv
  apply (cancel_mono (Q.map v.hom)).mp
  simp only [Category.assoc, hh, ← Q.map_comp v.inv, Iso.inv_hom_id, Q.map_id,
    Category.comp_id]

end HodgeAtoms
