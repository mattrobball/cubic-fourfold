module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.from_triangles
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.truncation.normalized
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

seal structureSheafCommRing inducedEtaleRingedToposMorphism in
/-- The cotangent presentation of a closed immersion maps to its conormal
module in degree minus one via the normalized conormal truncation. -/
theorem coneSpecialization_conormalMap {W M : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hM : IsDeligneMumford M)
    (w : StackInGroupoids.Hom W M) (closed : HodgeAtoms.Stack.IsClosedImmersion w)
    (I : RelativeDmCotangentPresentation w) :
    let α := (inducedEtaleRingedToposMorphism w hM hW).structureMap
    let S := DerivedCategory.singleFunctor (DifferentialStackModules W) (-1)
    ∃ (b₀ : I.cotangentObject hW hM.isAlgebraicStack ⟶ S.obj (dmConormalModule w hM hW))
      (e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{1} α)) ≅
        ((DerivedCategory.singleFunctor (DifferentialStackModules W) 0).obj
          (cotangentKernelInQuotientRing.{1} α))⟦(1 : ℤ)⟧),
      IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules W) (-1)).map b₀) ∧
      isCotangentConormalTruncation α e ∧
      b₀ ≫ S.map (eqToHom (dmConormalModule_def w hM hW)) =
        (dmCotangentPresentationIso hW hM w I).inv ≫
          eqToHom (dmEtaleCotangentComplex_eq w hW hM) ≫ conormalTruncationMap e := by
  intro α S
  obtain ⟨e, he⟩ := cotangentConormalTruncation_of_surj α
    (isLocallySurjective_structureMap_of_isClosedImmersion hM hW closed)
  let H := DerivedCategory.homologyFunctor (DifferentialStackModules W) (-1)
  let a := dmCotangentPresentationIso hW hM w I
  let d := eqToIso (dmEtaleCotangentComplex_eq w hW hM)
  let c := S.mapIso (eqToIso (dmConormalModule_def w hM hW))
  let u := a.inv ≫ d.hom ≫ conormalTruncationMap e
  refine ⟨u ≫ c.inv,e,?_,he, by change (u ≫ c.inv) ≫ c.hom = u; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  have ht : IsIso (H.map (conormalTruncationMap e)) := by
    have hi : IsIso (H.map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{1} α)))) :=
      DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app _ le_rfl
    rw [conormalTruncationMap_def, Functor.map_comp, Functor.map_comp]
    infer_instance
  change IsIso (H.map (u ≫ c.inv))
  dsimp only [u]
  simp only [Functor.map_comp]
  infer_instance

end HodgeAtoms
