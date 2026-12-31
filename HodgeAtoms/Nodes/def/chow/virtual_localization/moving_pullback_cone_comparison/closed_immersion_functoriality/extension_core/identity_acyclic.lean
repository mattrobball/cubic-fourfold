module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.cotangent_comparison_iso
import StacksFrontier.Homology.DerivedCategory.IsZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.same_site_cotangent_vanishing
import StacksFrontier.Cotangent.SheavesOfRings.SectionwiseSheafification
import StacksFrontier.Cotangent.SelfDerivedTensorVanishing
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.FlatHomologyComparison
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuasiIso
public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {B C : Sheaf J CommRingCat.{w}}
  (β : B ⟶ C)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))]

open CategoryTheory.Limits Opposite
open Stacks.CategoryTheory.Sheaf
open Stacks.ExactHomology

set_option backward.isDefEq.respectTransparency false in
/-- The termwise pullback of the identity cotangent complex is acyclic. -/
theorem coneSpecialization_identityAcyclic :
    let g := ringedToposMorphismOfRingMap β
    let F := modulePullback B C g
    letI : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B C g).choose
    IsZero (DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (cotangentCochainComplexOfSheafMap (𝟙 B)))) := by
  intro g F
  have hi := isIso_pullbackCochainComparison_cotangent (𝟙 B) g
  refine IsZero.of_iso ?_ (asIso ((ringedToposPullbackCochainComparison B C g).app
    (cotangentCochainComplexOfSheafMap (𝟙 B)))).symm
  refine isZero_ringedToposTotalLeftPullback_obj B C g ?_
  rw [Stacks.DerivedCategory.isZero_iff_forall_isZero_homology]
  intro n
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctorFactors _ n).app _)
  apply isZero_homology_cotangentCochainComplexOfSheafMap_of_stacks (𝟙 B) n
  have := hasSheafifyAddCommGrpCat.{w,w,w} J
  have := wEqualsLocallyBijectiveAddCommGrpCat.{w,w,w} J
  let K := sectionwiseCotangentPresheafComplex.{w,w,w} J (𝟙 B)
  have hK : IsZero (K.homology n) := by
    rw [IsZero.iff_id_eq_zero]
    ext U : 2
    let ev := (evaluation Dᵒᵖ AddCommGrpCat.{w}).obj U
    have hU : IsZero (ev.obj (K.homology n)) := by
      refine IsZero.of_iso ?_ (mapHomologicalComplexHomologyIso ev K n).symm
      change IsZero (((sectionwiseCotangentComplex J (𝟙 B)).obj U).homology n)
      rw [sectionwiseCotangentComplex_obj]
      let R := B.obj.obj U
      let G := forget₂ (ModuleCat.{w} (CommAlgCat.of R R)) AddCommGrpCat.{w}
      let L := Stacks.CommAlgCat.cotangentComplex R (CommAlgCat.of R R)
      let := HasDerivedCategory.standard (ModuleCat.{w} (CommAlgCat.of R R))
      have hL := Stacks.CommAlgCat.isZero_cotangentComplex_self R
      refine IsZero.of_iso ?_ (mapHomologicalComplexHomologyIso G L n)
      refine G.map_isZero ?_
      exact ((DerivedCategory.homologyFunctor _ n).map_isZero hL).of_iso
        ((DerivedCategory.homologyFunctorFactors _ n).app L).symm
    exact hU.eq_of_src _ _
  let sh := presheafToSheaf J AddCommGrpCat.{w}
  have hab : IsZero ((cotangentComplexAb.{w,w,w} J (𝟙 B)).homology n) :=
    ((sh.map_isZero hK).of_iso (mapHomologicalComplexHomologyIso sh K n)).of_iso
      ((HomologicalComplex.homologyFunctor _ _ n).mapIso
        (sheafifiedSectionwiseCotangentComplexIso.{w,w,w} J (𝟙 B))).symm
  let T := SheafOfModules.toSheaf.{w} (Stacks.SheafOfModules.Tensor.ringSheaf.{w,w,w} B)
  have : T.PreservesHomology := Stacks.SheafOfModules.preservesHomology_toSheaf _
  have hT := hab.of_iso (mapHomologicalComplexHomologyIso T
    (cotangentComplex.{w,w,w} J (𝟙 B)) n).symm
  rw [IsZero.iff_id_eq_zero]
  apply T.map_injective
  exact hT.eq_of_src _ _

end HodgeAtoms.Stack
