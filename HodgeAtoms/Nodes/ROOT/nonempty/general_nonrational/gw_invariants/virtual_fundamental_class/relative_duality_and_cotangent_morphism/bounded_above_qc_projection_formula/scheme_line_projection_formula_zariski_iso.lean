module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.canonical_projection_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import StacksFrontier.AlgebraicGeometry.Modules.DerivedMonoidal
public import StacksFrontier.Homology.DerivedCategory.LocallySmall
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_tensor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_tensor_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.mate_isomorphism_under_equivalence_square
import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.ProjectionFormulaMonoidal
import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.ProjectionFormulaQuasiCoherent
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
import TauCeti.Algebra.Homology.DerivedCategory.Equivalence

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped CategoryTheory.Prod

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- Modules on the lifted Zariski site with quasi-coherent cohomology give modules on the
universe-lifted scheme with quasi-coherent cohomology. -/
theorem isQuasicoherent_homology_schemeULiftModuleEquiv (T : Scheme.{u})
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1))]
    (E : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)))
    (hE : ∀ i, SheafOfModules.isQuasicoherent
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
      ((DerivedCategory.homologyFunctor _ i).obj E)) (i : ℤ) :
    ((DerivedCategory.homologyFunctor (schemeULift T).Modules i).obj
      ((schemeULiftModuleEquiv T).functor.mapDerivedCategory.obj E)).IsQuasicoherent := by
  have h := (isQuasicoherent_schemeULiftModuleEquiv_iff T _).1 (hE i)
  exact (SheafOfModules.isQuasicoherent (schemeULift T).ringCatSheaf).prop_of_iso
    ((Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso
      (schemeULiftModuleEquiv T).functor i).app E).symm h

private theorem isEquivalence_schemeULiftModuleEquiv_mapDerivedCategory (T : Scheme.{u})
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1))] :
    (schemeULiftModuleEquiv T).functor.mapDerivedCategory.IsEquivalence := by
  rw [← CategoryTheory.Equivalence.mapDerivedCategory_functor]
  infer_instance

/-- On the lifted Zariski sites of a proper morphism of schemes, the canonical
projection morphism is an isomorphism at quasi-coherent complexes. -/
theorem zariskiCanonicalProjectionIsIso {X S : Scheme.{u}} (f : X ⟶ S)
    [CompactSpace X] [CompactSpace S] [QuasiSeparatedSpace X] [QuasiSeparatedSpace S]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))]
    [(CategoryTheory.Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive]
    (E : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)))
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)))
    (hE : ∀ i, SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
      ((DerivedCategory.homologyFunctor _ i).obj E))
    (hK : ∀ i, SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
      ((DerivedCategory.homologyFunctor _ i).obj K)) :
    IsIso ((CategoryTheory.Sheaf.canonicalProjectionMorphism (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).val E K) := by
  obtain ⟨LS⟩ := nonempty_schemeULift_liftDescription S
  obtain ⟨LX⟩ := nonempty_schemeULift_liftDescription X
  have : CompactSpace (schemeULift S) := LS.pt.symm.compactSpace
  have : CompactSpace (schemeULift X) := LX.pt.symm.compactSpace
  have : QuasiSeparatedSpace (schemeULift S) := LS.pt.isOpenEmbedding.quasiSeparatedSpace
  have : QuasiSeparatedSpace (schemeULift X) := LX.pt.isOpenEmbedding.quasiSeparatedSpace
  have : QuasiCompact (schemeULiftMap f) := inferInstance
  have : QuasiSeparated (schemeULiftMap f) := inferInstance
  let _ : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Monoidal :=
    (CategoryTheory.Sheaf.pullback_symmetric_monoidal (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).toMonoidal
  let _ := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift S)
  let _ := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift X)
  let L := CategoryTheory.Sheaf.ringedToposTotalLeftPullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
  let R := unboundedTotalDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
  let a : L ⊣ R :=
    (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).derivedAdj
  let adj := Stacks.Duality.derivedAdjunction (schemeULiftMap f)
  let iS := (schemeULiftModuleEquiv S).functor.mapDerivedCategory
  let iX := (schemeULiftModuleEquiv X).functor.mapDerivedCategory
  have hiS : iS.IsEquivalence := isEquivalence_schemeULiftModuleEquiv_mapDerivedCategory S
  have hiX : iX.IsEquivalence := isEquivalence_schemeULiftModuleEquiv_mapDerivedCategory X
  let eS := iS.asEquivalence
  let eX := iX.asEquivalence
  let c : iS ⋙ Stacks.Duality.derivedPullback (schemeULiftMap f) ≅ L ⋙ iX :=
    zariskiULiftPullbackIso f
  let b : R ⋙ iS ⟶ iX ⋙ Stacks.Duality.derivedPushforward (schemeULiftMap f) :=
    mateEquiv a adj c.hom
  have hb : ∀ Y, IsIso (b.app Y) := fun Y =>
    mate_isIso_of_equivalence_square (G := iS) (H := iX) a adj eS.toAdjunction eX.toAdjunction
      (fun _ => inferInstanceAs (IsIso (eS.unit.app _)))
      (fun _ => inferInstanceAs (IsIso (eS.counit.app _)))
      (fun _ => inferInstanceAs (IsIso (eX.unit.app _)))
      (fun _ => inferInstanceAs (IsIso (eX.counit.app _))) c.symm Y
  have : IsIso b := NatIso.isIso_of_isIso_app _
  let d : iX ⋙ Stacks.Duality.derivedPushforward (schemeULiftMap f) ≅ R ⋙ iS := (asIso b).symm
  have hc : ∀ Y, c.hom.app (R.obj Y) ≫ iX.map (a.counit.app Y) =
      (Stacks.Duality.derivedPullback (schemeULiftMap f)).map (d.inv.app Y) ≫
        adj.counit.app (iX.obj Y) := fun Y =>
    (mateEquiv_counit a adj c.hom Y).symm
  have key := (Stacks.CategoryTheory.isIso_map_adjunctionTensorMap_iff_of_counit_comm
    (iC := iS) (iD := iX) a adj c d (zariskiULiftTensorIso S) (zariskiULiftTensorIso X)
    (CategoryTheory.Functor.Monoidal.μNatIso L).inv
    (Stacks.Duality.ProjectionFormulaMonoidal.tensorComparison (schemeULiftMap f)) hc
    (fun P Q => zariskiULiftPullbackIso_tensor f P Q) E K).2 ?_
  · have : IsIso (Stacks.CategoryTheory.adjunctionTensorMap a (tensor _) (tensor _)
        (CategoryTheory.Functor.Monoidal.μNatIso L).inv E K) :=
      isIso_of_reflects_iso _ iS
    have h := (CategoryTheory.Sheaf.canonicalProjectionMorphism (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).property.1
    rw [h]
    exact this
  · exact (Stacks.Duality.ProjectionFormulaMonoidal.isIso_projectionFormulaMap_iff
      (schemeULiftMap f)
      (Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs (schemeULiftMap f))
      ⟨iX.obj E, isQuasicoherent_homology_schemeULiftModuleEquiv X E hE⟩
      ⟨iS.obj K, isQuasicoherent_homology_schemeULiftModuleEquiv S K hK⟩).1 inferInstance

end HodgeAtoms.SchemeEtaleZariski

end
