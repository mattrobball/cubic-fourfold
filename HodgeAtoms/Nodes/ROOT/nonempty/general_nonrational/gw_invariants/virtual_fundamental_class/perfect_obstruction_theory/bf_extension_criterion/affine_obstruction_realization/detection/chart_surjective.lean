module

import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.CohomologyOfModules
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.OlssonLaszloSituation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_qcoherent_locality
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_h1_vanish
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.ModuleCohomologyOverObjectVanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_lift

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Abelian Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

local notation "SmallRing" X:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

theorem affineObstruction_chart_surjective
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hW : IsAffineEtaleObject W)
    (F : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
    (hF : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X)) F)
    {B : Sheaf (etaleTopology X.toSchPseudofunctor) CommRingCat.{u+1}} {φ : B ⟶ SmallRing X}
    (E : Stacks.Deformation.AlgebraExtension.{u+1,u+1,u+1} φ F) :
    Function.Surjective (E.reduction.hom.app (op W)).hom := by
  let J := etaleTopology X.toSchPseudofunctor
  let _ : HasExt.{u+1} (Sheaf J AddCommGrpCat.{u+1}) :=
    Stacks.Cohomology.SiteModules.site_hasExt_addCommGrp.{u+1,u+1,u+1} (J := J)
  obtain ⟨A, hA, ⟨eSpace⟩⟩ :=
    (isAffineEtaleObject_iff (X := X.toSchPseudofunctor) W).mp hW
  let O := structureSheaf X.toSchPseudofunctor
  let R := ringCatSheaf (SmallRing X)
  let eRing : O ≅ R := (structureSheafComparison X).symm
  let M : SheafOfModules.{u + 1} O := (SheafOfModules.restrictScalars eRing.hom).obj F
  have hM : M.IsQuasicoherent := isQuasicoherent_restrictScalars_of_iso eRing hF
  have hOver : (M.over W).IsQuasicoherent := (etaleQCLocality X hX M).mp hM W
  have hSlice :=
    affineEtaleH1Vanish X.toSchPseudofunctor W M A hA eSpace hOver 1 (by decide)
  let Jw := (etaleTopology X.toSchPseudofunctor).over W
  have : HasExt (Sheaf Jw AddCommGrpCat.{u + 1}) := HasExt.standard _
  let G := ((SheafOfModules.toSheaf R).obj F).over W
  have hEq : (SheafOfModules.toSheaf (O.over W)).obj (M.over W) = G := rfl
  have hBig : Subsingleton (G.H 1) := by
    rw [← hEq]
    exact hSlice
  have := Stacks.Cohomology.LocalizedSite.preservesFiniteColimits_overPullback.{u+1,u+1,u+1} J W
  have := Stacks.Cohomology.LocalizedSite.preservesInjectiveObjects_overPullback.{u+1,u+1,u+1} J W
  apply affineObstruction_extension_lift E W
  apply (Stacks.Cohomology.OverObjectCohomology.subsingleton_H_over_iff_subsingleton_H'.{u+1}
      J W (Functor.sheafAdjunctionContinuous (Over.forget W) AddCommGrpCat.{u+1} (J.over W) J)
      ((SheafOfModules.toSheaf R).obj F) 1).1
  exact (Ext.chgUniv).subsingleton_congr.mp hBig

end HodgeAtoms.Stack
