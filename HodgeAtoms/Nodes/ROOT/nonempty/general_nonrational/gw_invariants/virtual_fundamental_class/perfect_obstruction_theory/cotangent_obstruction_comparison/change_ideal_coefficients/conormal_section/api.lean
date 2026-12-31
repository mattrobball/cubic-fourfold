module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleQuotient

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_section

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_point.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_class.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change

public noncomputable section

open HodgeAtoms.SchemeEtaleZariski

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "Jet" T:max => etaleTopology (StackInGroupoids.toSchPseudofunctor (schemeStack T))

set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "TopValue" P:arg z:arg =>
  ((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
    (op (AsSmall.equiv.functor.obj (⊤ : (P).Opens)))).hom (ULift.up z)

set_option backward.isDefEq.respectTransparency false in
/-- The kernel inclusion evaluates the class of a chart generator
as the pulled-back function defined by its ambient ideal section. -/
theorem chartConormalSection_kernel {U P : Scheme.{u}} (i : U ⟶ P)
    (hi : IsSquareZeroThickening i) :
    let g := Morph i
    let A := (Sheaf.ringedInverseImage g.geometric).obj (Struct P)
    let v : RingedToposMorphism (Struct P) A := ⟨g.geometric, 𝟙 A⟩
    let I := (normalChartEtaleModule P).obj i.ker.sheaf
    let a := (cotangentSquareZeroKernel_existsUnique g.structureMap
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose
    ∀ (r : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj i.ker.sheaf.val ≅
          schemeEtaleZariskiModulePresheaf P I)
      (k : (Sheaf.modulePullback.{u+1} _ _ v).obj I ≅ cotangentKernelInSourceRing.{u+1} g.structureMap),
      isChartEtaleModuleComparison P i.ker.sheaf I r (𝟙 _) →
      isChartCotangentKernelComparison i k →
      ∀ (s : Γ(i.ker.sheaf, ⊤))
        (p : (g.geometric.L.obj ((presheafToSheaf (Jet P) (Type (u+1))).obj
          (yoneda.obj (OpenAt P ⊤)))).obj.obj (op (OpenAt U ⊤))),
        a.val.app (op (OpenAt U ⊤))
          (cotangentKernelSectionClass g.structureMap
            (k.hom.val.app (op (OpenAt U ⊤))
              (modulePullbackPointValue v I p (cast (etaleZariskiDirectImage_obj_eq_top P I ⊤)
                (r.hom.app (op ⊤) (ULift.up s)))))) =
          cotangentPulledBackRingSections g.geometric (𝟙 A) p
            (TopValue P (i.ker.sheafι.app ⊤ s)) := by
  intro g A v I a r k hr hk s p
  have hv := cotangentKernelValue_of_isChartCotangentKernelComparison i r k hr hk ⊤ s p
  refine Eq.trans ?_ hv
  exact cotangentKernelInQuotientRing_unit_apply i (squareZeroEtaleQuotient i hi).1
    (squareZeroEtaleQuotient i hi).2 (OpenAt U ⊤) _

end HodgeAtoms.Stack
