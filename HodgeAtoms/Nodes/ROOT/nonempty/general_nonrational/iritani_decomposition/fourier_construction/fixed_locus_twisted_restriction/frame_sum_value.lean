module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_values
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_duals
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_square
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

/-- A map between two models of the conormal module of a chart which carries the sections given by conormal
sections to the sections given by the same conormal sections carries the conormal values of a map to the first
model to those of the composite. -/
theorem conormalChart_value_model (hX : IsDeligneMumford X) (c : RelativeConeEmbeddingChart p) {Y : Mod(X.toSchPseudofunctor)} :
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject c).object
  let hU : IsDeligneMumford (schemeStack c.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
  let hP : IsDeligneMumford (schemeStack c.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)
  let RU := structureSheafCommRing (schemeStack c.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism c.toSource hX hU
  let pull : Mod(X.toSchPseudofunctor) ⥤ Mod((schemeStack c.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback c.toSource hX hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  let trivialChart := ((schemeEtaleComparisonFunctor c.U).obj (Scheme.Etale.mk (𝟙 c.U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack c.U).toSchPseudofunctor c.U trivialChart.v trivialChart.isEtale
  let opens : c.U.Opens ≌ AsSmall.{1} c.U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism c.U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  ∀ (M' M : Mod((schemeStack c.U).toSchPseudofunctor))
    (r' : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj ((Scheme.Modules.pullback c.i).obj c.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf c.U M')
    (r : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj ((Scheme.Modules.pullback c.i).obj c.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf c.U M) (m : M' ⟶ M)
    (_ : ∀ (V : c.U.Opens) (s : ((Scheme.Modules.pullback c.i).obj c.i.ker.sheaf).val.obj (op V)),
      ((Sheaf.moduleDirectImage (SchemeEtaleZariski.etaleZariskiRingedToposMorphism c.U)).map m).val.app
        (op (AsSmall.equiv.functor.obj V)) (r'.hom.app (op V) (ULift.up s)) = r.hom.app (op V) (ULift.up s))
    (b : pull.obj Y ⟶ M') (x : (pull.obj Y).val.obj (op (opensSite.obj ⊤)))
    (w : letI := c.isClosedImmersion; Γ(c.i.conormal.obj, ⊤)),
    b.val.app (op (opensSite.obj ⊤)) x =
      (uD.hom.app M').hom.app (op (opens.functor.obj ⊤)) (r'.hom.app (op ⊤) (ULift.up
        (letI := c.isClosedImmersion; Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.hom ⊤ w))) →
    (b ≫ m).val.app (op (opensSite.obj ⊤)) x =
      (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (r.hom.app (op ⊤) (ULift.up
        (letI := c.isClosedImmersion; Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.hom ⊤ w))) := by
  intro R Z hU hP RU η pull D trivialChart opensSite opens eps uD M' M r' r m hm b x w hx
  set_option backward.isDefEq.respectTransparency false in
  refine (congrArg (m.val.app (op (opensSite.obj ⊤))) hx).trans ?_
  set_option backward.isDefEq.respectTransparency false in
  refine Eq.trans ?_ (congrArg ((uD.hom.app M).hom.app (op (opens.functor.obj ⊤))) (hm ⊤ _))
  set_option backward.isDefEq.respectTransparency false in
  exact congrArg (fun t => t.hom.app (op (opens.functor.obj ⊤)) (r'.hom.app (op ⊤) (ULift.up
    (letI := c.isClosedImmersion; Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.hom ⊤ w))))
    (uD.hom.naturality m).symm

end HodgeAtoms.Stack
