module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.moduleSheafCohomologyComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Presentable.Comma
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.CategoryTheory.Sites.Monoidal
public import Mathlib.Topology.UniformSpace.Closeds

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


/-- Restrict abelian étale cohomology along the dense inclusion of scheme
charts of an algebraic space. The class is pulled back by the exact restriction
functor, using its comparison with sheafification on the constant integers. -/
def restrictEtaleCohomologyToSchemeCharts
    (X : AlgSpace.{u}) (F : Sheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
      AddCommGrpCat.{u + 1}) (n : ℕ) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let J := schemeObjectSite S
    let K := etaleTopology S
    let G := inducedFunctor (fun Q : SchemeChartEtaleObjectData S => Q.object)
    letI := schemeChartsDense X
    letI : HasExt.{u + 1} (Sheaf K AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    letI : HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    Sheaf.H F n → Sheaf.H ((G.sheafPushforwardContinuous AddCommGrpCat.{u + 1} J K).obj F) n := by
  intro S J K G
  letI := schemeChartsDense X
  let A := AddCommGrpCat.{u + 1}
  let R := G.sheafPushforwardContinuous A J K
  letI : R.Additive := R.additive_of_preserves_binary_products
  let Z : A := .of (ULift.{u + 1} ℤ)
  let κ : (constantSheaf J A).obj Z ≅ R.obj ((constantSheaf K A).obj Z) :=
    (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility J K G A).app
      ((Functor.const _).obj Z)
  exact ⇑(Sheaf.H.pullback R κ.hom F n)

/-- Pull back a class from the stable-map source stack to its algebraic-space
model, then use the scheme-chart site on which the fixed-source class lives. -/
def dmCohomGroupToSchemeCharts
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (v : StackInGroupoids.Hom (ofAlgSpace X) P)
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T) (n : ℕ)
    (x : dmCohomGroup hY hT hP f π A J n) :=
  let hX := algebraicSpace_isDeligneMumford X
  let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let t := inducedEtaleRingedToposMorphism v hP hX
  let L := dmStackDerivedPullback v hP hX
  let M := dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J
  let u := (pullback_symmetric_monoidal RP RX t).toLaxMonoidal.ε
  let y := (etaleDerivedTensorUnitIso (ofAlgSpace X)).inv ≫ u ≫ L.map x ≫
    ringedToposSinglePullbackComparison t (-(n : ℤ)) M
  let N := (modulePullback RP RX t).obj M
  restrictEtaleCohomologyToSchemeCharts X _ n
    (moduleSheafCohomologyComparison (ringCatSheaf RX) N n y)


set_option quotPrecheck false







set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512







































end HodgeAtoms.Stack
