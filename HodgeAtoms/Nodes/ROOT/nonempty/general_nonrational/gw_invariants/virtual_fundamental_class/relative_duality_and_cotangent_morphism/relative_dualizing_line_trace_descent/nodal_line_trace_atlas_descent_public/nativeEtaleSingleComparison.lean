module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_lift
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Unit[" X "]" => Functor.obj (Single[X]) (SheafOfModules.unit (ringCatSheaf (Oet[X])))



/-- The morphism in the small-etale derived category from the total left derived
pullback of `etaleZariskiRingedToposMorphism X` applied to
`nativeZariskiDerivedLift X` of the degree-`n` single complex of a native
Zariski module `M`, to the degree-`n` single complex of the module pullback of
that morphism applied to `nativeZariskiModuleLift X` of `M`. It is that derived
pullback applied to the degree-`n` single-functor map of the native Zariski
module lift, followed by `ringedToposSinglePullbackComparison`. -/
def nativeEtaleSingleComparison (X : Scheme.{u}) (n : ℤ) (M : X.Modules) :
    (L(etaleZariskiRingedToposMorphism X)).obj
        ((nativeZariskiDerivedLift X).obj
          ((DerivedCategory.singleFunctor X.Modules n).obj M)) ⟶
      (DerivedCategory.singleFunctor (Mod[schemeStack X]) n).obj
        ((P(etaleZariskiRingedToposMorphism X)).obj
          ((nativeZariskiModuleLift X).obj M)) := by
  let φ := etaleZariskiRingedToposMorphism X
  let F := nativeZariskiModuleLift X
  let h := private_decl% (nativeZariskiModuleLift_exact X)
  letI := h.1
  letI := h.2.1
  letI := h.2.2
  letI := zariskiHasDerivedCategory X
  exact (L(φ)).map ((F.mapDerivedCategorySingleFunctor n).hom.app M) ≫
    ringedToposSinglePullbackComparison φ n (F.obj M)

/-- The native-to-étale single comparison is an isomorphism when the native Zariski
module lift of `M` is finite locally free over the lifted Zariski structure ring. -/
theorem nativeEtaleSingleComparison_isIso_of_liftFiniteLocallyFree {X : Scheme.{u}}
    (M : X.Modules)
    (hM : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
      ((nativeZariskiModuleLift X).obj M)) :
    IsIso (nativeEtaleSingleComparison X 0 M) := by
  let φ := etaleZariskiRingedToposMorphism X
  let F := nativeZariskiModuleLift X
  let h := private_decl% (nativeZariskiModuleLift_exact X)
  letI := h.1
  letI := h.2.1
  letI := h.2.2
  letI := zariskiHasDerivedCategory X
  haveI : IsIso (ringedToposSinglePullbackComparison φ 0 (F.obj M)) :=
    singlePullbackIsIsoOfFiniteLocallyFree _ _ φ _ hM
  haveI : IsIso ((F.mapDerivedCategorySingleFunctor 0).hom.app M) := inferInstance
  exact inferInstanceAs (IsIso ((L(φ)).map ((F.mapDerivedCategorySingleFunctor 0).hom.app M) ≫
    ringedToposSinglePullbackComparison φ 0 (F.obj M)))

/-- The native-to-étale single comparison in every degree `n` is an isomorphism when the
native Zariski module lift of `M` is finite locally free over the lifted Zariski structure
ring. This is the degree-`n` form of `nativeEtaleSingleComparison_isIso_of_liftFiniteLocallyFree`. -/
theorem nativeEtaleSingleComparison_isIso_of_liftFiniteLocallyFree_deg {X : Scheme.{u}}
    (M : X.Modules) (n : ℤ)
    (hM : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
      ((nativeZariskiModuleLift X).obj M)) :
    IsIso (nativeEtaleSingleComparison X n M) := by
  let φ := etaleZariskiRingedToposMorphism X
  let F := nativeZariskiModuleLift X
  let h := private_decl% (nativeZariskiModuleLift_exact X)
  letI := h.1
  letI := h.2.1
  letI := h.2.2
  letI := zariskiHasDerivedCategory X
  haveI : IsIso (ringedToposSinglePullbackComparison φ n (F.obj M)) :=
    singlePullbackIsIsoOfFiniteLocallyFree_deg _ _ φ _ hM n
  haveI : IsIso ((F.mapDerivedCategorySingleFunctor n).hom.app M) := inferInstance
  exact inferInstanceAs (IsIso ((L(φ)).map ((F.mapDerivedCategorySingleFunctor n).hom.app M) ≫
    ringedToposSinglePullbackComparison φ n (F.obj M)))

/-- The canonical arrow from the degree-zero derived structure sheaf on `T`,
transported by the native Zariski-derived lift and then by total left derived
pullback, to the degree-zero unit on the small étale ringed topos of `schemeStack T`. -/
def nativeEtaleStructureSheaf (T : Scheme.{u}) :
    (ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism T)).obj
      ((nativeZariskiDerivedLift T).obj (Scheme.Modules.derivedStructureSheaf T)) ⟶
      Unit[schemeStack T] := by
  let B := (zariskiLiftedCommRingSheaf.{u,u+1} T).1
  let Bₑ := Oet[schemeStack T]
  let φ := etaleZariskiRingedToposMorphism T
  let F := nativeZariskiModuleLift T
  let M := SheafOfModules.unit T.ringCatSheaf
  let h := private_decl% (nativeZariskiModuleLift_exact T)
  letI := h.1
  letI := h.2.1
  letI := h.2.2
  letI : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B)) :=
    zariskiHasDerivedCategory T
  letI := modulePullbackMonoidal B Bₑ φ
  let e : F.obj M ≅ SheafOfModules.unit (ringCatSheaf B) :=
    TauCeti.SheafOfModules.sheafificationUnitIso B
  exact nativeEtaleSingleComparison T 0 M ≫
    (Single[schemeStack T]).map ((P(φ)).map e.hom) ≫
    (Single[schemeStack T]).map (Functor.OplaxMonoidal.η (modulePullback B Bₑ φ))




-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.





































end HodgeAtoms
