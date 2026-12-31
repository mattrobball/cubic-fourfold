module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.NativeZariskiLiftMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Unit[" X "]" => Functor.obj (Single[X]) (SheafOfModules.unit (Oet[X]))
set_option quotPrecheck false in
local notation "Db[" X "]" => DerivedCategory.{1} (Mod[X])





/-- The composite monoidal structure on `J[T]` obtained from a monoidal structure on
`nativeZariskiDerivedLift T` and the canonical symmetric monoidal derived étale pullback
`pullback_symmetric_monoidal` along `etaleZariskiRingedToposMorphism T`. -/
@[instance_reducible]
def nativeEtaleCompositeMonoidal (T : Scheme.{0}) (m : NativeZariskiLiftMonoidal T) :
    letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
    letI : MonoidalCategory Db[schemeStack T] := derived_monoidal_structure (Ring[schemeStack T])
    J[T].Monoidal := by
  letI := zariskiHasDerivedCategory T
  let R := (zariskiLiftedCommRingSheaf.{0,1} T).1
  letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{1} (ringCatSheaf R))) :=
    derived_monoidal_structure R
  letI : SymmetricCategory (DerivedCategory (SheafOfModules.{1} (ringCatSheaf R))) :=
    derived_symmetric_monoidal_tensor R
  letI : MonoidalCategory Db[schemeStack T] := derived_monoidal_structure (Ring[schemeStack T])
  letI : SymmetricCategory Db[schemeStack T] := derived_symmetric_monoidal_tensor (Ring[schemeStack T])
  letI := m
  letI : (L(etaleZariskiRingedToposMorphism T)).Braided :=
    pullback_symmetric_monoidal _ _ (etaleZariskiRingedToposMorphism T)
  exact Functor.Monoidal.instComp (nativeZariskiDerivedLift T) (L(etaleZariskiRingedToposMorphism T))

set_option synthInstance.maxSize 512 in
/-- Normalization of the unit component of the composite monoidal functor `J[T]` to
`nativeEtaleStructureSheaf T` under the canonical derived tensor-unit identifications. -/
@[no_expose] def IsCanonicalNativeZariskiLiftUnit (T : Scheme.{0})
    (m : NativeZariskiLiftMonoidal T) : Prop := by
  letI := zariskiHasDerivedCategory T
  letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
  letI : MonoidalCategory Db[schemeStack T] := derived_monoidal_structure (Ring[schemeStack T])
  letI : J[T].Monoidal := nativeEtaleCompositeMonoidal T m
  let etUnitIso : 𝟙_ Db[schemeStack T] ≅ Unit[schemeStack T] :=
    (DerivedCategory.quotientCompQhIso (Mod[schemeStack T])).app
      (HomologicalComplex.tensorUnit (Mod[schemeStack T]) (ComplexShape.up ℤ))
  exact
    (J[T]).map (schemeDerivedTensorUnitIso T).inv ≫
      Functor.OplaxMonoidal.η J[T] ≫ etUnitIso.hom =
    nativeEtaleStructureSheaf T




end HodgeAtoms
