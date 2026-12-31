module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.etale_derived_base_change_scheme_apex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_two_fibre_product_is_deligne_mumford

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m

local notation "J[" X "]" => nativeZariskiDerivedLift X ⋙
  L(etaleZariskiRingedToposMorphism X)

open Scheme.Modules (derivedPushforwardBaseChange)

/- The factors below are `abbrev`s: pure renamings of single comparison
applications, transparent so that unification in their API and in later
users sees through them to the underlying `.app` forms. -/
/-- The derived pullback of `K` along `g'` used in the flat base-change
comparison condition: the left adjoint of the derived adjunction of `g'`
applied to `K`. -/
noncomputable abbrev schemeFlatBaseChangeCmpPulled {C C' : Scheme.{u}} (g' : C' ⟶ C)
    (K : DerivedCategory C.Modules) : DerivedCategory C'.Modules := by
  let pullbackObj {L : DerivedCategory C.Modules ⥤ DerivedCategory C'.Modules} {R}
      (_ : L ⊣ R) := L.obj K
  exact pullbackObj (Scheme.Modules.derivedAdjunction g')

/-- Factor `u` of the compatibility square in
`IsSchemeDerivedFlatBaseChangeComparison`: the native-to-étale derived
pullback comparison for `g` at the derived direct image of `K` along `f`. -/
noncomputable abbrev schemeFlatBaseChangeCmpU {C S S' : Scheme.{u}} (f : C ⟶ S)
    (g : S' ⟶ S) (K : DerivedCategory C.Modules) :=
  (nativeEtaleDerivedPullbackComparison g).app ((Stacks.Duality.derivedPushforward f).obj K)

/-- Factor `v` of the compatibility square in
`IsSchemeDerivedFlatBaseChangeComparison`: the native-to-étale derived
pullback comparison for `g'` at `K`. -/
noncomputable abbrev schemeFlatBaseChangeCmpV {C C' : Scheme.{u}} (g' : C' ⟶ C)
    (K : DerivedCategory C.Modules) :=
  (nativeEtaleDerivedPullbackComparison g').app K

/-- Factor `a` of the compatibility square in
`IsSchemeDerivedFlatBaseChangeComparison`: the native-to-étale derived
direct-image comparison for `f` at `K`. -/
noncomputable abbrev schemeFlatBaseChangeCmpA {C S : Scheme.{u}} (f : C ⟶ S)
    (K : DerivedCategory C.Modules) :=
  (nativeEtaleDerivedPushforwardComparison f).app K

/-- Factor `b` of the compatibility square in
`IsSchemeDerivedFlatBaseChangeComparison`: the native-to-étale derived
direct-image comparison for `f'` at the derived pullback of `K` along `g'`. -/
noncomputable abbrev schemeFlatBaseChangeCmpB {C S' C' : Scheme.{u}} (f' : C' ⟶ S')
    (g' : C' ⟶ C) (K : DerivedCategory C.Modules) :=
  (nativeEtaleDerivedPushforwardComparison f').app (schemeFlatBaseChangeCmpPulled g' K)

/-- Factor `c` of the compatibility square in
`IsSchemeDerivedFlatBaseChangeComparison`: the Zariski derived direct-image
base-change comparison of the square at `K`. -/
noncomputable abbrev schemeFlatBaseChangeCmpC {C S C' S' : Scheme.{u}} (f : C ⟶ S)
    (f' : C' ⟶ S') (g : S' ⟶ S) (g' : C' ⟶ C) (sq : IsPullback g' f' f g)
    (K : DerivedCategory C.Modules) :=
  (derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app K

/-- Factor `cE` of the compatibility square in
`IsSchemeDerivedFlatBaseChangeComparison`: the transported étale
base-change comparison at the object obtained from `K` by the coefficient
lift and passage to the small étale site of `C`. -/
noncomputable abbrev schemeFlatBaseChangeCmpCE {C S C' S' : Scheme.{u}} (f : C ⟶ S)
    (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C) (sq : IsPullback g' f' f g)
    (K : DerivedCategory C.Modules) :=
  etaleDerivedBaseChangeSchemeApex f g f' g' sq
    (schemeTwoFibreProduct_isDeligneMumford f g) ((J[C]).obj K)

/-- The change-of-topology ringed-topos morphism of `g` used in
`IsSchemeDerivedFlatBaseChangeComparison`. -/
noncomputable abbrev schemeFlatBaseChangeCmpS {S S' : Scheme.{u}} (g : S' ⟶ S) :=
  inducedEtaleRingedToposMorphism (schemeStackMap g)
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S'))

/-- The change-of-topology ringed-topos morphism of `f'` used in
`IsSchemeDerivedFlatBaseChangeComparison`. -/
noncomputable abbrev schemeFlatBaseChangeCmpR {S' C' : Scheme.{u}} (f' : C' ⟶ S') :=
  inducedEtaleRingedToposMorphism (schemeStackMap f')
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S'))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj C'))

/-- Left side of the compatibility square in
`IsSchemeDerivedFlatBaseChangeComparison`. -/
noncomputable abbrev schemeFlatBaseChangeLhs {C S C' S' : Scheme.{u}} (f : C ⟶ S)
    (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C) (sq : IsPullback g' f' f g)
    (K : DerivedCategory C.Modules) :=
  schemeFlatBaseChangeCmpU f g K ≫
    (J[S']).map (schemeFlatBaseChangeCmpC f f' g g' sq K) ≫
    schemeFlatBaseChangeCmpB f' g' K

/-- Right side of the compatibility square in
`IsSchemeDerivedFlatBaseChangeComparison`. -/
noncomputable abbrev schemeFlatBaseChangeRhs {C S C' S' : Scheme.{u}} (f : C ⟶ S)
    (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C) (sq : IsPullback g' f' f g)
    (K : DerivedCategory C.Modules) :=
  L(schemeFlatBaseChangeCmpS g).map (schemeFlatBaseChangeCmpA f K) ≫
    schemeFlatBaseChangeCmpCE f g f' g' sq K ≫
    (unboundedTotalDirectImage (schemeFlatBaseChangeCmpR f')).map
      (schemeFlatBaseChangeCmpV g' K)

/-- Agreement with the existing étale base-change mate after the prescribed
coefficient, change-of-topology, and Cartesian-apex comparisons. -/
@[blueprint "scheme_derived_flat_base_change_comparison"]
noncomputable def IsSchemeDerivedFlatBaseChangeComparison {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g) (K : DerivedCategory C.Modules) : Prop :=
  IsIso (schemeFlatBaseChangeCmpU f g K) ∧ IsIso (schemeFlatBaseChangeCmpV g' K) ∧
    IsIso (schemeFlatBaseChangeCmpA f K) ∧ IsIso (schemeFlatBaseChangeCmpB f' g' K) ∧
    IsIso (schemeFlatBaseChangeCmpCE f g f' g' sq K) ∧
    schemeFlatBaseChangeLhs f g f' g' sq K = schemeFlatBaseChangeRhs f g f' g' sq K

end HodgeAtoms.SchemeEtaleZariski
