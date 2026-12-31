module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.etale_derived_base_change_scheme_apex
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

/-- Factor `u` is the native-to-étale derived pullback comparison for `g` at
the derived direct image of `K` along `f`. -/
theorem schemeFlatBaseChangeCmpU_eq {C S S' : Scheme.{u}} (f : C ⟶ S) (g : S' ⟶ S)
    (K : DerivedCategory C.Modules) :
    schemeFlatBaseChangeCmpU f g K =
      (nativeEtaleDerivedPullbackComparison g).app
        ((Stacks.Duality.derivedPushforward f).obj K) := by
  rfl

/-- Factor `v` is the native-to-étale derived pullback comparison for `g'`
at `K`. -/
theorem schemeFlatBaseChangeCmpV_eq {C C' : Scheme.{u}} (g' : C' ⟶ C)
    (K : DerivedCategory C.Modules) :
    schemeFlatBaseChangeCmpV g' K =
      (nativeEtaleDerivedPullbackComparison g').app K := by
  rfl

/-- Factor `a` is the native-to-étale derived direct-image comparison for
`f` at `K`. -/
theorem schemeFlatBaseChangeCmpA_eq {C S : Scheme.{u}} (f : C ⟶ S)
    (K : DerivedCategory C.Modules) :
    schemeFlatBaseChangeCmpA f K =
      (nativeEtaleDerivedPushforwardComparison f).app K := by
  rfl

/-- Factor `b` is the native-to-étale derived direct-image comparison for
`f'` at the derived pullback of `K` along `g'`. -/
theorem schemeFlatBaseChangeCmpB_eq {C S' C' : Scheme.{u}} (f' : C' ⟶ S')
    (g' : C' ⟶ C) (K : DerivedCategory C.Modules) :
    schemeFlatBaseChangeCmpB f' g' K =
      (nativeEtaleDerivedPushforwardComparison f').app
        (schemeFlatBaseChangeCmpPulled g' K) := by
  rfl

/-- Factor `cE` is the transported étale base-change comparison, with the
direct Deligne-Mumford witness for the stack 2-fibre product. -/
theorem schemeFlatBaseChangeCmpCE_eq {C S C' S' : Scheme.{u}} (f : C ⟶ S)
    (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C) (sq : IsPullback g' f' f g)
    (K : DerivedCategory C.Modules) :
    schemeFlatBaseChangeCmpCE f g f' g' sq K =
      etaleDerivedBaseChangeSchemeApex f g f' g' sq
        (schemeTwoFibreProduct_isDeligneMumford f g) ((J[C]).obj K) := by
  rfl

/-- The change-of-topology ringed-topos morphism of `g` is the induced
étale ringed-topos morphism of the scheme-stack map of `g`. -/
theorem schemeFlatBaseChangeCmpS_eq {S S' : Scheme.{u}} (g : S' ⟶ S) :
    schemeFlatBaseChangeCmpS g =
      inducedEtaleRingedToposMorphism (schemeStackMap g)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S')) := by
  rfl

/-- The change-of-topology ringed-topos morphism of `f'` is the induced
étale ringed-topos morphism of the scheme-stack map of `f'`. -/
theorem schemeFlatBaseChangeCmpR_eq {S' C' : Scheme.{u}} (f' : C' ⟶ S') :
    schemeFlatBaseChangeCmpR f' =
      inducedEtaleRingedToposMorphism (schemeStackMap f')
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S'))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj C')) := by
  rfl

/-- The left side of the compatibility square is factor `u`, then the image
of factor `c` under passage to the étale site of `S'`, then factor `b`. -/
theorem schemeFlatBaseChangeLhs_eq {C S C' S' : Scheme.{u}} (f : C ⟶ S)
    (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C) (sq : IsPullback g' f' f g)
    (K : DerivedCategory C.Modules) :
    schemeFlatBaseChangeLhs f g f' g' sq K =
      schemeFlatBaseChangeCmpU f g K ≫
        (J[S']).map (schemeFlatBaseChangeCmpC f f' g g' sq K) ≫
        schemeFlatBaseChangeCmpB f' g' K := by
  rfl

/-- The right side of the compatibility square is the image of factor `a`
under derived pullback along the change-of-topology morphism of `g`, then
factor `cE`, then the image of factor `v` under the derived direct image
along the change-of-topology morphism of `f'`. -/
theorem schemeFlatBaseChangeRhs_eq {C S C' S' : Scheme.{u}} (f : C ⟶ S)
    (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C) (sq : IsPullback g' f' f g)
    (K : DerivedCategory C.Modules) :
    schemeFlatBaseChangeRhs f g f' g' sq K =
      L(schemeFlatBaseChangeCmpS g).map (schemeFlatBaseChangeCmpA f K) ≫
        schemeFlatBaseChangeCmpCE f g f' g' sq K ≫
        (unboundedTotalDirectImage (schemeFlatBaseChangeCmpR f')).map
          (schemeFlatBaseChangeCmpV g' K) := by
  rfl

/-- The six components of the scheme-derived flat base-change comparison
condition assemble into the condition. -/
theorem IsSchemeDerivedFlatBaseChangeComparison_of_components
    {C S C' S' : Scheme.{u}} (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g) (K : DerivedCategory C.Modules)
    (hu : IsIso (schemeFlatBaseChangeCmpU f g K))
    (hv : IsIso (schemeFlatBaseChangeCmpV g' K))
    (ha : IsIso (schemeFlatBaseChangeCmpA f K))
    (hb : IsIso (schemeFlatBaseChangeCmpB f' g' K))
    (hcE : IsIso (schemeFlatBaseChangeCmpCE f g f' g' sq K))
    (hsq : schemeFlatBaseChangeLhs f g f' g' sq K =
      schemeFlatBaseChangeRhs f g f' g' sq K) :
    IsSchemeDerivedFlatBaseChangeComparison f g f' g' sq K :=
  ⟨hu, hv, ha, hb, hcE, hsq⟩

/-- The scheme-derived flat base-change comparison condition holds if and
only if its six named components hold: the two pullback comparisons, the
two direct-image comparisons and the transported étale base-change
comparison are isomorphisms, and the compatibility square commutes. -/
theorem IsSchemeDerivedFlatBaseChangeComparison_iff_components
    {C S C' S' : Scheme.{u}} (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g) (K : DerivedCategory C.Modules) :
    IsSchemeDerivedFlatBaseChangeComparison f g f' g' sq K ↔
      IsIso (schemeFlatBaseChangeCmpU f g K) ∧
        IsIso (schemeFlatBaseChangeCmpV g' K) ∧
        IsIso (schemeFlatBaseChangeCmpA f K) ∧
        IsIso (schemeFlatBaseChangeCmpB f' g' K) ∧
        IsIso (schemeFlatBaseChangeCmpCE f g f' g' sq K) ∧
        schemeFlatBaseChangeLhs f g f' g' sq K =
          schemeFlatBaseChangeRhs f g f' g' sq K :=
  Iff.rfl

set_option linter.style.haveILetI false in
/-- Cancellation along the compatibility square: if the two pullback
comparisons, the two direct-image comparisons and the Zariski base-change
comparison at the displayed object are isomorphisms, and the square relating
the native and transported étale base-change maps commutes, then the
transported étale base-change comparison is an isomorphism. -/
theorem etaleDerivedBaseChangeSchemeApex_isIso_of_components
    {C S C' S' : Scheme.{u}} (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g) (K : DerivedCategory C.Modules)
    (hu : IsIso (schemeFlatBaseChangeCmpU f g K))
    (hv : IsIso (schemeFlatBaseChangeCmpV g' K))
    (ha : IsIso (schemeFlatBaseChangeCmpA f K))
    (hb : IsIso (schemeFlatBaseChangeCmpB f' g' K))
    (hc : IsIso (schemeFlatBaseChangeCmpC f f' g g' sq K))
    (hsq : schemeFlatBaseChangeLhs f g f' g' sq K =
      schemeFlatBaseChangeRhs f g f' g' sq K) :
    IsIso (schemeFlatBaseChangeCmpCE f g f' g' sq K) := by
  letI : IsIso (schemeFlatBaseChangeCmpU f g K) := hu
  letI : IsIso (schemeFlatBaseChangeCmpV g' K) := hv
  letI : IsIso (schemeFlatBaseChangeCmpA f K) := ha
  letI : IsIso (schemeFlatBaseChangeCmpB f' g' K) := hb
  letI : IsIso (schemeFlatBaseChangeCmpC f f' g g' sq K) := hc
  have hcomp : IsIso (schemeFlatBaseChangeRhs f g f' g' sq K) := by
    rw [← hsq, schemeFlatBaseChangeLhs_eq]
    infer_instance
  rw [schemeFlatBaseChangeRhs_eq] at hcomp
  have h1 : IsIso (schemeFlatBaseChangeCmpCE f g f' g' sq K ≫
      (unboundedTotalDirectImage (schemeFlatBaseChangeCmpR f')).map
        (schemeFlatBaseChangeCmpV g' K)) :=
    (isIso_comp_left_iff _ _).mp hcomp
  exact (isIso_comp_right_iff _ _).mp h1

end HodgeAtoms.SchemeEtaleZariski
