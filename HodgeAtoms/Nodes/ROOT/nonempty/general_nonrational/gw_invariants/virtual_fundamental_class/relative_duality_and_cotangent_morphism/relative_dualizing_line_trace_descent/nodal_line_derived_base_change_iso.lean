module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DualizingTwistChart
import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.TorIndependentBaseChangeIsIso
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_derived_base_change_is_iso_of_stacks

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "NodalComplex[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "DualizingLine[" f "]" =>
  schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)

/-- For a connected nodal family over a quasi-compact quasi-separated base and any base
change between such bases, the derived direct-image base-change comparison of the shifted
relative dualizing line is an isomorphism. -/
@[blueprint "nodal_line_derived_base_change_iso"]
theorem nodalLineDerivedBaseChangeIsIso {S C S' C' : Scheme.{u}} (f : C ⟶ S)
    [CompactSpace S] [CompactSpace C] [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f] (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S') (sq : IsPullback g' f' f g)
    [CompactSpace S'] [QuasiSeparatedSpace S'] :
    IsIso ((Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app
      (NodalComplex[C].obj DualizingLine[f])) := by
  letI : Flat f := TauCeti.AlgebraicGeometry.FamilyOfCurves.toFlat
  letI : QuasiCompact f := (AlgebraicGeometry.quasiCompact_iff_compactSpace f).2 inferInstance
  letI : QuasiSeparated f := AlgebraicGeometry.IsSeparated.instQuasiSeparated f
  have hTor : Stacks.AlgebraicGeometry.TorIndependent f g :=
    Stacks.AlgebraicGeometry.torIndependent_of_flat_left f g
  letI := schemeNodalDualizingLine_isInvertible
    (sS := 𝟙 S) (sC := f) (f := f) (hf_comm := Category.comp_id f)
  have hωqc : (DualizingLine[f]).IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isQuasicoherent_of_isInvertible
  let M := NodalComplex[C].obj DualizingLine[f]
  apply schemeDerivedPushforwardBaseChange_isIso_of_stacks f g g' f' sq.w M
  have hMqc : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor C.Modules i).obj M).IsQuasicoherent := by
    intro i
    exact Stacks.Duality.isQuasicoherent_homology_singleFunctor_obj_of_degree
      (DualizingLine[f]) hωqc (-1) i
  exact Stacks.AlgebraicGeometry.isIso_derivedBaseChangeMap_of_torIndependent
    sq hTor M hMqc

end HodgeAtoms
