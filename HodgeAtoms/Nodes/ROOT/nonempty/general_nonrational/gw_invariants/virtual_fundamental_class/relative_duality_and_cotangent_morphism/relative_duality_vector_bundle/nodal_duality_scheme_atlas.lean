module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.prestable_geometric_stack_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_atlas_compact_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_geometric_fibres_to_scheme_prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_spaceRep_scheme_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

@[blueprint "nodal_duality_scheme_atlas"]
theorem existsNodalDualityAtlas
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hS : IsDeligneMumford S)
    (hSqc : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology S))
    (hSqs : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal S)
    (hproper : IsProperStack f)
    (hflat : IsRepresentableWith (HoldsViaSome @Flat) f)
    (hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (hscheme : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) S),
      ∃ (R : SpaceRep f t) (U : Scheme.{u}), Nonempty (R.space ≅ yoneda.obj U))
    (hfibres : HasPrestableGeometricFibres f) :
    ∃ U : NodalSchemeChart f,
      IsRepresentableWith (HoldsViaSome @Etale) U.toBase ∧
      IsRepresentableWith (HoldsViaSome @Surjective) U.toBase := by
  classical
  obtain ⟨T, t, hTcompact, hTqs, hetale, hsurjective⟩ :=
    existsQuasiCompactEtaleAtlas hS hSqc hSqs
  obtain ⟨R, C, hC⟩ := hscheme T t
  obtain ⟨k, q, hcart⟩ := existsSchemeModelSquare f T t R C hC
  obtain ⟨hcart⟩ := hcart
  let hp : PrestableFamily q :=
    prestableFamilyOfGeometricFibres f t k q hcart hproper hflat hfp hfibres
  let U : NodalSchemeChart f :=
    { base := T
      baseCompact := hTcompact
      baseQuasiSeparated := hTqs
      curve := C
      toBase := t
      toCurve := k
      family := q
      prestable := hp
      cartesian := hcart }
  refine ⟨U, ?_, ?_⟩
  · simpa [U] using hetale
  · simpa [U] using hsurjective

end HodgeAtoms
