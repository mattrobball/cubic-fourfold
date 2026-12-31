module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- A morphism of stacks whose pullback to every scheme is a prestable family of schemes has
affine nodal scheme charts. -/
theorem hasAffineNodalSchemeCharts_of_prestableModels {X S : StackInGroupoids.{u}}
    (π : StackInGroupoids.Hom X S)
    (core : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) S),
      ∃ (R : SpaceRep π t) (C : Scheme.{u}) (f : C ⟶ T), PrestableFamily f ∧
        ∃ e : R.space ≅ yoneda.obj C, e.hom ≫ yoneda.map f = R.toBase) :
    hasAffineNodalSchemeCharts π := by
  refine (hasAffineNodalSchemeCharts_iff _).2 ?_
  intro T a x
  obtain ⟨i, y, hy⟩ := T.affineCover.exists_eq x
  let r := T.affineCover.f i
  obtain ⟨R, C, f, hf, e, he⟩ := core (T.affineCover.X i) ((schemeStackMap r).vcomp a)
  have hc := spaceRep_isTwoCartesian π ((schemeStackMap r).vcomp a) R e.symm
  have hfe : yoneda.preimage (e.symm.hom ≫ R.toBase) = f := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, ← he, Iso.symm_hom, e.inv_hom_id_assoc]
  obtain ⟨Q, h1, h2, h3⟩ := hc
  rw [hfe] at h3
  let U : NodalSchemeChart π :=
    { base := T.affineCover.X i
      baseCompact := inferInstance
      baseQuasiSeparated := inferInstance
      curve := C
      toBase := (schemeStackMap r).vcomp a
      toCurve := _
      family := f
      prestable := hf
      cartesian := TwoCartesianSquareAt.mk Q h1 h2 h3 }
  exact ⟨U, r, inferInstanceAs (IsAffine (T.affineCover.X i)),
    inferInstanceAs (Etale (T.affineCover.f i)), ⟨y, hy⟩, ⟨Iso.refl _⟩⟩

end HodgeAtoms
