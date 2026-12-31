module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- On an affine open of a test scheme the test map is represented by a scheme map.
Pulling back the prestable family along that map supplies a nodal chart. -/
@[blueprint "prestable_family_affine_nodal_charts"]
theorem prestableFamily_hasAffineNodalSchemeCharts {C T : Scheme.{u}} (q : C ⟶ T)
    [PrestableFamily q] : hasAffineNodalSchemeCharts (schemeStackMap q) := by
  refine (hasAffineNodalSchemeCharts_iff _).2 ?_
  intro B a x
  obtain ⟨i, y, hy⟩ := B.affineCover.exists_eq x
  let r := B.affineCover.f i
  obtain ⟨b, ⟨e⟩⟩ := exists_schemeStackMap_iso ((schemeStackMap r).vcomp a)
  have sq := IsPullback.of_hasPullback q b
  obtain ⟨Q, hQ, hfst, hsnd⟩ := schemePullbackIsTwoCartesian sq
  let U : NodalSchemeChart (schemeStackMap q) :=
    { base := B.affineCover.X i
      baseCompact := inferInstance
      baseQuasiSeparated := inferInstance
      curve := pullback q b
      toBase := schemeStackMap b
      toCurve := schemeStackMap (pullback.fst q b)
      family := pullback.snd q b
      prestable := PrestableFamily.of_isPullback sq
      cartesian := TwoCartesianSquareAt.mk Q hQ hfst hsnd }
  exact ⟨U, r, inferInstanceAs (IsAffine (B.affineCover.X i)),
    inferInstanceAs (Etale (B.affineCover.f i)), ⟨y, hy⟩, ⟨e⟩⟩

end HodgeAtoms
