module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.cartesian_cover
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.chart_tests
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_comp_full
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A Cartesian slice of a mixed space that factors through a fully faithful
stratum covers that stratum finitely and surjectively if it passes chart tests. -/
theorem finiteSurjectiveCover_of_slice_tests {S U : Scheme.{u}} {Q B M : StackInGroupoids.{u}}
    (c : StackInGroupoids.Hom (schemeStack U) Q)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) c)
    (he : IsRepresentableWith (HoldsViaSome @Surjective) c)
    (b : StackInGroupoids.Hom B Q) (E : Set (StackPoints Q))
    (tests : ∀ (D : Scheme.{u}) (d : D ⟶ U), (∀ z, StackPoints.ofScheme c (d z) ∈ E) →
      ∃ (Y : Scheme.{u}) (f : Y ⟶ D) (g : StackInGroupoids.Hom (schemeStack Y) B),
        IsFinite f ∧ Surjective f ∧
        IsTwoCartesian (schemeStackMap f) g ((schemeStackMap d).vcomp c) b)
    {X : StackOver S} (hX : IsSeparatedDMFiniteType X) (N : Over S)
    [IsSeparated N.hom] [LocallyOfFiniteType N.hom] [QuasiCompact N.hom]
    (p : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))) X)
    (v : StackInGroupoids.Hom X.X M) (m : StackInGroupoids.Hom M Q)
    (hv : ∀ a, (v.app a).toFunctor.Full ∧ (v.app a).toFunctor.Faithful)
    (hm : ∀ x, stackPointsMap m (stackPointsMap v x) ∈ E)
    (u : StackInGroupoids.Hom (schemeStack N.left) B)
    (sq : IsTwoCartesian u (p.left.vcomp v) b m) :
    IsFiniteSurjectiveSchemeCoverDMStack X N p := by
  apply finiteSurjectiveCover_of_cartesian hX N p
  intro T Z t f g h
  have paste := isTwoCartesian_paste_left sq (isTwoCartesian_comp_full hv h) rfl rfl
  apply finite_surjective_of_cartesian_tests c hs he b E tests _ _ f _ (isTwoCartesian_swap paste)
  intro z
  rw [← stackPointsMap_ofScheme_comp]
  exact (congrArg (fun x => stackPointsMap m x ∈ E) (stackPointsMap_ofScheme_comp t v z)).mp (hm _)

end HodgeAtoms.Stack
