module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import TauCeti.AlgebraicGeometry.NormalCone.Pullback
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.cone_pullback_linear_form
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.flat_base_change

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The transition of the bundle carries the map defined by the transported
conormal quotient to the original cone map, over the canonical cone comparison. -/
theorem normalConeToTotalSpace_chart_transition {X : StackInGroupoids.{u}}
    (N : StackFiniteLocallyFreeModule X)
    {x y : X.toSchPseudofunctor.CoGrothendieck} (g : x ⟶ y)
    {T T' : Scheme.{u}} {i : y.base ⟶ T} {i' : x.base ⟶ T'} {r : T' ⟶ T}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i']
    {h : x.base ⟶ y.base} (hg : g.base = h)
    (sq : IsPullback i' h r i) (q : (N.pullback y).dual.obj ⟶ i.conormal.obj) :
    let τ := stackFiniteLocallyFree_trans N g
    let δ := (Scheme.Modules.pullbackCongr hg.symm).app (N.pullback y).dual.obj ≪≫
      dualPullbackIsoOfIso g.base (N.pullback y) (N.pullback x) τ
    (Scheme.Hom.normalConeToPullback sq ≫ pullback.fst _ _) ≫
        (normalConeToTotalSpace i (N.pullback y) q).left =
      (normalConeToTotalSpace i' (N.pullback x)
        (δ.inv ≫ (Scheme.Modules.pullback h).map q ≫ conormalCartesianMap sq)).left ≫
        (bundleChartTransition N g).left := by
  subst h
  obtain ⟨p, hp, hlin⟩ := exists_normalCone_pullback_linearForm sq
  have e := normalConeToTotalSpace_flat_base_change sq p hlin (N.pullback y) (N.pullback x)
    (stackFiniteLocallyFree_trans N g) q
  dsimp only
  have hid : (Scheme.Modules.pullbackCongr (rfl : g.base = g.base)).app
      (N.pullback y).dual.obj = Iso.refl _ := rfl
  rw [← hp, bundleChartTransition_eq, hid, Iso.refl_trans]
  exact congrArg (fun k => k.left) e.symm

end HodgeAtoms.Stack
