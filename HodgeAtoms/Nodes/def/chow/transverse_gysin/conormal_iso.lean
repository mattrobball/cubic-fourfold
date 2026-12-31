module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import StacksFrontier.Topology.Sheaves.Modules.LocallyFree
public import TauCeti.AlgebraicGeometry.NormalCone.Regular.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_cartesian_epi
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.EpiIso
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
import StacksFrontier.AlgebraicGeometry.Perfect.BottomRankChart
import StacksFrontier.AlgebraicGeometry.Chow.SubbundleTopChernClass

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

/-- The conormal sheaf of a regular immersion of codimension `d` is locally free of rank `d`. -/
theorem isFiniteLocallyFreeOfRank_conormal {U P : Scheme.{u}} {i : U ⟶ P} [IsImmersion i] {d : ℕ}
    (hi : i.IsRegularImmersion d) :
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} i.conormal.obj d := by
  refine (Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ d).1 ?_
  refine Stacks.AlgebraicGeometry.BottomRankStratum.isFiniteLocallyFreeOfRank_of_forall_exists_openImmersion
    _ d fun x => ?_
  obtain ⟨V, g, hg, hx, ⟨e⟩⟩ := hi.exists_pullback_conormal_iso_free x
  refine ⟨V, g, hg, hx, fun y => ⟨⊤, trivial, ?_⟩⟩
  let M : U.Modules := i.conormal.obj
  let e' : (Scheme.Modules.restrictFunctor g).obj M ≅ SheafOfModules.free (ULift.{u} (Fin d)) :=
    (Scheme.Modules.restrictFunctorIsoPullback g).app _ ≪≫ e
  exact ⟨(Scheme.Modules.restrictFunctor (⊤ : V.Opens).ι).mapIso e' ≪≫
    (Stacks.Modules.freeRestrictIso _ _).symm⟩

/-- **Conormal sheaves under a base change that keeps the codimension.** If a closed immersion and its base
change are both regular of codimension `d`, the conormal sheaf of the base change is the pullback of the
conormal sheaf. -/
theorem isIso_conormalCartesianMap_of_isRegularImmersion {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P} [IsClosedImmersion i] [IsClosedImmersion i']
    {d : ℕ} (hi : i.IsRegularImmersion d) (hi' : i'.IsRegularImmersion d) (sq : IsPullback i' g r i) :
    IsIso (conormalCartesianMap sq) := by
  have : Epi (conormalCartesianMap sq) := conormalCartesianMap_epi sq
  have := isFiniteLocallyFreeOfRank_conormal hi'
  have := isFiniteLocallyFreeOfRank_conormal hi
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback g).obj i.conormal.obj) d :=
    Stacks.Chow.isFiniteLocallyFreeOfRank_pullback_obj g (i.conormal.obj : U.Modules) d
  exact Stacks.AlgebraicGeometry.SheafOfModules.isIso_of_epi_of_isFiniteLocallyFreeOfRank _ d

end HodgeAtoms.Stack
