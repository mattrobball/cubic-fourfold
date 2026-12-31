module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.fixed_source_smooth_differentials_affine_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.fixed_source_smooth_differentials_etale_pullback
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
  TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The relative differential sheaf of a smooth morphism of schemes is finite locally free. -/
@[blueprint "fixed_source_smooth_differentials_finite_locally_free"]
theorem schemeDifferentialPair_isFiniteLocallyFree {S Y : Scheme.{u}} (q : Y ⟶ S)
    [Smooth q] :
    Scheme.Modules.isFiniteLocallyFree Y (HodgeAtoms.schemeDifferentialPair q).1 := by
  classical
  let 𝒰 := S.affineCover.pullback₁ q
  apply (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback 𝒰
    (HodgeAtoms.schemeDifferentialPair q).1).mpr
  intro i
  haveI : IsOpenImmersion (S.affineCover.f i) := S.affineCover.map_prop i
  let p := S.affineCover.pullbackHom q i
  have hp : Smooth p := by
    change Smooth (pullback.snd q (S.affineCover.f i))
    infer_instance
  haveI : Smooth p := hp
  obtain ⟨e⟩ := HodgeAtoms.Stack.schemeDifferentialPair_pullback_etale_base q
    (S.affineCover.f i)
  have hlocal : Scheme.Modules.isFiniteLocallyFree (𝒰.X i)
      (HodgeAtoms.schemeDifferentialPair p).1 := by
    exact @HodgeAtoms.Stack.schemeDifferentialPair_isFiniteLocallyFree_affineBase
      _ _ _ p hp
  exact (Scheme.Modules.isFiniteLocallyFree (𝒰.X i)).prop_of_iso e.symm hlocal

end HodgeAtoms.Stack
