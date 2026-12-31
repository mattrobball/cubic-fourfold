module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Analysis.Normed.Module.Ball.Action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Bundle
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

/-! The canonical projections of the existing finite Borel quotient for a trivial action.
Reference: Hatcher, Algebraic Topology, §4.D (products with projective space). -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_projection"]
def finiteModelProjection (F : Type u) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (n : ℕ) :
    borelApproximation F n ⟶ TopCat.of F :=
  TopCat.ofHom {
    toFun := TauCeti.MulAction.orbitRelQuotientLift Prod.snd (fun t p => htriv t p.2)
    continuous_toFun := TauCeti.continuous_orbitRelQuotientLift_iff.mpr continuous_snd }




end HodgeAtoms
