module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.group_action_map_smooth
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Smooth

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ModObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- Let `Y` be a scheme over `C` with a `G_m`-action. The action morphism `G_m × Y → Y` is
smooth. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.action_map_smooth"]
theorem actionMap_smooth {Y : Scheme} (y : Y ⟶ 𝐒) [ModObj 𝐆 (Over.mk y)] :
    Smooth (γ[𝐆, Over.mk y]).left := by
  have : Smooth 𝐆.hom :=
    (TauCeti.DiagonalizableGroup.smooth_groupScheme_iff ℂ 1 _).mpr fun g hg => by simpa using hg
  exact groupActionMap_smooth 𝐆 y

end HodgeAtoms
