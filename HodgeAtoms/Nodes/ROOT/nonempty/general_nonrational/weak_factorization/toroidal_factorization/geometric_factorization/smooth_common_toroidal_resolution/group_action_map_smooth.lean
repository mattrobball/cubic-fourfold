module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import HodgeAtoms.Nodes.def.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.shear

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ModObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- The action morphism of a smooth group scheme over `ℂ` on a scheme is smooth. -/
@[blueprint "group_action_map_smooth"]
theorem groupActionMap_smooth (G : Over 𝐒) [GrpObj G] [Smooth G.hom] {Y : Scheme} (y : Y ⟶ 𝐒)
    [ModObj G (Over.mk y)] : Smooth (γ[G, Over.mk y]).left := by
  rw [← shear_hom_snd, Over.comp_left, Over.snd_left]
  infer_instance

end HodgeAtoms
