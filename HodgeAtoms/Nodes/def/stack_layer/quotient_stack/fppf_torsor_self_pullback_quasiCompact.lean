module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api

/-!
# Quasi-compactness of the self fibre product projection of an fppf torsor

If `π : E ⟶ T` is an fppf `G`-torsor in `Over S` and `G ⟶ S` is quasi-compact, then the
second projection of the self fibre product `E ×_T E ⟶ E` is quasi-compact: the torsor map
identifies it, up to the isomorphism `G ×_S E ≅ E ×_T E`, with the second projection
`G ×_S E ⟶ E`, the base change of the quasi-compact morphism `G ⟶ S`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- If `π : E ⟶ T` is an fppf `G`-torsor in `Over S` with `G ⟶ S` quasi-compact, then the
second projection `E ×_T E ⟶ E` of the self fibre product of `π` is quasi-compact. -/
@[blueprint "def.stack_layer.quotient_stack.fppf_torsor_self_pullback_quasiCompact"]
theorem fppfTorsor_selfPullback_quasiCompact {G T E : Over S} [GrpObj G] [ModObj G E]
    (π : E ⟶ T) [IsFppfGTorsor (G := G) π] [QuasiCompact G.hom] :
    QuasiCompact (pullback.snd π.left π.left) := by
  have hπ : γ[G, E] ≫ π = snd G E ≫ π := IsFppfGTorsor.actOver
  haveI : IsIso (fppfTorsorMap π hπ) := IsFppfGTorsor.isTorsorIso
  have h2 := fppfTorsorMap_snd π hπ
  haveI hqc : QuasiCompact (snd G E).left := instQuasiCompactSndScheme G.hom E.hom
  have heq : pullback.snd π.left π.left
      = inv (fppfTorsorMap π hπ) ≫ (snd G E).left := by
    rw [← h2]
    simp
  rw [heq]
  infer_instance

end HodgeAtoms.Stack
