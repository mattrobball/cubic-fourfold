module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Separatedness of the projection of an fppf torsor over a separated group

If `π : E ⟶ T` is an fppf `G`-torsor in `Over S` and `G ⟶ S` is separated, then the
underlying morphism `π.left : E ⟶ T` is separated. No separatedness assumption on any
other morphism is made: the torsor map identifies the second projection of the self fibre
product `E ×_T E ⟶ E` with the base change `G ×_S E ⟶ E` of `G ⟶ S`, and the diagonal
`E ⟶ E ×_T E` is a section of that separated projection, hence a closed immersion.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- If `π : E ⟶ T` is an fppf `G`-torsor in `Over S` with `G ⟶ S` separated, then the
underlying morphism `π.left` is separated. -/
@[blueprint "def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.fppf_torsor_projection_separated"]
theorem fppfTorsor_projection_isSeparated {G T E : Over S} [GrpObj G] [ModObj G E]
    (π : E ⟶ T) [IsFppfGTorsor (G := G) π] [IsSeparated G.hom] :
    IsSeparated π.left := by
  have hπ : γ[G, E] ≫ π = snd G E ≫ π := IsFppfGTorsor.actOver
  haveI : IsIso (fppfTorsorMap π hπ) := IsFppfGTorsor.isTorsorIso
  have h2 := fppfTorsorMap_snd π hπ
  haveI hsep : IsSeparated (snd G E).left := IsSeparated.instSndScheme G.hom E.hom
  have heq : pullback.snd π.left π.left
      = inv (fppfTorsorMap π hπ) ≫ (snd G E).left := by
    rw [← h2]
    simp
  haveI hsep2 : IsSeparated (pullback.snd π.left π.left) := by
    rw [heq]
    infer_instance
  have hdiag : pullback.diagonal π.left ≫ pullback.snd π.left π.left = 𝟙 E.left :=
    pullback.diagonal_snd π.left
  haveI : IsClosedImmersion (pullback.diagonal π.left) :=
    AlgebraicGeometry.Scheme.Hom.isClosedImmersion_of_comp_eq_id _ hdiag
  exact ⟨inferInstance⟩

end HodgeAtoms.Stack
