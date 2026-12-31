module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_divisor_helpers
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- If a global section is represented by the generator of the dense trivialization `e` on the
whole open `U` (equivalently its rational function on `U` is `1`) and has coordinate `r` in a
local trivialization `t` near `x`, then the inverse transition rational function of `t` and `e`
at `x` is the germ of `r`. -/
theorem inv_trivializationGeneratorRationalUnit_eq_germ_coordinate
    {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W]
    (M : W.Modules) [SheafOfModules.isInvertible W M]
    {U V : W.Opens}
    (e : _root_.SheafOfModules.free (R := W.ringCatSheaf.over U) PUnit ≅ M.over U)
    (hU : Dense (U : Set W)) [Nonempty U]
    [Nonempty V]
    (t : _root_.SheafOfModules.free (R := W.ringCatSheaf.over V) PUnit ≅ M.over V)
    (σ : Γ(M, ⊤))
    (hσ : Scheme.Modules.rationalFunction M e hU U
      (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op σ) = 1)
    (r : Γ(W, V))
    (hr : M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ =
      r • M.presheaf.map (𝟙 V).op (Scheme.Modules.trivializationGenerator M t))
    {x : W} (hxV : x ∈ V) :
    ((Scheme.Modules.trivializationGeneratorRationalUnit M e hU t :
        W.functionFieldˣ) : W.functionField)⁻¹ =
      algebraMap (W.presheaf.stalk x) W.functionField (W.presheaf.germ V x hxV r) := by
  have hratV : Scheme.Modules.rationalFunction M e hU V
      (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ) = 1 := by
    haveI : Nonempty (V ⊓ U : W.Opens) :=
      TopologicalSpace.Opens.nonempty_coeSort.mpr
        (hU.inter_open_nonempty V V.isOpen
          (TopologicalSpace.Opens.nonempty_coeSort.mp (inferInstance : Nonempty V)))
    let iV : V ⊓ U ⟶ V := homOfLE inf_le_left
    let iU : V ⊓ U ⟶ U := homOfLE inf_le_right
    have h1 := Scheme.Modules.rationalFunction_map M e hU iV
      (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ)
    have h2 := Scheme.Modules.rationalFunction_map M e hU iU
      (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op σ)
    have hsec :
        M.presheaf.map iV.op
            (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ) =
          M.presheaf.map iU.op
            (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op σ) := by
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      congr 2
    rw [← hsec, hσ] at h2
    exact h1.symm.trans h2
  have hrw := congrArg (Scheme.Modules.rationalFunction M e hU V) hr
  rw [hratV, Scheme.Modules.rationalFunction_smul, Scheme.Modules.rationalFunction_map,
    ← Scheme.Modules.coe_trivializationGeneratorRationalUnit] at hrw
  have hprod :
      W.germToFunctionField V r *
        (Scheme.Modules.trivializationGeneratorRationalUnit M e hU t : W.functionField) = 1 := by
    simpa using hrw.symm
  have hG_ne : (Scheme.Modules.trivializationGeneratorRationalUnit M e hU t :
      W.functionField) ≠ 0 := Units.ne_zero _
  have hinv : (Scheme.Modules.trivializationGeneratorRationalUnit M e hU t :
      W.functionField)⁻¹ = W.germToFunctionField V r := by
    rw [eq_comm]
    exact eq_inv_of_mul_eq_one_left hprod
  rw [Scheme.algebraMap_germ_eq_germToFunctionField W (U := V) hxV r]
  exact hinv

