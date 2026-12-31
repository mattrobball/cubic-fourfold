module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.comp_iso_chain
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.reduced_image_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.reduced_image_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.image_dimension_le
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_id
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_comp
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardCyclesInDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_proper_pushforward_comparison

/-!
# Functoriality of proper pushforward of rational cycles

New-layer restatement (stacks over `Spec K` for a field `K`, any universe `u`) of the old
`properCyclePushforwardFunctoriality` (stated there over `Spec ℂ` at universe 0; nothing in it uses
the complex numbers; the base field is the one of `cyclePushforward`).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- Proper pushforward of rational `k`-cycles on separated Deligne–Mumford stacks of finite type
over a field `K` is the identity for the identity morphism over `K`, and is compatible with
composition: `(p ≫ q)_* = q_* ∘ p_*` for proper morphisms `p : X ⟶ Y`, `q : Y ⟶ Z` over `K`. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality"]
theorem properCyclePushforwardFunctoriality {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (k : ℤ) :
    (∀ (hid : IsProperMorphismDMStacks hX hX (𝟙 (StackOver.toOver X))),
      cyclePushforward hX hX (𝟙 (StackOver.toOver X)) hid k = LinearMap.id) ∧
    ∀ (Y Z : StackOver (Spec (CommRingCat.of K)))
      (hY : IsDeligneMumford Y.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
      (hZ : IsDeligneMumford Z.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Z ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
      (p : StackOver.Hom X Y) (q : StackOver.Hom Y Z)
      (hp : IsProperMorphismDMStacks hX hY p) (hq : IsProperMorphismDMStacks hY hZ q)
      (hpq : IsProperMorphismDMStacks hX hZ (show X.toOver ⟶ Z.toOver from p ≫ q)),
      cyclePushforward hX hZ (show X.toOver ⟶ Z.toOver from p ≫ q) hpq k =
        (cyclePushforward hY hZ q hq k).comp (cyclePushforward hX hY p hp k) := by
  classical
  refine ⟨fun hid => ?_, fun Y Z hY hZ p q hp hq hpq => ?_⟩
  · obtain ⟨D, _, _, _, sX', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eX, _, _, _, _, _, φid, _, _, _, hφid, hid_eq, _, _, _, hpushid⟩ :=
      spaceProperPushforwardComparison hX hX hX (𝟙 (StackOver.toOver X))
        (𝟙 (StackOver.toOver X)) hid hid k
    have hφid' : φid = LinearMap.id :=
      LinearMap.ext fun β => by rw [hφid β]; exact hid_eq β
    apply LinearMap.ext fun α => eX.injective ?_
    rw [hpushid hid α]
    simp only [LinearMap.id_apply]
    have hmap : ∀ t : ℚ ⊗[ℤ] Stacks.AlgebraicGeometry.Space.CycleGroup D sX' k,
        TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) φid t = t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a β => simp [TensorProduct.map_tmul, LinearMap.congr_fun hφid' β]
      | add x y hx hy => simp [hx, hy]
    exact hmap _
  · obtain ⟨D, X', Y', Z', sX', sY', sZ', hX', hY', hZ', f, g, hfB, hgB, _hfgB, _hidB, hf, hg,
        _hfg, _hid, eX, eY, eZ, φf, φg, φfg, _φid, hφf, hφg, hφfg, _, _, hpushf, hpushg,
        hpushfg, _⟩ :=
      spaceProperPushforwardComparison hX hY hZ p q hp hq k
    have hlib := Stacks.AlgebraicGeometry.Space.properPushforwardInDimension_comp D sX' sY' sZ'
      hX' hY' hZ' f g hfB hgB hf hg k
    have hφ : φfg = φg.comp φf :=
      LinearMap.ext fun β => by
        simp only [LinearMap.comp_apply]
        rw [hφfg β, hφg (φf β), hφf β]; exact (hlib β).symm
    apply LinearMap.ext fun α => eZ.injective ?_
    simp only [LinearMap.comp_apply]
    rw [hpushfg hpq α, hpushg (cyclePushforward hX hY p hp k α), hpushf α]
    have hmap : ∀ t : ℚ ⊗[ℤ] Stacks.AlgebraicGeometry.Space.CycleGroup D sX' k,
        TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) φfg t =
          TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) φg
            (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) φf t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a β => simp [TensorProduct.map_tmul, LinearMap.congr_fun hφ β]
      | add x y hx hy => simp [hx, hy]
    exact hmap _

end HodgeAtoms.Stack
