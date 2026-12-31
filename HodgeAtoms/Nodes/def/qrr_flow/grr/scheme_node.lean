module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_character
public import StacksFrontier.AlgebraicGeometry.Divisors.NormalSheaf
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_pull
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.«def».scheme_grr.character_iso
import HodgeAtoms.Nodes.«def».scheme_grr.line_classes
import HodgeAtoms.Nodes.«def».scheme_grr.line_vanishing
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.vector_bundle_dual_exact
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Sheaf

/-! # Bundles and pushforwards at the nodes, on schemes -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

/-- Proper pushforward along a map isomorphic to a composite. -/
theorem qrrFlowGRRPush_comp_iso {X Y Z : StackOver B₀} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
    (p : StackOver.Hom X Y) (q : StackOver.Hom Y Z) (pq : StackOver.Hom X Z)
    (h : Nonempty (((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left) ≫
        (show Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from q.left)) ≅
      (show X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from pq.left)))
    (hp : IsProperMorphismDMStacks hX hY p) (hq : IsProperMorphismDMStacks hY hZ q)
    (hpq : IsProperMorphismDMStacks hX hZ pq) (x : CH[X]) :
    qrrFlowGRRPush hX hZ pq hpq x = qrrFlowGRRPush hY hZ q hq (qrrFlowGRRPush hX hY p hp x) := by
  have e : qrrFlowGRRPush hX hZ pq hpq = qrrFlowGRRPush hY hZ q hq ∘ₗ qrrFlowGRRPush hX hY p hp := by
    refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun γ => ?_
    simp only [LinearMap.comp_apply]
    rw [qrrFlowGRRPush_lof, qrrFlowGRRPush_lof, qrrFlowGRRPush_lof,
      chowProperPushforward_comp_eq_of_iso hX hY hZ p q pq hp hq hpq h m]
    rfl
  exact LinearMap.congr_fun e x

/-- The projection formula for powers of a component of the Chern character. -/
theorem qrrFlowGRRPush_character_pow {X Y : StackOver B₀} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (f : StackOver.Hom X Y)
    (hf : IsProperMorphismDMStacks hX hY f) (E : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (l k : ℕ) (x : CH[X]) :
    qrrFlowGRRPush hX hY f hf ((qrrFlowGRRCharacterTotal hX (stackFiniteLocallyFree_pullback f.left E)
      r (stackFiniteLocallyFree_pullback_rank f.left E r hr) l ^ k) x) =
      (qrrFlowGRRCharacterTotal hY E r hr l ^ k) (qrrFlowGRRPush hX hY f hf x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      qrrFlowGRRPush_character, ih]

/-- The sheaf on `W` of a bundle pulled back along `p : W ⟶ Z` is the pulled back sheaf. -/
theorem qrrFlowGRRSchemeBundle_pull {W Z : Scheme.{0}} (p : W ⟶ Z)
    (F : StackFiniteLocallyFreeModule (schemeStack Z)) :
    Nonempty (((stackFiniteLocallyFree_pullback (schemeStackMap p) F).pullback
        ⟨W, ⟨⟨𝟙 W⟩⟩⟩).obj ≅ (Scheme.Modules.pullback p).obj (F.pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj) := by
  obtain ⟨k, hk⟩ := exists_schemeStack_arrow (𝟙 W ≫ p) (𝟙 Z) p (by simp)
  rw [stackFiniteLocallyFree_pullback_pullback (schemeStackMap p) F ⟨W, ⟨⟨𝟙 W⟩⟩⟩]

  exact ⟨(Scheme.Modules.isFiniteLocallyFree W).ι.mapIso (stackFiniteLocallyFree_trans F k).symm ≪≫
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj k.base (F.pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩)) ≪≫
      eqToIso (congrArg (fun f => (Scheme.Modules.pullback f).obj (F.pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj) hk)⟩

/-- The sheaf on `Z` of a bundle on the stack of `Z` is finite locally free. -/
theorem qrrFlowGRRSchemeBundle_free {Z : Scheme.{0}} (F : StackFiniteLocallyFreeModule (schemeStack Z)) :
    IsFiniteLocallyFree.{0, 0, 0} (F.pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj :=
  (Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff _).mp
    (SmoothAmbientConeGeometry.isFiniteLocallyFree_stacks_of_tauCeti
      (F.pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).property)

/-- The powers of the first Chern class of a line bundle `E` on the stack of a scheme, in terms of the
dual line on the scheme. -/
theorem qrrFlowGRRScheme_tangent (Z : Over B₀) [IsLocallyNoetherian Z.left] (s : Z.left ⟶ B₀)
    [LocallyOfFiniteType s] (h : Z.hom = s) (hZ : IsSeparatedDMFiniteType (schemeOverStack Z))
    (E : StackFiniteLocallyFreeModule (schemeOverStack Z).X)
    (hr : ∀ x t, (E.pullback x).rank t = 1) (L : Z.left.Modules)
    [IsFiniteLocallyFree.{0, 0, 0} L] [IsFiniteLocallyFreeOfRank.{0, 0, 0} L 1]
    (e : Nonempty (L ≅ dualSheaf (E.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj)) (k : ℕ)
    (z : CH[schemeOverStack Z]) :
    qrrFlowGRRScheme Z s h ((qrrFlowGRRCharacterTotal hZ E 1 hr 1 ^ k) z) =
      (-1 : ℚ) ^ k • (SchemeGRR.lineCap C₀ s L ^ k) (qrrFlowGRRScheme Z s h z) := by
  obtain ⟨e⟩ := e
  let N := (E.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj
  have hN : IsFiniteLocallyFree.{0, 0, 0} N := qrrFlowGRRSchemeBundle_free E
  have hd : IsFiniteLocallyFree.{0, 0, 0} (dualSheaf N) :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso e
  have one (w : CH[schemeOverStack Z]) :
      qrrFlowGRRScheme Z s h (qrrFlowGRRCharacterTotal hZ E 1 hr 1 w) =
        (-1 : ℚ) • SchemeGRR.lineCap C₀ s L (qrrFlowGRRScheme Z s h w) := by
    rw [SchemeGRR.lineCap_eq_chernCharacter, SchemeGRR.chernCharacter_iso C₀ s L (dualSheaf N) e 1,
      SchemeGRR.chernCharacter_dual C₀ s N 1, LinearMap.smul_apply, smul_smul]
    refine (qrrFlowGRRScheme_character Z s h hZ E 1 hr N ⟨Iso.refl _⟩ 1 w).trans ?_
    norm_num
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, one, ih, map_smul, smul_smul, pow_succ',
      mul_apply_eq_comp]

end HodgeAtoms
