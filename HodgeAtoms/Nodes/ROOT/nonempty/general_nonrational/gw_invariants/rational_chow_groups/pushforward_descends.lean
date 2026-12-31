module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends_public.cyclePushforward_preservesRationalEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardCyclesInDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_proper_pushforward_comparison

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u


/-- Proper pushforward along an identity is the identity in both Chow presentations. -/
theorem chowProperPushforward_id (K : Type u) [Field K] (k : ℤ)
    {X : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    let idX := 𝟙 (StackOver.toOver X)
    let hid := dmStackProperIdentity X hX
    (rationalEquivalenceSubspace K _ hX k).mapQ (rationalEquivalenceSubspace K _ hX k)
      (cyclePushforward hX hX idX hid k)
      (Submodule.map_le_iff_le_comap.mp (cyclePushforward_preservesRationalEquivalence K k hX hX idX hid)) = LinearMap.id ∧
      chowProperPushforward K k hX hX idX hid = LinearMap.id := by
  intro idX hid
  have hcycle := (properCyclePushforwardFunctoriality X hX k).1 hid
  constructor
  · apply (rationalEquivalenceSubspace K X hX k).quot_hom_ext
    intro α
    change (rationalEquivalenceSubspace K X hX k).mkQ
      (cyclePushforward hX hX idX hid k α) = (rationalEquivalenceSubspace K X hX k).mkQ α
    rw [hcycle]
    rfl
  · apply LinearMap.ext
    intro x
    simp [chowProperPushforward, idX, hcycle]

/-- Proper pushforward preserves composition in both Chow presentations. -/
theorem chowProperPushforward_comp (K : Type u) [Field K] (k : ℤ)
    {X Y Z : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (p : StackOver.Hom X Y) (q : StackOver.Hom Y Z)
    (hp : IsProperMorphismDMStacks hX hY p) (hq : IsProperMorphismDMStacks hY hZ q) :
    let pq := (show X.toOver ⟶ Z.toOver from p ≫ q)
    let hpq : IsProperMorphismDMStacks hX hZ pq := dmStackProperComposition hX hY hZ p q hp hq
    (rationalEquivalenceSubspace K _ hX k).mapQ (rationalEquivalenceSubspace K _ hZ k)
      (cyclePushforward hX hZ pq hpq k)
      (Submodule.map_le_iff_le_comap.mp (cyclePushforward_preservesRationalEquivalence K k hX hZ pq hpq)) =
      ((rationalEquivalenceSubspace K _ hY k).mapQ (rationalEquivalenceSubspace K _ hZ k)
        (cyclePushforward hY hZ q hq k)
        (Submodule.map_le_iff_le_comap.mp (cyclePushforward_preservesRationalEquivalence K k hY hZ q hq))).comp
        ((rationalEquivalenceSubspace K _ hX k).mapQ (rationalEquivalenceSubspace K _ hY k)
          (cyclePushforward hX hY p hp k)
          (Submodule.map_le_iff_le_comap.mp (cyclePushforward_preservesRationalEquivalence K k hX hY p hp))) ∧
    chowProperPushforward K k hX hZ pq hpq =
      (chowProperPushforward K k hY hZ q hq).comp
        (chowProperPushforward K k hX hY p hp) := by
  intro pq hpq
  have hcycle : cyclePushforward hX hZ pq hpq k =
      (cyclePushforward hY hZ q hq k).comp (cyclePushforward hX hY p hp k) := by
    obtain ⟨D, X', Y', Z', sX', sY', sZ', hX', hY', hZ', f, g, hfB, hgB, _hfgB, _hidB, hf, hg,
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
  have hquot : (rationalEquivalenceSubspace K _ hX k).mapQ (rationalEquivalenceSubspace K _ hZ k)
    (cyclePushforward hX hZ pq hpq k)
    (Submodule.map_le_iff_le_comap.mp (cyclePushforward_preservesRationalEquivalence K k hX hZ pq hpq)) =
      ((rationalEquivalenceSubspace K _ hY k).mapQ (rationalEquivalenceSubspace K _ hZ k)
        (cyclePushforward hY hZ q hq k)
        (Submodule.map_le_iff_le_comap.mp (cyclePushforward_preservesRationalEquivalence K k hY hZ q hq))).comp
        ((rationalEquivalenceSubspace K _ hX k).mapQ (rationalEquivalenceSubspace K _ hY k)
          (cyclePushforward hX hY p hp k)
          (Submodule.map_le_iff_le_comap.mp (cyclePushforward_preservesRationalEquivalence K k hX hY p hp))) := by
    apply (rationalEquivalenceSubspace K X hX k).quot_hom_ext
    intro α
    change (rationalEquivalenceSubspace K Z hZ k).mkQ (cyclePushforward hX hZ pq hpq k α) =
      (rationalEquivalenceSubspace K Z hZ k).mkQ
        (cyclePushforward hY hZ q hq k (cyclePushforward hX hY p hp k α))
    rw [hcycle]
    rfl
  refine ⟨hquot, ?_⟩
  apply LinearMap.ext
  intro x
  simp [chowProperPushforward, hquot, LinearMap.comp_apply]


end HodgeAtoms.Stack
