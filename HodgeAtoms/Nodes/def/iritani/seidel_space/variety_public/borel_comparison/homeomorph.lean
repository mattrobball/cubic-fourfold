module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.borel_comparison.vector
import TauCeti.Topology.Homeomorph.Quotient

public noncomputable section

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction
local notation "V" => (Units.nonZeroSubMul ℂ (Fin (1 + 1) → ℂ) : Type)

/-- For either generator the Seidel space is the first Borel model, with the
homeomorphism on the punctured plane accounting for the sign. -/
theorem seidelSpace_homeomorph_borelOne (k : ℤ) (hk : k = 1 ∨ k = -1)
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] :
    ∃ (e : SeidelVector ≃ₜ V) (g : SeidelSpace k Y ≃ₜ borelApproximation Y 1),
      e seidelZeroVector = (⟨seidelZeroVector.val, seidelZeroVector.property⟩ : V) ∧
      (∀ (s : ℂˣ) (v : SeidelVector), e (s • v) = (s ^ k : ℂˣ) • e v) ∧
      ∀ v y, g (seidelMk k v y) = TauCeti.BalancedProduct.mk ℂˣ (e v) y := by
  obtain ⟨e, he, hs⟩ := seidelVector_homeomorph_of_unit_weight k hk
  let a : SeidelVector ≃ₜ V := e
  have ha (s : ℂˣ) (v : SeidelVector) : a (s • v) = (s ^ k : ℂˣ) • a v := hs s v
  let r := @MulAction.orbitRel ℂˣ (SeidelVector × Y) _
    (@Prod.mulAction _ _ _ _ _ (cocharacterTwistAction k Y))
  let r' := @MulAction.orbitRel ℂˣ (V × Y) _
    (@Prod.mulAction _ _ _ _ (SubMulAction.mulAction (Units.nonZeroSubMul ℂ (Fin 2 → ℂ))) _)
  let b := a.prodCongr (Homeomorph.refl Y)
  have rel : ∀ x y, r x y ↔ r' (b x) (b y) := by
    rintro ⟨v, x⟩ ⟨w, y⟩
    constructor
    · rintro ⟨s, h⟩
      have hv : s • w = v := congrArg Prod.fst h
      have hx : (s ^ k : ℂˣ) • y = x := congrArg Prod.snd h
      exact ⟨s ^ k, Prod.ext ((ha s w).symm.trans (congrArg a hv)) hx⟩
    · rintro ⟨s, h⟩
      have hv : s • a w = a v := congrArg Prod.fst h
      have hx : s • y = x := congrArg Prod.snd h
      have hpow : (s ^ k : ℂˣ) ^ k = s := by rcases hk with rfl | rfl <;> simp
      refine ⟨s ^ k, Prod.ext ?_ ?_⟩
      · change (s ^ k : ℂˣ) • w = v
        apply a.injective
        rw [ha, hpow, hv]
      · change ((s ^ k : ℂˣ) ^ k) • y = x
        rw [hpow, hx]
  exact ⟨a, Homeomorph.Quotient.congr b rel, he, ha, fun v y => rfl⟩

end HodgeAtoms
