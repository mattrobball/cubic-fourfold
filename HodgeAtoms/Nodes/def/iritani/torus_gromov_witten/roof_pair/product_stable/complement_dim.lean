module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Pullback.OpenImmersion
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.complement_dimension.scheme_bound
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.Topology.KrullDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.ProperComplementExtension
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.AffineIntersection
import StacksFrontier.Topology.Dimension.Krull
import StacksFrontier.Topology.Dimension.UnionDimension

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Topology
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The complement of the product of two open immersions into schemes of finite type over a
field has codimension at least the smaller of the two codimensions. -/
theorem roofProduct_complement_topologicalKrullDim_le {K : Type u} [Field K]
    {m n c₁ c₂ : ℕ} {X Y U V : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    (hX : topologicalKrullDim X ≤ (m : WithBot ℕ∞))
    (hY : topologicalKrullDim Y ≤ (n : WithBot ℕ∞))
    (ε₁ : U ⟶ X) (ε₂ : V ⟶ Y) [IsOpenImmersion ε₁] [IsOpenImmersion ε₂]
    (f₁ : U ⟶ Spec (CommRingCat.of K)) (f₂ : V ⟶ Spec (CommRingCat.of K))
    (e₁ : f₁ ≫ 𝟙 _ = ε₁ ≫ f) (e₂ : f₂ ≫ 𝟙 _ = ε₂ ≫ g)
    (h₁ : topologicalKrullDim ((Set.range ⇑ε₁)ᶜ : Set X) + (c₁ : WithBot ℕ∞) ≤
      (m : WithBot ℕ∞))
    (h₂ : topologicalKrullDim ((Set.range ⇑ε₂)ᶜ : Set Y) + (c₂ : WithBot ℕ∞) ≤
      (n : WithBot ℕ∞)) :
    topologicalKrullDim
        ((Set.range ⇑(pullback.map f₁ f₂ f g ε₁ ε₂ (𝟙 _) e₁ e₂))ᶜ : Set _) +
      ((min c₁ c₂ : ℕ) : WithBot ℕ∞) ≤ ((m + n : ℕ) : WithBot ℕ∞) := by
  have hf₁ : f₁ = ε₁ ≫ f := by rw [← e₁, Category.comp_id]
  have hf₂ : f₂ = ε₂ ≫ g := by rw [← e₂, Category.comp_id]
  subst hf₁
  subst hf₂
  have hrange : Set.range ⇑(pullback.map (ε₁ ≫ f) (ε₂ ≫ g) f g ε₁ ε₂ (𝟙 _) e₁ e₂) =
      ⇑(pullback.fst f g) ⁻¹' Set.range ⇑ε₁ ∩
        ⇑(pullback.snd f g) ⁻¹' Set.range ⇑ε₂ := by
    have h := congrArg (fun U : (pullback f g).Opens => (U : Set ↥(pullback f g)))
      (Scheme.Pullback.opensRange_map f g ε₁ ε₂)
    rw [Scheme.Hom.coe_opensRange] at h
    simpa using h
  have hcompl : (Set.range ⇑(pullback.map (ε₁ ≫ f) (ε₂ ≫ g) f g ε₁ ε₂ (𝟙 _) e₁ e₂))ᶜ =
      ⇑(pullback.fst f g) ⁻¹' (Set.range ⇑ε₁)ᶜ ∪
        ⇑(pullback.snd f g) ⁻¹' (Set.range ⇑ε₂)ᶜ := by
    rw [hrange]
    ext x
    simp [Set.mem_preimage]
  have hclosed₁ : IsClosed ((Set.range ⇑ε₁)ᶜ : Set X) :=
    ε₁.isOpenEmbedding.isOpen_range.isClosed_compl
  have hclosed₂ : IsClosed ((Set.range ⇑ε₂)ᶜ : Set Y) :=
    ε₂.isOpenEmbedding.isOpen_range.isClosed_compl
  obtain ⟨Z₁, ι₁, hι₁, hr₁raw⟩ := Stacks.AlgebraicGeometry.exists_isClosedImmersion_range_eq _
    hclosed₁
  obtain ⟨Z₂, ι₂, hι₂, hr₂raw⟩ := Stacks.AlgebraicGeometry.exists_isClosedImmersion_range_eq _
    hclosed₂
  have hr₁ : Set.range ⇑ι₁ = (Set.range ⇑ε₁)ᶜ := hr₁raw
  have hr₂ : Set.range ⇑ι₂ = (Set.range ⇑ε₂)ᶜ := hr₂raw
  have hpiece₂ : topologicalKrullDim
        (⇑(pullback.snd f g) ⁻¹' (Set.range ⇑ε₂)ᶜ : Set _) +
      ((min c₁ c₂ : ℕ) : WithBot ℕ∞) ≤ ((m + n : ℕ) : WithBot ℕ∞) := by
    by_cases hE : IsEmpty ((Set.range ⇑ε₂)ᶜ : Set Y)
    · have hEe : IsEmpty (⇑(pullback.snd f g) ⁻¹' (Set.range ⇑ε₂)ᶜ : Set _) :=
        ⟨fun x => hE.false ⟨_, x.2⟩⟩
      rw [(Stacks.topologicalKrullDim_eq_bot_iff_isEmpty _).mpr hEe]
      simp
    · have hne : topologicalKrullDim ((Set.range ⇑ε₂)ᶜ : Set Y) ≠ ⊥ :=
        fun h => hE ((Stacks.topologicalKrullDim_eq_bot_iff_isEmpty _).mp h)
      obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.mp hne
      have hxle : x ≤ (n : ℕ∞) := by
        have h := h₂
        rw [← hx] at h
        have hle : (x : WithBot ℕ∞) ≤ (x : WithBot ℕ∞) + (c₂ : WithBot ℕ∞) := by
          have h2 : (x : WithBot ℕ∞) ≤ (((x + (c₂ : ℕ∞) : ℕ∞)) : WithBot ℕ∞) :=
            WithBot.coe_le_coe.mpr le_self_add
          push_cast at h2
          exact h2
        have hle2 := le_trans hle h
        exact_mod_cast hle2
      have hxt : x ≠ ⊤ := by
        intro hx'
        rw [hx'] at hxle
        exact ENat.natCast_ne_top _ (top_le_iff.mp hxle)
      obtain ⟨k₂, hk₂⟩ : ∃ k : ℕ, x = k := ⟨x.toNat, (ENat.natCast_toNat hxt).symm⟩
      have hk₂c : k₂ + c₂ ≤ n := by
        have h := h₂
        rw [← hx, hk₂] at h
        exact_mod_cast h
      have hk₂le : topologicalKrullDim ((Set.range ⇑ε₂)ᶜ : Set Y) ≤
          ((n - c₂ : ℕ) : WithBot ℕ∞) := by
        rw [← hx, hk₂]
        have hkk : (k₂ : ℕ∞) ≤ ((n - c₂ : ℕ) : ℕ∞) := by
          exact_mod_cast (by omega : k₂ ≤ n - c₂)
        exact WithBot.coe_le_coe.mpr hkk
      haveI : LocallyOfFiniteType (ι₂ ≫ g) := inferInstance
      haveI : RelativeDimensionLE (n - c₂) (ι₂ ≫ g) := by
        rw [relativeDimensionLE_iff_topologicalKrullDim_preimage_le]
        intro y
        calc topologicalKrullDim (⇑(ι₂ ≫ g) ⁻¹' {y} : Set Z₂)
            ≤ topologicalKrullDim Z₂ := topologicalKrullDim_subspace_le _ _
          _ = topologicalKrullDim ((Set.range ⇑ε₂)ᶜ : Set Y) := by
              rw [← hr₂]
              exact (topologicalKrullDim_range_of_isPreimmersion ι₂).symm
          _ ≤ ((n - c₂ : ℕ) : WithBot ℕ∞) := hk₂le
      have hle : topologicalKrullDim (⇑(pullback.snd f g) ⁻¹' Set.range ⇑ι₂ : Set _) ≤
          topologicalKrullDim X + ((n - c₂ : ℕ) : WithBot ℕ∞) :=
        krullDim_preimage_snd_le f inferInstance f g ι₂ (n - c₂)
      rw [hr₂] at hle
      have hmin : (((min c₁ c₂ : ℕ) : WithBot ℕ∞)) ≤ (c₂ : WithBot ℕ∞) := by
        exact_mod_cast Nat.min_le_right c₁ c₂
      calc topologicalKrullDim (⇑(pullback.snd f g) ⁻¹' (Set.range ⇑ε₂)ᶜ : Set _) +
            ((min c₁ c₂ : ℕ) : WithBot ℕ∞)
          ≤ (topologicalKrullDim X + ((n - c₂ : ℕ) : WithBot ℕ∞)) + (c₂ : WithBot ℕ∞) :=
            add_le_add hle hmin
        _ ≤ ((m + n : ℕ) : WithBot ℕ∞) := by
            have hcast : (((n - c₂ : ℕ) : WithBot ℕ∞)) + (c₂ : WithBot ℕ∞) ≤
                (n : WithBot ℕ∞) := by
              rw [← Nat.cast_add]
              exact_mod_cast (by omega : (n - c₂) + c₂ ≤ n)
            calc (topologicalKrullDim X + ((n - c₂ : ℕ) : WithBot ℕ∞)) + (c₂ : WithBot ℕ∞)
                = topologicalKrullDim X + (((n - c₂ : ℕ) : WithBot ℕ∞) + (c₂ : WithBot ℕ∞)) :=
                  add_assoc _ _ _
              _ ≤ (m : WithBot ℕ∞) + (n : WithBot ℕ∞) := add_le_add hX hcast
              _ = ((m + n : ℕ) : WithBot ℕ∞) := by push_cast; ring
  have hpiece₁ : topologicalKrullDim
        (⇑(pullback.fst f g) ⁻¹' (Set.range ⇑ε₁)ᶜ : Set _) +
      ((min c₁ c₂ : ℕ) : WithBot ℕ∞) ≤ ((m + n : ℕ) : WithBot ℕ∞) := by
    by_cases hE : IsEmpty ((Set.range ⇑ε₁)ᶜ : Set X)
    · have hEe : IsEmpty (⇑(pullback.fst f g) ⁻¹' (Set.range ⇑ε₁)ᶜ : Set _) :=
        ⟨fun x => hE.false ⟨_, x.2⟩⟩
      rw [(Stacks.topologicalKrullDim_eq_bot_iff_isEmpty _).mpr hEe]
      simp
    · have hne : topologicalKrullDim ((Set.range ⇑ε₁)ᶜ : Set X) ≠ ⊥ :=
        fun h => hE ((Stacks.topologicalKrullDim_eq_bot_iff_isEmpty _).mp h)
      obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.mp hne
      have hxle : x ≤ (m : ℕ∞) := by
        have h := h₁
        rw [← hx] at h
        have hle : (x : WithBot ℕ∞) ≤ (x : WithBot ℕ∞) + (c₁ : WithBot ℕ∞) := by
          have h2 : (x : WithBot ℕ∞) ≤ (((x + (c₁ : ℕ∞) : ℕ∞)) : WithBot ℕ∞) :=
            WithBot.coe_le_coe.mpr le_self_add
          push_cast at h2
          exact h2
        have hle2 := le_trans hle h
        exact_mod_cast hle2
      have hxt : x ≠ ⊤ := by
        intro hx'
        rw [hx'] at hxle
        exact ENat.natCast_ne_top _ (top_le_iff.mp hxle)
      obtain ⟨k₁, hk₁⟩ : ∃ k : ℕ, x = k := ⟨x.toNat, (ENat.natCast_toNat hxt).symm⟩
      have hk₁c : k₁ + c₁ ≤ m := by
        have h := h₁
        rw [← hx, hk₁] at h
        exact_mod_cast h
      have hk₁le : topologicalKrullDim ((Set.range ⇑ε₁)ᶜ : Set X) ≤
          ((m - c₁ : ℕ) : WithBot ℕ∞) := by
        rw [← hx, hk₁]
        have hkk : (k₁ : ℕ∞) ≤ ((m - c₁ : ℕ) : ℕ∞) := by
          exact_mod_cast (by omega : k₁ ≤ m - c₁)
        exact WithBot.coe_le_coe.mpr hkk
      haveI : LocallyOfFiniteType (ι₁ ≫ f) := inferInstance
      haveI : RelativeDimensionLE (m - c₁) (ι₁ ≫ f) := by
        rw [relativeDimensionLE_iff_topologicalKrullDim_preimage_le]
        intro y
        calc topologicalKrullDim (⇑(ι₁ ≫ f) ⁻¹' {y} : Set Z₁)
            ≤ topologicalKrullDim Z₁ := topologicalKrullDim_subspace_le _ _
          _ = topologicalKrullDim ((Set.range ⇑ε₁)ᶜ : Set X) := by
              rw [← hr₁]
              exact (topologicalKrullDim_range_of_isPreimmersion ι₁).symm
          _ ≤ ((m - c₁ : ℕ) : WithBot ℕ∞) := hk₁le
      have hle : topologicalKrullDim (⇑(pullback.snd g f) ⁻¹' Set.range ⇑ι₁ : Set _) ≤
          topologicalKrullDim Y + ((m - c₁ : ℕ) : WithBot ℕ∞) :=
        krullDim_preimage_snd_le g inferInstance g f ι₁ (m - c₁)
      rw [hr₁] at hle
      have htrans : topologicalKrullDim
            (⇑(pullback.fst f g) ⁻¹' (Set.range ⇑ε₁)ᶜ : Set _) =
          topologicalKrullDim
            (⇑(pullback.snd g f) ⁻¹' (Set.range ⇑ε₁)ᶜ : Set _) := by
        have heq : ⇑(pullback.fst f g) ⁻¹' (Set.range ⇑ε₁)ᶜ =
            ⇑(pullbackSymmetry f g).hom ⁻¹'
              (⇑(pullback.snd g f) ⁻¹' (Set.range ⇑ε₁)ᶜ) := by
          ext x
          simp only [Set.mem_preimage]
          have hcomp : ⇑(pullback.snd g f) (⇑(pullbackSymmetry f g).hom x) =
              ⇑(pullback.fst f g) x := by
            rw [← Scheme.Hom.comp_apply, pullbackSymmetry_hom_comp_snd]
          rw [hcomp]
        rw [heq]
        exact Stacks.AlgebraicGeometry.topologicalKrullDim_preimage_of_homeomorph
          (pullbackSymmetry f g).hom.homeomorph _
      have hmin : (((min c₁ c₂ : ℕ) : WithBot ℕ∞)) ≤ (c₁ : WithBot ℕ∞) := by
        exact_mod_cast Nat.min_le_left c₁ c₂
      calc topologicalKrullDim (⇑(pullback.fst f g) ⁻¹' (Set.range ⇑ε₁)ᶜ : Set _) +
            ((min c₁ c₂ : ℕ) : WithBot ℕ∞)
          ≤ (topologicalKrullDim Y + ((m - c₁ : ℕ) : WithBot ℕ∞)) + (c₁ : WithBot ℕ∞) :=
            add_le_add (htrans ▸ hle) hmin
        _ ≤ ((m + n : ℕ) : WithBot ℕ∞) := by
            have hcast : (((m - c₁ : ℕ) : WithBot ℕ∞)) + (c₁ : WithBot ℕ∞) ≤
                (m : WithBot ℕ∞) := by
              rw [← Nat.cast_add]
              exact_mod_cast (by omega : (m - c₁) + c₁ ≤ m)
            calc (topologicalKrullDim Y + ((m - c₁ : ℕ) : WithBot ℕ∞)) + (c₁ : WithBot ℕ∞)
                = topologicalKrullDim Y + (((m - c₁ : ℕ) : WithBot ℕ∞) + (c₁ : WithBot ℕ∞)) :=
                  add_assoc _ _ _
              _ ≤ (n : WithBot ℕ∞) + (m : WithBot ℕ∞) := add_le_add hY hcast
              _ = ((m + n : ℕ) : WithBot ℕ∞) := by push_cast; ring
  rw [hcompl]
  have hcl₁ : IsClosed (⇑(pullback.fst f g) ⁻¹' (Set.range ⇑ε₁)ᶜ : Set _) :=
    hclosed₁.preimage (pullback.fst f g).continuous
  have hcl₂ : IsClosed (⇑(pullback.snd f g) ⁻¹' (Set.range ⇑ε₂)ᶜ : Set _) :=
    hclosed₂.preimage (pullback.snd f g).continuous
  have hunion := Stacks.topologicalKrullDim_union_le hcl₁ hcl₂
  have hmax : max (topologicalKrullDim
        (⇑(pullback.fst f g) ⁻¹' (Set.range ⇑ε₁)ᶜ : Set _))
      (topologicalKrullDim
        (⇑(pullback.snd f g) ⁻¹' (Set.range ⇑ε₂)ᶜ : Set _)) +
      ((min c₁ c₂ : ℕ) : WithBot ℕ∞) ≤ ((m + n : ℕ) : WithBot ℕ∞) := by
    rcases le_total (topologicalKrullDim
        (⇑(pullback.fst f g) ⁻¹' (Set.range ⇑ε₁)ᶜ : Set _))
      (topologicalKrullDim
        (⇑(pullback.snd f g) ⁻¹' (Set.range ⇑ε₂)ᶜ : Set _)) with h | h
    · rw [max_eq_right h]; exact hpiece₂
    · rw [max_eq_left h]; exact hpiece₁
  exact le_trans (add_le_add hunion (le_refl _)) hmax

end HodgeAtoms.Stack
