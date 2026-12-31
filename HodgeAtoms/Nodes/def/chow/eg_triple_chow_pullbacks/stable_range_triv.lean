module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Topology.KrullDimension
import StacksFrontier.Topology.Dimension.Krull
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.StructureSheafIsoNearSpecialFibreTransport
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-! # Relative dimension of the closed complement of a trivialized open part

Let `V` be a scheme of finite type over a field `K` with an open subscheme `U_b` whose closed
complement has dimension at most `n - c`. Let `E → B` be a morphism of schemes with an open part
`Ω ⊆ E` and closed complement `Z`, and let `U → B` be surjective. If `E ×_B U ≅ V ×_K U` over `U`,
carrying the preimage of `Ω` onto the preimage of `U_b`, then `Z → B` has relative dimension at
most `n - c`, and `Z` is empty when `n < c`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A space `X` with `dim X + c ≤ n` is empty when `n < c`, and has dimension at most `n - c`. -/
private lemma egCompl_dim {X : Type*} [TopologicalSpace X] {n c : ℕ}
    (h : topologicalKrullDim X + (c : WithBot ℕ∞) ≤ (n : WithBot ℕ∞)) :
    (n < c → IsEmpty X) ∧ topologicalKrullDim X ≤ ((n - c : ℕ) : WithBot ℕ∞) := by
  by_cases hbot : topologicalKrullDim X = ⊥
  · exact ⟨fun _ => (Stacks.topologicalKrullDim_eq_bot_iff_isEmpty X).mp hbot, hbot ▸ bot_le⟩
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hbot
  rw [← he] at h ⊢
  by_cases htop : e = ⊤
  · subst htop
    rw [← WithBot.coe_natCast, ← WithBot.coe_natCast, ← WithBot.coe_add, WithBot.coe_le_coe,
      top_add, top_le_iff] at h
    exact absurd h (ENat.natCast_ne_top n)
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp htop
  have hm : m + c ≤ n := by exact_mod_cast h
  refine ⟨fun hlt => by omega, ?_⟩
  rw [← WithBot.coe_natCast, WithBot.coe_le_coe]
  exact_mod_cast (show m ≤ n - c by omega)

/-- In `V ×_K U` over `U`, the points over `u ∈ U` lying over a closed set `C ⊆ V` form a space of
dimension at most `dim C`. -/
private lemma egFibre_closed_preimage_dim {K : Type u} [Field K]
    (V : Over (Spec (CommRingCat.of K))) [LocallyOfFiniteType V.hom]
    {U : Scheme.{u}} (s : U ⟶ Spec (CommRingCat.of K)) (u : U)
    (C : TopologicalSpace.Closeds V.left) :
    topologicalKrullDim ((pullback.snd V.hom s).base ⁻¹' {u} ∩
      (pullback.fst V.hom s).base ⁻¹' (C : Set V.left) : Set _) ≤ topologicalKrullDim C := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ, Spec.map ψ = U.fromSpecResidueField u ≫ s := ⟨_, Spec.map_preimage _⟩
  let eF := pullbackLeftPullbackSndIso V.hom s (U.fromSpecResidueField u)
  let Tset := (pullback.fst V.hom (U.fromSpecResidueField u ≫ s)).base ⁻¹' (C : Set V.left)
  have h1 : ∀ y : (pullback (pullback.snd V.hom s) (U.fromSpecResidueField u) : Scheme.{u}),
      (pullback.fst V.hom (U.fromSpecResidueField u ≫ s)).base (eF.hom.base y) =
        (pullback.fst V.hom s).base
          ((pullback.fst (pullback.snd V.hom s) (U.fromSpecResidueField u)).base y) := fun y => by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullbackLeftPullbackSndIso_hom_fst]
  let A := ((pullback.snd V.hom s).base ⁻¹' {u} ∩
      (pullback.fst V.hom s).base ⁻¹' (C : Set V.left) : Set _)
  let g : A → (pullback V.hom (U.fromSpecResidueField u ≫ s) : Scheme.{u}) :=
    eF.hom.base ∘ ((pullback.snd V.hom s).fiberHomeo u).symm ∘
      Set.inclusion Set.inter_subset_left
  have hg : ∀ x, g x ∈ Tset := fun x => by
    have h2 : (pullback.fst (pullback.snd V.hom s) (U.fromSpecResidueField u)).base
        (((pullback.snd V.hom s).fiberHomeo u).symm (Set.inclusion Set.inter_subset_left x)) =
        x.1 :=
      Scheme.Hom.fiberι_fiberHomeo_symm _ _ _
    have h3 := h1 (((pullback.snd V.hom s).fiberHomeo u).symm
      (Set.inclusion Set.inter_subset_left x))
    rw [h2] at h3
    have h4 : x.1 ∈ (pullback.fst V.hom s).base ⁻¹' (C : Set V.left) :=
      Set.mem_of_mem_inter_right x.2
    rw [Set.mem_preimage, ← h3] at h4
    exact h4
  let φ : A → Tset := Set.codRestrict g Tset hg
  have hφ : Topology.IsEmbedding φ := by
    refine Topology.IsEmbedding.codRestrict ?_ _ _
    refine (Scheme.homeoOfIso eF).isEmbedding.comp ?_
    refine ((pullback.snd V.hom s).fiberHomeo u).symm.isEmbedding.comp ?_
    exact Topology.IsEmbedding.inclusion Set.inter_subset_left
  calc topologicalKrullDim ((pullback.snd V.hom s).base ⁻¹' {u} ∩
        (pullback.fst V.hom s).base ⁻¹' (C : Set V.left) : Set _)
      ≤ topologicalKrullDim Tset := hφ.isInducing.topologicalKrullDim_le
    _ = topologicalKrullDim C := by
        let _ : Algebra K (U.residueField u) := ψ.hom.toAlgebra
        change topologicalKrullDim ((pullback.fst V.hom (U.fromSpecResidueField u ≫ s)).base ⁻¹'
          (C : Set V.left)) = _
        rw [← hψ]
        exact TauCeti.AlgebraicGeometry.topologicalKrullDim_preimage_pullback_fst_eq_of_field
          (U.residueField u) V C

/-- If `E ×_B U ≅ V ×_K U` over a surjection `U → B`, matching the preimage of an open part
`Ω ⊆ E` with the preimage of an open `U_b ⊆ V` whose closed complement has dimension at most
`n - c`, then the closed complement `Z` of `Ω` has relative dimension at most `n - c` over `B`,
and is empty when `n < c`. -/
theorem eg_closed_complement_relDim {K : Type u} [Field K] {n c : ℕ}
    (V : Over (Spec (CommRingCat.of K))) [LocallyOfFiniteType V.hom]
    {U_b : Scheme.{u}} (ε : U_b ⟶ V.left) [IsOpenImmersion ε]
    (hcod : topologicalKrullDim ((Set.range ε)ᶜ : Set V.left) + (c : WithBot ℕ∞) ≤
      (n : WithBot ℕ∞))
    {B U E Ω Z : Scheme.{u}} (π : U ⟶ B) [Surjective π] (s : U ⟶ Spec (CommRingCat.of K))
    (π_E : E ⟶ B) (ι_Ω : Ω ⟶ E) (ι_Z : Z ⟶ E) [IsClosedImmersion ι_Z]
    [LocallyOfFiniteType (ι_Z ≫ π_E)]
    (hZ : Set.range ι_Z = (Set.range ι_Ω)ᶜ)
    (e : (pullback π_E π : Scheme.{u}) ≅ pullback V.hom s)
    (he_snd : e.hom ≫ pullback.snd V.hom s = pullback.snd π_E π)
    (he_open : e.hom.base '' ((pullback.fst π_E π).base ⁻¹' Set.range ι_Ω) =
      (pullback.fst V.hom s).base ⁻¹' Set.range ε) :
    (n < c → IsEmpty Z) ∧ RelativeDimensionLE (n - c) (ι_Z ≫ π_E) := by
  obtain ⟨hempty, hdimC⟩ := egCompl_dim hcod
  let C : TopologicalSpace.Closeds V.left := ⟨(Set.range ε)ᶜ, ε.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  -- `Z' = Z ×_B U` as a closed subscheme of `E ×_B U`
  let ι' : (pullback (ι_Z ≫ π_E) π : Scheme.{u}) ⟶ pullback π_E π :=
    pullback.lift (pullback.fst _ _ ≫ ι_Z) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have hι'_fst : ι' ≫ pullback.fst π_E π = pullback.fst (ι_Z ≫ π_E) π ≫ ι_Z :=
    pullback.lift_fst _ _ _
  have hι'_snd : ι' ≫ pullback.snd π_E π = pullback.snd (ι_Z ≫ π_E) π :=
    pullback.lift_snd _ _ _
  have hpb : IsPullback ι' (pullback.fst (ι_Z ≫ π_E) π) (pullback.fst π_E π) ι_Z :=
    IsPullback.of_right (by rw [hι'_snd]; exact (IsPullback.of_hasPullback (ι_Z ≫ π_E) π).flip)
      hι'_fst (IsPullback.of_hasPullback π_E π).flip
  have : IsClosedImmersion ι' := MorphismProperty.of_isPullback hpb.flip ‹IsClosedImmersion ι_Z›
  let j := ι' ≫ e.hom
  have hj_emb : Topology.IsEmbedding j.base := j.isClosedEmbedding.isEmbedding
  have hj_snd : j ≫ pullback.snd V.hom s = pullback.snd (ι_Z ≫ π_E) π := by
    simp only [j, Category.assoc, he_snd, hι'_snd]
  have hrange_ι' : Set.range ι'.base = (pullback.fst π_E π).base ⁻¹' Set.range ι_Z.base := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨(pullback.fst (ι_Z ≫ π_E) π).base q, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hι'_fst]
    · rintro ⟨z, hz⟩
      obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback z p hz
      refine ⟨hpb.flip.isoPullback.inv.base w, ?_⟩
      rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_snd]
      exact hw
  have hrange_j : Set.range j.base = (pullback.fst V.hom s).base ⁻¹' (C : Set V.left) := by
    have hbij : Function.Bijective e.hom.base := (Scheme.homeoOfIso e).bijective
    have hj_range : Set.range j.base = e.hom.base '' Set.range ι'.base := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨ι'.base z, ⟨z, rfl⟩, (Scheme.Hom.comp_apply ι' e.hom z).symm⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨z, Scheme.Hom.comp_apply ι' e.hom z⟩
    rw [hj_range, hrange_ι', hZ, Set.preimage_compl, Set.image_compl_eq hbij, he_open,
      ← Set.preimage_compl]
    rfl
  have hsurj : Surjective (pullback.fst (ι_Z ≫ π_E) π) := inferInstance
  refine ⟨fun hlt => ?_, ⟨fun x => ?_⟩⟩
  · have hC : IsEmpty (C : Set V.left) := hempty hlt
    refine ⟨fun z => ?_⟩
    obtain ⟨w, -⟩ := hsurj.surj z
    have hw : j.base w ∈ Set.range j.base := ⟨w, rfl⟩
    rw [hrange_j] at hw
    exact hC.false ⟨_, hw⟩
  · obtain ⟨u, rfl⟩ := Surjective.surj (f := π) x
    refine Stacks.AlgebraicGeometry.TopDegreeBaseChange.topologicalKrullDim_fiber_le_of_isPullback'
      (IsPullback.of_hasPullback (ι_Z ≫ π_E) π) (n - c) u ?_
    rw [((pullback.snd (ι_Z ≫ π_E) π).fiberHomeo u).isHomeomorph.topologicalKrullDim_eq]
    let T := ((pullback.snd V.hom s).base ⁻¹' {u} ∩
          (pullback.fst V.hom s).base ⁻¹' (C : Set V.left) : Set _)
    have hT : ∀ z : ((pullback.snd (ι_Z ≫ π_E) π).base ⁻¹' {u} : Set _),
        (j.base ∘ Subtype.val) z ∈ T := fun z => by
      refine ⟨?_, ?_⟩
      · change (pullback.snd V.hom s).base (j.base z.1) = u
        rw [← Scheme.Hom.comp_apply, hj_snd]
        exact z.2
      · change j.base z.1 ∈ (pullback.fst V.hom s).base ⁻¹' (C : Set V.left)
        rw [← hrange_j]
        exact ⟨z.1, rfl⟩
    have hψ : Topology.IsEmbedding (Set.codRestrict (j.base ∘ Subtype.val) T hT) :=
      (hj_emb.comp Topology.IsEmbedding.subtypeVal).codRestrict T hT
    calc topologicalKrullDim ((pullback.snd (ι_Z ≫ π_E) π).base ⁻¹' {u} : Set _)
        ≤ _ := hψ.isInducing.topologicalKrullDim_le
      _ ≤ topologicalKrullDim C := egFibre_closed_preimage_dim V s u C
      _ ≤ _ := hdimC

end HodgeAtoms.Stack
