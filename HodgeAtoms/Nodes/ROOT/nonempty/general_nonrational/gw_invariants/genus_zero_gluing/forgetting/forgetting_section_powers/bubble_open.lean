module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.bubble_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.bubble_lift

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.bubble_glue

public section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

set_option quotPrecheck false in
local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

namespace HodgeAtoms
universe u

/-- On an affine chart a morphism annihilating the generator of the section ideal
is unchanged by retraction onto the section. -/
theorem eq_comp_retraction_of_generator_zero {S Y T : Scheme.{u}} [IsAffine T]
    (s : S ⟶ Y) [IsClosedImmersion s] (f : Y ⟶ Y) (hs : s ≫ f = s)
    {V : Y.Opens} (hV : IsAffineOpen V) (hf : V ≤ f ⁻¹ᵁ V)
    {g : Γ(Y, V)} (hg : s.ker.ideal ⟨V, hV⟩ = Ideal.span {g})
    (l : T ⟶ Y) (hl : ⊤ ≤ l ⁻¹ᵁ V) (hz : pb[l, V, ⊤, hl] g = 0) :
    l = l ≫ f := by
  have hlf : ⊤ ≤ (l ≫ f) ⁻¹ᵁ V := fun _ h => hf (hl h)
  apply hom_eq_of_appLE_eq hV l (l ≫ f) hl hlf
  have e : ⊤ ≤ (l ≫ f) ⁻¹ᵁ V := hlf
  have he : f.appLE V V hf ≫ l.appLE V ⊤ hl = (l ≫ f).appLE V ⊤ e :=
    Scheme.Hom.appLE_comp_appLE l f V V ⊤ hf hl
  rw [← he]
  apply RingHom.ext
  intro a
  have hfix : f.appLE V V hf ≫ s.app V = s.app V := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact (show ∀ (k : S ⟶ Y) (hk : s ⁻¹ᵁ V ≤ k ⁻¹ᵁ V), k = s →
        k.appLE V (s ⁻¹ᵁ V) hk = s.appLE V _ le_rfl from
      fun k hk eq => by subst k; rfl) _ _ hs
  have hd : a - pb[f, V, V, hf] a ∈ Ideal.span {g} := by
    rw [← hg, Scheme.Hom.ker_apply]
    apply RingHom.mem_ker.mpr
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg (fun ψ => ψ.hom a) hfix).symm
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hd
  change pb[l, V, ⊤, hl] a = pb[l, V, ⊤, hl] (pb[f, V, V, hf] a)
  apply sub_eq_zero.mp
  rw [← map_sub, ← hb, map_mul, hz, mul_zero]

/-- The normalized relation forces the contraction to factor through the section
where the pole coordinate differs from one. -/
theorem PoleData.comp_eq_on_bubble {S Y X T : Scheme.{u}} [IsAffine T]
    {r : X ⟶ Y} {p : S ⟶ X} {Um : X.Opens} {V : Y.Opens}
    (D : PoleData r p Um V) (s : S ⟶ Y) [IsClosedImmersion s]
    (π : Y ⟶ S) (hs : s ≫ π = 𝟙 S)
    (hV : IsAffineOpen V) (hf : V ≤ (π ≫ s) ⁻¹ᵁ V)
    {g : Γ(Y, V)} (hg : s.ker.ideal ⟨V, hV⟩ = Ideal.span {g})
    (hrel : pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] g * D.h =
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] g)
    (m : T ⟶ X) (hm : ⊤ ≤ m ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um))
    (hw : IsUnit (pb[m, r ⁻¹ᵁ V ⊓ Um, ⊤, hm] D.h - 1)) :
    m ≫ r = (m ≫ r) ≫ π ≫ s := by
  have hl : ⊤ ≤ (m ≫ r) ⁻¹ᵁ V := fun _ h => (hm h).1
  refine eq_comp_retraction_of_generator_zero s (π ≫ s)
    (by rw [← Category.assoc, hs, Category.id_comp]) hV hf hg (m ≫ r) hl ?_
  have he : r.appLE V (r ⁻¹ᵁ V ⊓ Um) inf_le_left ≫ m.appLE _ ⊤ hm =
      (m ≫ r).appLE V ⊤ hl := Scheme.Hom.appLE_comp_appLE m r V _ ⊤ inf_le_left hm
  have h := congrArg (pb[m, r ⁻¹ᵁ V ⊓ Um, ⊤, hm]) hrel
  rw [map_mul] at h
  apply hw.mul_right_cancel
  rw [mul_sub, mul_one, zero_mul, ← he]
  exact sub_eq_zero.mpr h

section
variable {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {a b : Fin (n + 1)} {i : Fin n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G a r hr)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (hab : a ≠ b) (ha : F.curve.marking a ≫ r = G.curve.marking i)
    (hb : F.curve.marking b ≫ r = G.curve.marking i)
    (Um : F.curve.total.Opens)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking a))

/-- The second marking lies in the open bubble. -/
theorem marking_b_mem_bubbleOpen (s : S) :
    F.curve.marking b s ∈ F.curve.total.basicOpen
      (canonicalBubbleCoord hfib hF hG hab ha hb Um hUm - 1) := by
  have e : ⊤ ≤ F.curve.marking b ⁻¹ᵁ Um := by
    intro z _
    exact (hUm _).mpr (fun h => Set.disjoint_left.mp
      (F.curve.pairwise_disjoint_range hab) h ⟨z, rfl⟩)
  let c := canonicalBubbleCoord hfib hF hG hab ha hb Um hUm
  have hu : IsUnit (pb[F.curve.marking b, Um, ⊤, e] (c - 1)) := by
    unfold c
    rw [map_sub, map_one, canonicalBubbleCoord_marking_b hfib hF hG hab ha hb Um hUm e,
      zero_sub]
    exact isUnit_one.neg
  have ht := S.basicOpen_of_isUnit hu
  rw [Scheme.basicOpen_appLE, top_inf_eq] at ht
  exact ht.ge (show s ∈ (⊤ : S.Opens) from trivial)

/-- Every point of the open bubble contracts to the marking over its base point. -/
theorem bubbleOpen_contracts (z : F.curve.total)
    (hz : z ∈ F.curve.total.basicOpen
      (canonicalBubbleCoord hfib hF hG hab ha hb Um hUm - 1)) :
    r z = G.curve.marking i (F.curve.toBase z) := by
  let W : G.curve.total.Opens := ⟨(Set.range (G.curve.marking i))ᶜ,
    (G.curve.marking i).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let c := canonicalBubbleCoord hfib hF hG hab ha hb Um hUm
  have hmem : r z ∈ Set.range (G.curve.marking i) := by
    by_contra h
    let j := (homOfLE (inf_le_right : r ⁻¹ᵁ W ⊓ Um ≤ Um)).op
    have he : F.curve.total.presheaf.map j c = 1 :=
      canonicalBubbleCoord_restrict_compl hfib hF hG hab ha hb Um hUm
    have hz' : z ∈ F.curve.total.basicOpen (F.curve.total.presheaf.map j (c - 1)) := by
      rw [Scheme.basicOpen_res]
      exact ⟨⟨h, F.curve.total.basicOpen_le _ hz⟩, hz⟩
    rw [map_sub, he, map_one, sub_self, Scheme.basicOpen_zero] at hz'
    exact hz'
  obtain ⟨s, hs⟩ := hmem
  rw [← hr, Scheme.Hom.comp_apply, ← hs,
    ← Scheme.Hom.comp_apply (G.curve.marking i) G.curve.toBase,
    G.curve.marking_comp_toBase]
  rfl

/-- Locally on the base, affine tests of the open bubble are parametrized by a
single function whose difference from one is invertible. -/
theorem exists_bubbleOpen_affine_lifts (s : S) :
    ∃ W : S.Opens, s ∈ W ∧ ∀ {T : Scheme.{u}} [IsAffine T] (t : T ⟶ S),
      ⊤ ≤ t ⁻¹ᵁ W → ∀ w : Γ(T, ⊤), IsUnit (w - 1) →
      ∃! m : T ⟶ F.curve.total, m ≫ F.curve.toBase = t ∧
        ∃ e : ⊤ ≤ m ⁻¹ᵁ Um, pb[m, Um, ⊤, e]
          (canonicalBubbleCoord hfib hF hG hab ha hb Um hUm) = w := by
  obtain ⟨W, _, hs, A, hA, hAW, hpre, g, hg, hreg, D, hrel, hx⟩ :=
    exists_normalized_poleData hfib hF hG hab ha hb Um hUm s
  refine ⟨W, hs, ?_⟩
  intro T hT t ht w hw
  have : IsClosedImmersion (F.curve.marking a ≫ r) := by rw [ha]; infer_instance
  have : IsAffineHom (Um.ι ≫ r) := by
    let σ := Equiv.swap (0 : Fin (n + 1)) a
    have hσ : σ 0 = a := Equiv.swap_apply_left _ _
    have hfib' : IsForgottenMarkFiberContraction (F.reindex σ.toEmbedding) G 0 r hr :=
      (isForgottenMarkFiberContraction_reindex_perm (F := F) (G := G) σ 0
        (ρ := r) (hρ := hr)).2 (by rw [hσ]; exact hfib)
    refine isAffineHom_compl_marking_of_contraction hfib' ?_ Um ?_
    · rw [PrestableMap.reindex_curve, PointedPrestableFamily.reindex_toBase]
      exact hF
    · change ∀ z, z ∈ Um ↔ z ∉ Set.range (F.curve.marking (σ 0))
      rw [hσ]
      exact hUm
  have hrW : ∀ U : G.curve.total.Opens, IsIso (r.app U) :=
    Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit r
      (isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfib hF hG)
  have hbt : ∀ z, F.curve.marking b z ∈ Um := fun z =>
    (hUm _).mpr (fun h => Set.disjoint_left.mp (F.curve.pairwise_disjoint_range hab) h ⟨z, rfl⟩)
  have htA : ⊤ ≤ (t ≫ F.curve.marking a ≫ r) ⁻¹ᵁ A := by
    rw [ha, Scheme.Hom.comp_preimage, hpre]
    exact ht
  obtain ⟨m, ⟨hm, em, hmD⟩, hu⟩ := D.existsUnique_lift_over_marking hA hUm hrW
    (ha.trans hb.symm) hbt hx t htA w
  let c := canonicalBubbleCoord hfib hF hG hab ha hb Um hUm
  let U := r ⁻¹ᵁ A ⊓ Um
  have pull (l : T ⟶ F.curve.total) (e : ⊤ ≤ l ⁻¹ᵁ U) (e' : ⊤ ≤ l ⁻¹ᵁ Um) :
      pb[l, U, ⊤, e] D.h = pb[l, Um, ⊤, e'] c := by
    rw [← canonicalBubbleCoord_restrict_chart hfib hF hG hab ha hb Um hUm
      hA hg hreg D hrel hx, appLE_functionRestrict]
  have em' : ⊤ ≤ m ⁻¹ᵁ Um := fun _ h => (em h).2
  refine ⟨m, ⟨?_, em', (pull m em em').symm.trans hmD⟩, ?_⟩
  · rw [← hr, ← Category.assoc, hm, ha, Category.assoc, G.curve.marking_comp_toBase,
      Category.comp_id]
  rintro l ⟨hl, e, he⟩
  have hunit : IsUnit (pb[l, Um, ⊤, e] (c - 1)) := by
    rw [map_sub, map_one, he]
    exact hw
  have htop := T.basicOpen_of_isUnit hunit
  rw [Scheme.basicOpen_appLE, top_inf_eq] at htop
  have el : ⊤ ≤ l ⁻¹ᵁ U := by
    intro z hz
    refine ⟨?_, e hz⟩
    change r (l z) ∈ A
    rw [bubbleOpen_contracts hfib hF hG hab ha hb Um hUm (l z) (htop.ge hz),
      ← Scheme.Hom.comp_apply l F.curve.toBase, hl]
    change t z ∈ (G.curve.marking i) ⁻¹ᵁ A
    rw [hpre]
    exact ht hz
  have hD : pb[l, U, ⊤, el] D.h = w := (pull l el e).trans he
  have hf : A ≤ (G.curve.toBase ≫ G.curve.marking i) ⁻¹ᵁ A := by
    rw [Scheme.Hom.comp_preimage, hpre]
    exact hAW
  have eq := D.comp_eq_on_bubble (G.curve.marking i) G.curve.toBase
    (G.curve.marking_comp_toBase i) hA hf hg hrel l el (by rw [hD]; exact hw)
  refine hu l ⟨eq.trans ?_, el, hD⟩
  rw [Category.assoc l r, ← Category.assoc r, hr, ← Category.assoc l, hl, ha]


/-- The open bubble represents functions avoiding one on arbitrary schemes over the base. -/
theorem existsUnique_bubbleOpen_lift {T : Scheme.{u}} (t : T ⟶ S)
    (w : Γ(T, ⊤)) (hw : IsUnit (w - 1)) :
    ∃! m : T ⟶ F.curve.total, m ≫ F.curve.toBase = t ∧
      ∃ e : ⊤ ≤ m ⁻¹ᵁ Um, pb[m, Um, ⊤, e]
        (canonicalBubbleCoord hfib hF hG hab ha hb Um hUm) = w :=
  existsUnique_coordinate_lift_of_affine F.curve.toBase Um
    (canonicalBubbleCoord hfib hF hG hab ha hb Um hUm)
    (exists_bubbleOpen_affine_lifts hfib hF hG hab ha hb Um hUm) t w hw

end
end HodgeAtoms
