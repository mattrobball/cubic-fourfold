module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.bubble_coordinate
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.bubble_base_change

public section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

set_option quotPrecheck false in
local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)
set_option quotPrecheck false in
local notation "res[" X ", " h "]" =>
  CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))

namespace HodgeAtoms
universe u

/-- A map pulling back the ideal of a closed immersion pulls back its range. -/
theorem mem_range_of_ker_comap_iff {S T X Y : Scheme.{u}} (p : S ⟶ X) (p' : T ⟶ Y)
    [IsClosedImmersion p] [IsClosedImmersion p'] (f : Y ⟶ X)
    (h : p'.ker = p.ker.comap f) (y : Y) :
    f y ∈ Set.range p ↔ y ∈ Set.range p' := by
  have h1 : (↑p.ker.support : Set X) = Set.range p := by
    rw [Scheme.Hom.support_ker, p.isClosedEmbedding.isClosed_range.closure_eq]
  have h2 : (↑p'.ker.support : Set Y) = Set.range p' := by
    rw [Scheme.Hom.support_ker, p'.isClosedEmbedding.isClosed_range.closure_eq]
  rw [← h1, ← h2, h, Scheme.IdealSheafData.support_comap]
  rfl

/-- Pullback preserves the canonical bubble coordinate for a compatible map of
contractions pulling back the two section ideals. This includes changes of base
and changes of presentation. -/
theorem canonicalBubbleCoord_pullback
    {V S V' T : Scheme.{u}} {q : V ⟶ S} {q' : V' ⟶ T} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {F' : PrestableMap q' (n + 1)} {G' : PrestableMap q' n}
    {a b : Fin (n + 1)} {i : Fin n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    {r' : F'.curve.total ⟶ G'.curve.total} {hr' : r' ≫ G'.curve.toBase = F'.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G a r hr)
    (hfib' : IsForgottenMarkFiberContraction F' G' a r' hr')
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (hF' : Stack.GenusZero F'.curve.toBase) (hG' : Stack.GenusZero G'.curve.toBase)
    (hab : a ≠ b) (ha : F.curve.marking a ≫ r = G.curve.marking i)
    (hb : F.curve.marking b ≫ r = G.curve.marking i)
    (ha' : F'.curve.marking a ≫ r' = G'.curve.marking i)
    (hb' : F'.curve.marking b ≫ r' = G'.curve.marking i)
    (U : F.curve.total.Opens) (U' : F'.curve.total.Opens)
    (hU : ∀ z, z ∈ U ↔ z ∉ Set.range (F.curve.marking a))
    (hU' : ∀ z, z ∈ U' ↔ z ∉ Set.range (F'.curve.marking a))
    (f : F'.curve.total ⟶ F.curve.total) (k : G'.curve.total ⟶ G.curve.total)
    (d : T ⟶ S) (hf : r' ≫ k = f ≫ r)
    (hp : F'.curve.marking a ≫ f = d ≫ F.curve.marking a)
    (hx : F'.curve.marking b ≫ f = d ≫ F.curve.marking b)
    (hk : (F'.curve.marking a).ker = (F.curve.marking a).ker.comap f)
    (hk' : (G'.curve.marking i).ker = (G.curve.marking i).ker.comap k)
    (hle : U' ≤ f ⁻¹ᵁ U) :
    pb[f,U,U',hle] (canonicalBubbleCoord hfib hF hG hab ha hb U hU) =
      canonicalBubbleCoord hfib' hF' hG' hab ha' hb' U' hU' := by
  have hxU : ∀ s, F.curve.marking b s ∈ U := fun s =>
    (hU _).mpr (fun h => Set.disjoint_left.mp (F.curve.pairwise_disjoint_range hab) h ⟨s,rfl⟩)
  have hxU' : ∀ t, F'.curve.marking b t ∈ U' := fun t =>
    (hU' _).mpr (fun h => Set.disjoint_left.mp (F'.curve.pairwise_disjoint_range hab) h ⟨t,rfl⟩)
  have hcomm (z : F'.curve.total) : r (f z) = k (r' z) :=
    congrArg (fun l : F'.curve.total ⟶ G.curve.total => l z) hf.symm
  have hle' {A : G.curve.total.Opens} {B : G'.curve.total.Opens} (h : B ≤ k ⁻¹ᵁ A) :
      r' ⁻¹ᵁ B ⊓ U' ≤ f ⁻¹ᵁ (r ⁻¹ᵁ A ⊓ U) := by
    intro z hz
    refine ⟨?_, hle hz.2⟩
    change r (f z) ∈ A
    rw [hcomm]
    exact h hz.1
  let c := canonicalBubbleCoord hfib hF hG hab ha hb U hU
  let c' := canonicalBubbleCoord hfib' hF' hG' hab ha' hb' U' hU'
  refine TopCat.Presheaf.IsSheaf.section_ext (F := F'.curve.total.presheaf)
    F'.curve.total.sheaf.property (U := op U') ?_
  intro z hz
  by_cases h : r' z ∈ Set.range (G'.curve.marking i)
  · obtain ⟨t, ht⟩ := h
    have hkt : k (r' z) ∈ Set.range (G.curve.marking i) :=
      (mem_range_of_ker_comap_iff _ _ k hk' _).2 ⟨t, ht⟩
    obtain ⟨s, hs⟩ := hkt
    obtain ⟨_, _, hsW, A, hA, _, hpre, g, hg, hreg, D, hD, hDx⟩ :=
      exists_normalized_poleData hfib hF hG hab ha hb U hU s
    obtain ⟨_, _, htW, B, hB, _, hpre', g', hg', hreg', E, hE, hEx⟩ :=
      exists_normalized_poleData hfib' hF' hG' hab ha' hb' U' hU' t
    have hzA : k (r' z) ∈ A := by
      rw [← hs]
      exact (show s ∈ (G.curve.marking i) ⁻¹ᵁ A by rw [hpre]; exact hsW)
    have hzB : r' z ∈ B := by
      rw [← ht]
      exact (show t ∈ (G'.curve.marking i) ⁻¹ᵁ B by rw [hpre']; exact htW)
    obtain ⟨v, hv, hzv⟩ := hB.exists_basicOpen_le
      (⟨r' z, hzA⟩ : k ⁻¹ᵁ A) hzB
    let L := G'.curve.total.basicOpen v
    have hL : IsAffineOpen L := hB.basicOpen v
    have hLB : L ≤ B := G'.curve.total.basicOpen_le v
    have hres : r' ⁻¹ᵁ L ⊓ U' ≤ r' ⁻¹ᵁ B ⊓ U' :=
      inf_le_inf_right U' (r'.preimage_mono hLB)
    let gL := res[G'.curve.total,hLB] g'
    have hgL : (G'.curve.marking i).ker.ideal ⟨L,hL⟩ = Ideal.span {gL} := by
      rw [← (G'.curve.marking i).ker.map_ideal (U := ⟨L,hL⟩) (V := ⟨B,hB⟩) hLB,
        hg', Ideal.map_span, Set.image_singleton]
      rfl
    have hrL : gL ∈ nonZeroDivisors Γ(G'.curve.total,L) := by
      have hi := hB.isLocalization_basicOpen v
      exact IsLocalization.map_nonZeroDivisors_le (Submonoid.powers v)
        Γ(G'.curve.total,L) ⟨g',hreg',rfl⟩
    obtain ⟨E', he⟩ := E.exists_restrict_basicOpen v
    have hEL : pb[r',L,r' ⁻¹ᵁ L ⊓ U',inf_le_left] gL * E'.h =
        pb[r',L,r' ⁻¹ᵁ L ⊓ U',inf_le_left] gL := by
      rw [he]
      exact relation_restrict hLB hres E.h g' g' hE
    have hELx : ∀ e : (F'.curve.marking b ≫ r') ⁻¹ᵁ L ≤
        F'.curve.marking b ⁻¹ᵁ (r' ⁻¹ᵁ L ⊓ U'),
        (F'.curve.marking b).appLE (r' ⁻¹ᵁ L ⊓ U') ((F'.curve.marking b ≫ r') ⁻¹ᵁ L) e E'.h = 0 := by
      rw [he]
      exact vanish_restrict hxU' hLB hres E.h hEx
    have : IsClosedImmersion (F'.curve.marking a ≫ r') := by rw [ha']; infer_instance
    have hrW : ∀ W : G'.curve.total.Opens, IsIso (r'.app W) :=
      Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit r'
        (isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfib' hF' hG')
    have heq := D.normalized_pullback E' f k d hf hp hx hk (by rw [ha, ha']; exact hk')
      hU hU' hle hA hL hv (hle' hv) hrW (ha'.trans hb'.symm) hxU hxU'
      (g := g) (g' := gL) (by rw [ha]; exact hg) (by rw [ha']; exact hgL) hrL hD hEL hDx hELx
    refine ⟨r' ⁻¹ᵁ L ⊓ U', inf_le_right, ⟨hzv, hz⟩, ?_⟩
    change res[F'.curve.total, (inf_le_right : r' ⁻¹ᵁ L ⊓ U' ≤ U')] (pb[f,U,U',hle] c) =
      res[F'.curve.total, (inf_le_right : r' ⁻¹ᵁ L ⊓ U' ≤ U')] c'
    rw [functionRestrict_appLE, canonicalBubbleCoord_restrict_chart hfib' hF' hG' hab
      ha' hb' U' hU' hL hgL hrL E' hEL hELx]
    rw [← canonicalBubbleCoord_restrict_chart hfib hF hG hab ha hb U hU hA hg hreg D hD hDx,
      appLE_functionRestrict] at heq
    exact heq
  · let A : G.curve.total.Opens := ⟨(Set.range (G.curve.marking i))ᶜ,
      (G.curve.marking i).isClosedEmbedding.isClosed_range.isOpen_compl⟩
    let B : G'.curve.total.Opens := ⟨(Set.range (G'.curve.marking i))ᶜ,
      (G'.curve.marking i).isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have hv : B ≤ k ⁻¹ᵁ A := fun y hy hmem =>
      hy ((mem_range_of_ker_comap_iff _ _ k hk' y).1 hmem)
    refine ⟨r' ⁻¹ᵁ B ⊓ U', inf_le_right, ⟨h,hz⟩, ?_⟩
    have h1 : res[F.curve.total, (inf_le_right : r ⁻¹ᵁ A ⊓ U ≤ U)] c = 1 :=
      canonicalBubbleCoord_restrict_compl hfib hF hG hab ha hb U hU
    have h2 : res[F'.curve.total, (inf_le_right : r' ⁻¹ᵁ B ⊓ U' ≤ U')] c' = 1 :=
      canonicalBubbleCoord_restrict_compl hfib' hF' hG' hab ha' hb' U' hU'
    have heq := congrArg (pb[f,r ⁻¹ᵁ A ⊓ U,r' ⁻¹ᵁ B ⊓ U',hle' hv]) h1
    rw [appLE_functionRestrict, map_one] at heq
    change res[F'.curve.total, (inf_le_right : r' ⁻¹ᵁ B ⊓ U' ≤ U')] (pb[f,U,U',hle] c) =
      res[F'.curve.total, (inf_le_right : r' ⁻¹ᵁ B ⊓ U' ≤ U')] c'
    rw [functionRestrict_appLE, h2]
    exact heq

end HodgeAtoms
