module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Constructions

public section

open Topology

namespace HodgeAtoms

/-- In a pullback square the fibre over a point is the fibre over its image. -/
theorem nonempty_homeomorph_fibre_of_pullback {Z X T S : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    [TopologicalSpace T] [TopologicalSpace S] {a : Z → X} {b : Z → T} {p : X → S} {q : T → S}
    (hemb : IsEmbedding fun z => (a z, b z)) (hc : ∀ z, p (a z) = q (b z))
    (hr : ∀ x t, p x = q t → ∃ z, a z = x ∧ b z = t) (t0 : T) :
    Nonempty (↥(b ⁻¹' {t0}) ≃ₜ ↥(p ⁻¹' {q t0})) := by
  have ha : Continuous a := continuous_fst.comp hemb.continuous
  let g : ↥(b ⁻¹' {t0}) → ↥(p ⁻¹' {q t0}) := fun z => ⟨a z.1, (hc z.1).trans (congrArg q z.2)⟩
  have hg : Continuous g := (ha.comp continuous_subtypeVal).subtype_mk _
  have hge : IsEmbedding g := by
    refine IsEmbedding.of_comp hg
      (g := fun x : ↥(p ⁻¹' {q t0}) => (x.1, t0)) (by fun_prop) ?_
    have h : ((fun x : ↥(p ⁻¹' {q t0}) => (x.1, t0)) ∘ g) = (fun z => (a z, b z)) ∘ Subtype.val :=
      funext fun z => Prod.ext rfl z.2.symm
    rw [h]
    exact hemb.comp IsEmbedding.subtypeVal
  refine ⟨hge.toHomeomorphOfSurjective fun x => ?_⟩
  obtain ⟨z, hz, hzt⟩ := hr x.1 t0 x.2
  exact ⟨⟨z, hzt⟩, Subtype.ext hz⟩

/-- A trivialization of the right side of a pullback square pulls back to the left side. -/
theorem exists_trivialization_of_pullback {Z X T S : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    [TopologicalSpace T] [TopologicalSpace S] {a : Z → X} {b : Z → T} {p : X → S} {q : T → S}
    (hemb : IsEmbedding fun z => (a z, b z)) (hc : ∀ z, p (a z) = q (b z))
    (hr : ∀ x t, p x = q t → ∃ z, a z = x ∧ b z = t) (hq : Continuous q)
    {F : Type*} [TopologicalSpace F] {U : Set S} (e : ↥(p ⁻¹' U) ≃ₜ ↥U × F)
    (he : ∀ x, (e x).1.val = p x.1) :
    ∃ e' : ↥(b ⁻¹' (q ⁻¹' U)) ≃ₜ ↥(q ⁻¹' U) × F, ∀ z, (e' z).1.val = b z.1 := by
  have ha : Continuous a := continuous_fst.comp hemb.continuous
  have hb : Continuous b := continuous_snd.comp hemb.continuous
  let l : ↥(b ⁻¹' (q ⁻¹' U)) → ↥(p ⁻¹' U) := fun z => ⟨a z.1, by
    change p (a z.1) ∈ U
    rw [hc]
    exact z.2⟩
  have hl : Continuous l := (ha.comp continuous_subtypeVal).subtype_mk _
  let g : ↥(b ⁻¹' (q ⁻¹' U)) → ↥(q ⁻¹' U) × F := fun z => (⟨b z.1, z.2⟩, (e (l z)).2)
  have hg : Continuous g :=
    ((hb.comp continuous_subtypeVal).subtype_mk _).prodMk (continuous_snd.comp (e.continuous.comp hl))
  let r : ↥(q ⁻¹' U) × F → X × T := fun w => ((e.symm (⟨q w.1.1, w.1.2⟩, w.2)).1, w.1.1)
  have hrc : Continuous r := by
    refine Continuous.prodMk (continuous_subtypeVal.comp (e.symm.continuous.comp ?_))
      (continuous_subtypeVal.comp continuous_fst)
    exact ((hq.comp (continuous_subtypeVal.comp continuous_fst)).subtype_mk _).prodMk continuous_snd
  have hge : IsEmbedding g := by
    refine IsEmbedding.of_comp hg hrc ?_
    have h : r ∘ g = (fun z => (a z, b z)) ∘ Subtype.val := by
      funext z
      refine Prod.ext ?_ rfl
      have h1 : ((⟨q (b z.1), z.2⟩, (e (l z)).2) : ↥U × F) = e (l z) :=
        Prod.ext (Subtype.ext (((he (l z)).trans (hc z.1)).symm)) rfl
      change (e.symm (⟨q (b z.1), z.2⟩, (e (l z)).2)).1 = a z.1
      rw [h1, e.symm_apply_apply]
    rw [h]
    exact hemb.comp IsEmbedding.subtypeVal
  refine ⟨hge.toHomeomorphOfSurjective fun w => ?_, fun z => rfl⟩
  let x := e.symm (⟨q w.1.1, w.1.2⟩, w.2)
  have hx : e x = (⟨q w.1.1, w.1.2⟩, w.2) := e.apply_symm_apply _
  obtain ⟨z, hz, hzt⟩ := hr x.1 w.1.1 ((he x).symm.trans (congrArg (fun y => y.1.1) hx))
  have hzU : z ∈ b ⁻¹' (q ⁻¹' U) := by
    change q (b z) ∈ U
    rw [hzt]
    exact w.1.2
  refine ⟨⟨z, hzU⟩, Prod.ext (Subtype.ext hzt) ?_⟩
  have h2 : l ⟨z, hzU⟩ = x := Subtype.ext hz
  change (e (l ⟨z, hzU⟩)).2 = w.2
  rw [h2, hx]

/-- A trivialization over a subset of the base of an embedded family gives one over its image. -/
theorem exists_trivialization_image_of_pullback {Z X T S : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    [TopologicalSpace T] [TopologicalSpace S] {a : Z → X} {b : Z → T} {p : X → S} {i : T → S}
    (hemb : IsEmbedding fun z => (a z, b z)) (hc : ∀ z, p (a z) = i (b z))
    (hr : ∀ x t, p x = i t → ∃ z, a z = x ∧ b z = t) (hp : Continuous p) (hi : IsEmbedding i)
    {F : Type*} [TopologicalSpace F] {V : Set T} (e : ↥(b ⁻¹' V) ≃ₜ ↥V × F)
    (he : ∀ z, (e z).1.val = b z.1) :
    ∃ e' : ↥(p ⁻¹' (i '' V)) ≃ₜ ↥(i '' V) × F, ∀ x, (e' x).1.val = p x.1 := by
  have ha : Continuous a := continuous_fst.comp hemb.continuous
  let g : ↥(b ⁻¹' V) → ↥(p ⁻¹' (i '' V)) := fun z => ⟨a z.1, b z.1, z.2, (hc z.1).symm⟩
  have hg : Continuous g := (ha.comp continuous_subtypeVal).subtype_mk _
  let r : ↥(p ⁻¹' (i '' V)) → X × T := fun x =>
    (x.1, hi.toHomeomorph.symm ⟨p x.1, Set.image_subset_range i V x.2⟩)
  have hrc : Continuous r := continuous_subtypeVal.prodMk
    (hi.toHomeomorph.symm.continuous.comp ((hp.comp continuous_subtypeVal).subtype_mk _))
  have hge : IsEmbedding g := by
    refine IsEmbedding.of_comp hg hrc ?_
    have h : r ∘ g = (fun z => (a z, b z)) ∘ Subtype.val := by
      funext z
      refine Prod.ext rfl ?_
      change hi.toHomeomorph.symm ⟨p (a z.1), _⟩ = b z.1
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (hc z.1)
    rw [h]
    exact hemb.comp IsEmbedding.subtypeVal
  have hgs : Function.Surjective g := by
    rintro ⟨x, t, ht, hxt⟩
    obtain ⟨z, hz, hzt⟩ := hr x t hxt.symm
    exact ⟨⟨z, by change b z ∈ V; rw [hzt]; exact ht⟩, Subtype.ext hz⟩
  let G := hge.toHomeomorphOfSurjective hgs
  let m : ↥V ≃ₜ ↥(i '' V) := hi.homeomorphImage V
  refine ⟨G.symm.trans (e.trans (m.prodCongr (Homeomorph.refl F))), fun x => ?_⟩
  obtain ⟨z, rfl⟩ := hgs x
  have h1 : G.symm (g z) = z := G.symm_apply_apply z
  change i (e (G.symm (g z))).1.val = p (a z.1)
  rw [h1, he, hc]

/-- **A local trivialization passes through a pullback square and an open embedding.** -/
@[blueprint "ehresmann_trivialization_of_squares"]
theorem exists_trivialization_of_squares {Y Z T S Y0 S0 : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace T] [TopologicalSpace S] [TopologicalSpace Y0]
    [TopologicalSpace S0] {p : Y → S} {i : T → S} {p0 : Y0 → S0} {q : T → S0}
    {a : Z → Y} {a0 : Z → Y0} {b : Z → T}
    (hp : Continuous p) (hi : IsOpenEmbedding i) (hq : Continuous q)
    (hemb : IsEmbedding fun z => (a z, b z)) (hc : ∀ z, p (a z) = i (b z))
    (hr : ∀ y t, p y = i t → ∃ z, a z = y ∧ b z = t)
    (hemb0 : IsEmbedding fun z => (a0 z, b z)) (hc0 : ∀ z, p0 (a0 z) = q (b z))
    (hr0 : ∀ y t, p0 y = q t → ∃ z, a0 z = y ∧ b z = t)
    (t : T) {U0 : Set S0} (hU0 : IsOpen U0) (ht : q t ∈ U0)
    (e0 : ↥(p0 ⁻¹' U0) ≃ₜ ↥U0 × ↥(p0 ⁻¹' {q t})) (he0 : ∀ y, (e0 y).1.val = p0 y.1) :
    ∃ U : Set S, IsOpen U ∧ i t ∈ U ∧
      ∃ e : ↥(p ⁻¹' U) ≃ₜ ↥U × ↥(p ⁻¹' {i t}), ∀ y, (e y).1.val = p y.1 := by
  obtain ⟨e1, he1⟩ := exists_trivialization_of_pullback hemb0 hc0 hr0 hq e0 he0
  obtain ⟨e2, he2⟩ := exists_trivialization_image_of_pullback hemb hc hr hp hi.isEmbedding e1 he1
  obtain ⟨f0⟩ := nonempty_homeomorph_fibre_of_pullback hemb0 hc0 hr0 t
  obtain ⟨f⟩ := nonempty_homeomorph_fibre_of_pullback hemb hc hr t
  exact ⟨i '' (q ⁻¹' U0), hi.isOpenMap _ (hU0.preimage hq), ⟨t, ht, rfl⟩,
    e2.trans ((Homeomorph.refl _).prodCongr (f0.symm.trans f)), fun y => he2 y⟩

end HodgeAtoms
