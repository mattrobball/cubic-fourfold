module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.splitBranchMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkGeometricFiberDescription
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.SmoothAtIso
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open MonoidalCategory MonoidalClosed

namespace HodgeAtoms.Stack

/-- The extra-mark geometric fibre description is stable under postcomposing the
contraction with an isomorphism of the target family over the base that preserves the
markings: the image of the section point is the section point of the transported
description, the smooth locus is transported across the isomorphism, and the exceptional
component, its chart and its attachment set are unchanged. The chart hypothesis supplies
the split-node charts of the transported exceptional component. -/
theorem extraMarkGeometricFiberDescription_postcomp_iso
    {K : Type} [Field K] {m n : ℕ}
    {C' : PointedPrestableFamily (Spec (.of K)) m}
    {C C₀ : PointedPrestableFamily (Spec (.of K)) n}
    {r : C'.total ⟶ C.total} {δ : Spec (.of K) ⟶ C.total}
    (ee : C.total ≅ C₀.total)
    (he : ee.hom ≫ C₀.toBase = C.toBase)
    (hmk : ∀ i, C.marking i ≫ ee.hom = C₀.marking i)
    (forgotten : Fin m) (remaining : Fin n → Fin m)
    {extra extra' : Set C'.total → {Z : Scheme.{0}} → (Z ⟶ C'.total) → Set C'.total → Prop}
    (hextra : ∀ (E : Set C'.total) {Z : Scheme.{0}} (e : Z ⟶ C'.total)
      (attachments : Set C'.total), extra E e attachments → extra' E e attachments)
    (h : ExtraMarkGeometricFiberDescription C' C r δ forgotten remaining extra) :
    ExtraMarkGeometricFiberDescription C' C₀ (r ≫ ee.hom) (δ ≫ ee.hom) forgotten remaining extra'
 := by
  have hsmooth : C.toBase.smoothLocus = ee.hom ⁻¹ᵁ C₀.toBase.smoothLocus := by
    have hh := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_iso
      (CategoryTheory.asIso ee.hom) (Iso.refl (Spec (.of K))) C.toBase C₀.toBase
      (by simpa using he)
    simpa using hh
  have hinj : Function.Injective ee.hom := by
    intro a b hab
    have h2 := congrArg (⇑(CategoryTheory.inv ee.hom)) hab
    simpa [← Scheme.Hom.comp_apply] using h2
  have htrans : ∀ x : C₀.total, ee.hom ((CategoryTheory.inv ee.hom) x) = x := by
    intro x
    rw [← Scheme.Hom.comp_apply, CategoryTheory.IsIso.inv_hom_id]
    rfl
  have hmarkpt : ∀ {k : PrimeSpectrum K} (i : Fin n),
      (C₀.marking i) k = ee.hom ((C.marking i) k) := by
    intro k i
    rw [← hmk i]
    exact Scheme.Hom.comp_apply _ _ _
  have hiff : ∀ {k : PrimeSpectrum K},
      (δ ≫ ee.hom) k ∈ C₀.toBase.smoothLocus ↔ δ k ∈ C.toBase.smoothLocus := by
    intro k
    rw [hsmooth]
    exact Iff.rfl
  refine ⟨?_, ?_⟩
  · intro k p hp
    have hpC : δ k ∈ C.toBase.smoothLocus := hiff.mp hp.1
    have hunm : ¬ ∃ i : Fin n, C.marking i k = δ k := by
      rintro ⟨i, hi⟩
      apply hp.2
      refine ⟨i, ?_⟩
      show (C₀.marking i) k = (δ ≫ ee.hom) k
      rw [show (δ ≫ ee.hom) k = ee.hom (δ k) from Scheme.Hom.comp_apply _ _ _,
        hmarkpt i, hi]
    haveI := h.isIso_of_smooth_unmarked ⟨hpC, hunm⟩
    infer_instance
  · intro k p hex
    have hkdef : k = IsLocalRing.closedPoint K := rfl
    have hante : δ k ∉ C.toBase.smoothLocus ∨
        ∃ i : Fin n, C.marking i k = δ k := by
      rcases hex with hne | ⟨i, hi⟩
      · left
        intro hsm
        exact hne (hiff.mpr hsm)
      · right
        refine ⟨i, hinj ?_⟩
        rw [← hmarkpt i, hi]
        exact (Scheme.Hom.comp_apply _ _ _).symm
    obtain ⟨E, hE, hp, rest⟩ := h.exceptional hante
    obtain ⟨⟨u, hgenE⟩, hmarkF, hpre, hsnd, hcase, hsmcase, hext⟩ := rest
    have hk : (δ ≫ ee.hom) k = ee.hom (δ k) := Scheme.Hom.comp_apply _ _ _
    have himage : ⇑ee.hom '' {δ k} = {(δ ≫ ee.hom) k} := by
      ext x
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [hy]
        exact (Scheme.Hom.comp_apply _ _ _).symm
      · intro hx
        exact ⟨δ k, rfl, by rw [hx]; exact Scheme.Hom.comp_apply _ _ _⟩
    have hp' : IsClosed ({(δ ≫ ee.hom) k} : Set C₀.total) := by
      have h0 := (Scheme.homeoOfIso (CategoryTheory.asIso ee.hom)).isClosed_image.mpr hp
      have h0' : IsClosed (⇑ee.hom '' {δ k}) := by
        rw [hkdef]
        simpa [Scheme.homeoOfIso_apply] using h0
      rwa [himage] at h0'
    have hpre' : ⇑(r ≫ ee.hom) ⁻¹' {(δ ≫ ee.hom) k} = E := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hy
        have hy' : ee.hom (r y) = ee.hom (δ k) := by
          rw [show (r ≫ ee.hom) y = ee.hom (r y) from Scheme.Hom.comp_apply _ _ _,
            show (δ ≫ ee.hom) k = ee.hom (δ k) from Scheme.Hom.comp_apply _ _ _] at hy
          exact hy
        have hry : r y = δ k := hinj hy'
        have hmem : y ∈ ⇑r ⁻¹' {δ k} := by simp only [Set.mem_preimage, Set.mem_singleton_iff, hry]
        rwa [hpre] at hmem
      · intro hy
        have hmem : y ∈ ⇑r ⁻¹' {δ k} := hpre ▸ hy
        have hry : r y = δ k := by
          simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hmem
        rw [show (r ≫ ee.hom) y = ee.hom (r y) from Scheme.Hom.comp_apply _ _ _,
          show (δ ≫ ee.hom) k = ee.hom (δ k) from Scheme.Hom.comp_apply _ _ _, hry]
    set U : C.total.Opens := ⟨{δ k}ᶜ, hp.isOpen_compl⟩ with hUdef
    set U₀ : C₀.total.Opens := ⟨{(δ ≫ ee.hom) k}ᶜ, hp'.isOpen_compl⟩ with hU₀def
    have hrange : Set.range ⇑(U.ι ≫ ee.hom) = Set.range ⇑U₀.ι := by
      ext y
      constructor
      · rintro ⟨⟨u', hu'⟩, rfl⟩
        refine ⟨⟨ee.hom u', ?_⟩, ?_⟩
        · show ee.hom u' ∈ ({(δ ≫ ee.hom) k} : Set C₀.total)ᶜ
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          intro h
          have hudeq : u' = δ k := hinj (by rw [← hk]; exact h)
          exact hu' (Set.mem_singleton_iff.mpr hudeq)
        · simp only [Scheme.Hom.comp_apply]
          rfl
      · rintro ⟨⟨v, hv⟩, rfl⟩
        refine ⟨⟨(CategoryTheory.inv ee.hom) v, ?_⟩, ?_⟩
        · show (CategoryTheory.inv ee.hom) v ∈ ({δ k} : Set C.total)ᶜ
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          intro hmem
          have hv' : v = (δ ≫ ee.hom) k := by
            rw [← htrans v, hmem, hk]
          exact hv (Set.mem_singleton_iff.mpr hv')
        · simp only [Scheme.Hom.comp_apply]
          exact htrans v
    set eU := IsOpenImmersion.isoOfRangeEq (U.ι ≫ ee.hom) U₀.ι hrange with heUdef
    have heInvFac : eU.inv ≫ (U.ι ≫ ee.hom) = U₀.ι :=
      IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
    have he2 : U₀.ι ≫ (CategoryTheory.inv ee.hom) = eU.inv ≫ U.ι := by
      apply (cancel_mono ee.hom).mp
      simp only [Category.assoc]
      rw [CategoryTheory.IsIso.inv_hom_id, Category.comp_id, heInvFac]
    have he1 : (r ≫ ee.hom) ≫ (CategoryTheory.inv ee.hom) = (𝟙 C'.total) ≫ r := by
      simp only [Category.id_comp]
      rw [Category.assoc, CategoryTheory.IsIso.hom_inv_id, Category.comp_id]
    have hsnd : pullback.snd (r ≫ ee.hom) U₀.ι ≫ eU.inv =
        pullback.map (r ≫ ee.hom) U₀.ι r U.ι (𝟙 _) eU.inv (CategoryTheory.inv ee.hom) he1 he2 ≫
          pullback.snd r U.ι :=
      (pullback.lift_snd _ _ _).symm
    have hisoU : IsIso (pullback.snd (r ≫ ee.hom) U₀.ι) := by
      have hcomp : IsIso (pullback.snd (r ≫ ee.hom) U₀.ι ≫ eU.inv) := by
        rw [hsnd]
        infer_instance
      haveI := hcomp
      have heq : pullback.snd (r ≫ ee.hom) U₀.ι =
          (pullback.snd (r ≫ ee.hom) U₀.ι ≫ eU.inv) ≫ eU.hom := by simp [Category.assoc]
      rw [heq]
      infer_instance
    refine ⟨E, hE, hp', ⟨u, hgenE⟩, hmarkF, hpre', hisoU, ?_, ?_,
      hextra E _ _ hext⟩
    · intro i hi
      have hmarker : ee.hom (C.marking i k) = ee.hom (δ k) := by
        rw [← hmarkpt i, hi]
        exact (Scheme.Hom.comp_apply _ _ _).symm
      exact hcase i (hinj hmarker)
    · intro hne
      exact hsmcase (fun hsm => hne (hiff.mpr hsm))
/-- The extra condition in the fibre description (split-node charts over the node
point) transports across an isomorphism of the target family over the base that
preserves the markings: the transported contraction fibre map is `r ≫ ee.hom`, and
the chart isomorphism `pullback (r ≫ ee.hom) (wC ≫ ee.hom) ≅ pullback r wC` induced by
`ee` carries the open charts of the split-node resolution across. -/
theorem extraMarkFiberDescription_fiber
    {K : Type} [Field K] {m n : ℕ}
    {C' : PointedPrestableFamily (Spec (.of K)) m}
    {C C₀ : PointedPrestableFamily (Spec (.of K)) n}
    {r : C'.total ⟶ C.total} {δ : Spec (.of K) ⟶ C.total}
    (ee : C.total ≅ C₀.total)
    (he : ee.hom ≫ C₀.toBase = C.toBase)
    (hmk : ∀ i, C.marking i ≫ ee.hom = C₀.marking i)
    (forgotten : Fin m) (remaining : Fin n → Fin m)
    (h : ExtraMarkGeometricFiberDescription C' C r δ forgotten remaining
      (fun _ {_Z} e attachments =>
        e ≫ r = e ≫ C'.toBase ≫ δ ∧
        (δ (IsLocalRing.closedPoint K) ∉ C.toBase.smoothLocus →
          ∃ (q₀ q₁ : C'.total), q₀ ≠ q₁ ∧ attachments = {q₀, q₁} ∧
            q₀ ∉ C'.toBase.smoothLocus ∧ q₁ ∉ C'.toBase.smoothLocus ∧
            ∃ (W : Scheme.{0}) (wC : W ⟶ C.total) (ψ : W ⟶ Spec (.of (NodeAlgebra K 0)))
              (wpt : W),
              Etale wC ∧ Etale ψ ∧ wC wpt = δ (IsLocalRing.closedPoint K) ∧
              ψ wpt = Spec.map (CommRingCat.ofHom (NodeAlgebra.origin K).toRingHom) (IsLocalRing.closedPoint K) ∧
              ∃ (U₀ U₁ : Scheme.{0})
                (j₀ : U₀ ⟶ pullback r wC) (j₁ : U₁ ⟶ pullback r wC)
                (e₀ : U₀ ≅ pullback (splitBranchMap₀ K) ψ)
                (e₁ : U₁ ≅ pullback (splitBranchMap₁ K) ψ),
                IsOpenImmersion j₀ ∧ IsOpenImmersion j₁ ∧
                (∀ z : ↥(pullback r wC),
                  (∃ u₀ : U₀, j₀ u₀ = z) ∨ (∃ u₁ : U₁, j₁ u₁ = z)) ∧
                (∃ u₀ : U₀,
                  pullback.fst r wC (j₀ u₀) = q₀ ∧
                  pullback.snd r wC (j₀ u₀) = wpt ∧
                  pullback.fst (splitBranchMap₀ K) ψ (e₀.hom u₀) =
                    Spec.map (CommRingCat.ofHom (NodeAlgebra.origin K).toRingHom) (IsLocalRing.closedPoint K)) ∧
                (∃ u₁ : U₁,
                  pullback.fst r wC (j₁ u₁) = q₁ ∧
                  pullback.snd r wC (j₁ u₁) = wpt ∧
                  pullback.fst (splitBranchMap₁ K) ψ (e₁.hom u₁) =
                    Spec.map (CommRingCat.ofHom (NodeAlgebra.origin K).toRingHom) (IsLocalRing.closedPoint K)) ∧
                j₀ ≫ pullback.snd r wC = e₀.hom ≫ pullback.snd (splitBranchMap₀ K) ψ ∧
                j₁ ≫ pullback.snd r wC = e₁.hom ≫ pullback.snd (splitBranchMap₁ K) ψ))) :
    ExtraMarkGeometricFiberDescription C' C₀ (r ≫ ee.hom) (δ ≫ ee.hom) forgotten remaining
      (fun _ {_Z} e attachments =>
        e ≫ (r ≫ ee.hom) = e ≫ C'.toBase ≫ (δ ≫ ee.hom) ∧
        ((δ ≫ ee.hom) (IsLocalRing.closedPoint K) ∉ C₀.toBase.smoothLocus →
          ∃ (q₀ q₁ : C'.total), q₀ ≠ q₁ ∧ attachments = {q₀, q₁} ∧
            q₀ ∉ C'.toBase.smoothLocus ∧ q₁ ∉ C'.toBase.smoothLocus ∧
            ∃ (W : Scheme.{0}) (wC : W ⟶ C₀.total) (ψ : W ⟶ Spec (.of (NodeAlgebra K 0)))
              (wpt : W),
              Etale wC ∧ Etale ψ ∧ wC wpt = (δ ≫ ee.hom) (IsLocalRing.closedPoint K) ∧
              ψ wpt = Spec.map (CommRingCat.ofHom (NodeAlgebra.origin K).toRingHom) (IsLocalRing.closedPoint K) ∧
              ∃ (U₀ U₁ : Scheme.{0})
                (j₀ : U₀ ⟶ pullback (r ≫ ee.hom) wC) (j₁ : U₁ ⟶ pullback (r ≫ ee.hom) wC)
                (e₀ : U₀ ≅ pullback (splitBranchMap₀ K) ψ)
                (e₁ : U₁ ≅ pullback (splitBranchMap₁ K) ψ),
                IsOpenImmersion j₀ ∧ IsOpenImmersion j₁ ∧
                (∀ z : ↥(pullback (r ≫ ee.hom) wC),
                  (∃ u₀ : U₀, j₀ u₀ = z) ∨ (∃ u₁ : U₁, j₁ u₁ = z)) ∧
                (∃ u₀ : U₀,
                  pullback.fst (r ≫ ee.hom) wC (j₀ u₀) = q₀ ∧
                  pullback.snd (r ≫ ee.hom) wC (j₀ u₀) = wpt ∧
                  pullback.fst (splitBranchMap₀ K) ψ (e₀.hom u₀) =
                    Spec.map (CommRingCat.ofHom (NodeAlgebra.origin K).toRingHom) (IsLocalRing.closedPoint K)) ∧
                (∃ u₁ : U₁,
                  pullback.fst (r ≫ ee.hom) wC (j₁ u₁) = q₁ ∧
                  pullback.snd (r ≫ ee.hom) wC (j₁ u₁) = wpt ∧
                  pullback.fst (splitBranchMap₁ K) ψ (e₁.hom u₁) =
                    Spec.map (CommRingCat.ofHom (NodeAlgebra.origin K).toRingHom) (IsLocalRing.closedPoint K)) ∧
                j₀ ≫ pullback.snd (r ≫ ee.hom) wC = e₀.hom ≫ pullback.snd (splitBranchMap₀ K) ψ ∧
                j₁ ≫ pullback.snd (r ≫ ee.hom) wC = e₁.hom ≫ pullback.snd (splitBranchMap₁ K) ψ))
 := by
  have hsmooth : C.toBase.smoothLocus = ee.hom ⁻¹ᵁ C₀.toBase.smoothLocus := by
    have hh := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_iso
      (CategoryTheory.asIso ee.hom) (Iso.refl (Spec (.of K))) C.toBase C₀.toBase
      (by simpa using he)
    simpa using hh
  have hextra : ∀ (E : Set C'.total) {Z : Scheme.{0}} (e : Z ⟶ C'.total)
      (attachments : Set C'.total),
                    e ≫ r = e ≫ C'.toBase ≫ δ ∧
              (δ (IsLocalRing.closedPoint K) ∉ C.toBase.smoothLocus →
                ∃ (q₀ q₁ : C'.total), q₀ ≠ q₁ ∧ attachments = {q₀, q₁} ∧
                  q₀ ∉ C'.toBase.smoothLocus ∧ q₁ ∉ C'.toBase.smoothLocus ∧
                  ∃ (W : Scheme.{0}) (wC : W ⟶ C.total) (ψ : W ⟶ Spec (.of (NodeAlgebra K 0)))
                    (wpt : W),
                    Etale wC ∧ Etale ψ ∧ wC wpt = δ (IsLocalRing.closedPoint K) ∧
                    ψ wpt = Spec.map (CommRingCat.ofHom (NodeAlgebra.origin K).toRingHom) (IsLocalRing.closedPoint K) ∧
                    ∃ (U₀ U₁ : Scheme.{0})
                      (j₀ : U₀ ⟶ pullback r wC) (j₁ : U₁ ⟶ pullback r wC)
                      (e₀ : U₀ ≅ pullback (splitBranchMap₀ K) ψ)
                      (e₁ : U₁ ≅ pullback (splitBranchMap₁ K) ψ),
                      IsOpenImmersion j₀ ∧ IsOpenImmersion j₁ ∧
                      (∀ z : ↥(pullback r wC),
                        (∃ u₀ : U₀, j₀ u₀ = z) ∨ (∃ u₁ : U₁, j₁ u₁ = z)) ∧
                      (∃ u₀ : U₀,
                        pullback.fst r wC (j₀ u₀) = q₀ ∧
                        pullback.snd r wC (j₀ u₀) = wpt ∧
                        pullback.fst (splitBranchMap₀ K) ψ (e₀.hom u₀) =
                          Spec.map (CommRingCat.ofHom (NodeAlgebra.origin K).toRingHom) (IsLocalRing.closedPoint K)) ∧
                      (∃ u₁ : U₁,
                        pullback.fst r wC (j₁ u₁) = q₁ ∧
                        pullback.snd r wC (j₁ u₁) = wpt ∧
                        pullback.fst (splitBranchMap₁ K) ψ (e₁.hom u₁) =
                          Spec.map (CommRingCat.ofHom (NodeAlgebra.origin K).toRingHom) (IsLocalRing.closedPoint K)) ∧
                      j₀ ≫ pullback.snd r wC = e₀.hom ≫ pullback.snd (splitBranchMap₀ K) ψ ∧
                      j₁ ≫ pullback.snd r wC = e₁.hom ≫ pullback.snd (splitBranchMap₁ K) ψ) →
                    e ≫ (r ≫ ee.hom) = e ≫ C'.toBase ≫ (δ ≫ ee.hom) ∧
              ((δ ≫ ee.hom) (IsLocalRing.closedPoint K) ∉ C₀.toBase.smoothLocus →
                ∃ (q₀ q₁ : C'.total), q₀ ≠ q₁ ∧ attachments = {q₀, q₁} ∧
                  q₀ ∉ C'.toBase.smoothLocus ∧ q₁ ∉ C'.toBase.smoothLocus ∧
                  ∃ (W : Scheme.{0}) (wC : W ⟶ C₀.total) (ψ : W ⟶ Spec (.of (NodeAlgebra K 0)))
                    (wpt : W),
                    Etale wC ∧ Etale ψ ∧ wC wpt = (δ ≫ ee.hom) (IsLocalRing.closedPoint K) ∧
                    ψ wpt = Spec.map (CommRingCat.ofHom (NodeAlgebra.origin K).toRingHom) (IsLocalRing.closedPoint K) ∧
                    ∃ (U₀ U₁ : Scheme.{0})
                      (j₀ : U₀ ⟶ pullback (r ≫ ee.hom) wC) (j₁ : U₁ ⟶ pullback (r ≫ ee.hom) wC)
                      (e₀ : U₀ ≅ pullback (splitBranchMap₀ K) ψ)
                      (e₁ : U₁ ≅ pullback (splitBranchMap₁ K) ψ),
                      IsOpenImmersion j₀ ∧ IsOpenImmersion j₁ ∧
                      (∀ z : ↥(pullback (r ≫ ee.hom) wC),
                        (∃ u₀ : U₀, j₀ u₀ = z) ∨ (∃ u₁ : U₁, j₁ u₁ = z)) ∧
                      (∃ u₀ : U₀,
                        pullback.fst (r ≫ ee.hom) wC (j₀ u₀) = q₀ ∧
                        pullback.snd (r ≫ ee.hom) wC (j₀ u₀) = wpt ∧
                        pullback.fst (splitBranchMap₀ K) ψ (e₀.hom u₀) =
                          Spec.map (CommRingCat.ofHom (NodeAlgebra.origin K).toRingHom) (IsLocalRing.closedPoint K)) ∧
                      (∃ u₁ : U₁,
                        pullback.fst (r ≫ ee.hom) wC (j₁ u₁) = q₁ ∧
                        pullback.snd (r ≫ ee.hom) wC (j₁ u₁) = wpt ∧
                        pullback.fst (splitBranchMap₁ K) ψ (e₁.hom u₁) =
                          Spec.map (CommRingCat.ofHom (NodeAlgebra.origin K).toRingHom) (IsLocalRing.closedPoint K)) ∧
                      j₀ ≫ pullback.snd (r ≫ ee.hom) wC = e₀.hom ≫ pullback.snd (splitBranchMap₀ K) ψ ∧
                      j₁ ≫ pullback.snd (r ≫ ee.hom) wC = e₁.hom ≫ pullback.snd (splitBranchMap₁ K) ψ) := by
    intro E Z e attachments hext
    obtain ⟨heq, hcase⟩ := hext
    refine ⟨?_, ?_⟩
    · calc e ≫ (r ≫ ee.hom) = (e ≫ r) ≫ ee.hom := (Category.assoc _ _ _).symm
        _ = (e ≫ C'.toBase ≫ δ) ≫ ee.hom := congrArg (· ≫ ee.hom) heq
        _ = e ≫ (C'.toBase ≫ δ) ≫ ee.hom := Category.assoc _ _ _
        _ = e ≫ C'.toBase ≫ (δ ≫ ee.hom) := by rw [Category.assoc]
    · intro hne'
      have hne : δ (IsLocalRing.closedPoint K) ∉ C.toBase.smoothLocus := by
        intro hsm
        apply hne'
        have hiff : (δ ≫ ee.hom) (IsLocalRing.closedPoint K) ∈ C₀.toBase.smoothLocus ↔
            δ (IsLocalRing.closedPoint K) ∈ C.toBase.smoothLocus := by
          rw [hsmooth]
          exact Iff.rfl
        exact hiff.mpr hsm
      obtain ⟨q₀, q₁, hq, hatt, hq0, hq1, W, wC, ψ, wpt, hwC, hψ, hwCp, hψwpt,
        U₀, U₁, j₀, j₁, e₀, e₁, hj₀, hj₁, hcover, hchart0, hchart1, hj₀snd, hj₁snd⟩ :=
        hcase hne
      have hwC' : Etale (wC ≫ ee.hom) := inferInstance
      have hwCp' : (wC ≫ ee.hom) wpt = (δ ≫ ee.hom) (IsLocalRing.closedPoint K) := by
        rw [Scheme.Hom.comp_apply wC ee.hom wpt,
          show (δ ≫ ee.hom) (IsLocalRing.closedPoint K) =
            ee.hom (δ (IsLocalRing.closedPoint K)) from Scheme.Hom.comp_apply δ ee.hom _,
          hwCp]
      set wC' := wC ≫ ee.hom with hwC'def
      set r' := r ≫ ee.hom with hr'def
      set χ : pullback r wC ⟶ pullback r' wC' :=
        pullback.map r wC r' wC' (𝟙 _) (𝟙 _) ee.hom
          (by rw [Category.id_comp, hr'def]) (by rw [Category.id_comp, hwC'def]) with hχdef
      haveI hχiso : IsIso χ := by
        rw [hχdef]
        exact pullback.map_isIso r wC r' wC' (𝟙 _) (𝟙 _) ee.hom
          (by rw [Category.id_comp, hr'def]) (by rw [Category.id_comp, hwC'def])
      have hχfst : χ ≫ pullback.fst r' wC' = pullback.fst r wC := by
        rw [hχdef, Stacks.CategoryTheory.Limits.pullback.map_fst, Category.comp_id]
      have hχsnd : χ ≫ pullback.snd r' wC' = pullback.snd r wC := by
        rw [hχdef, Stacks.CategoryTheory.Limits.pullback.map_snd, Category.comp_id]
      set j₀' : U₀ ⟶ pullback r' wC' := j₀ ≫ χ with hj₀'def
      set j₁' : U₁ ⟶ pullback r' wC' := j₁ ≫ χ with hj₁'def
      haveI := hj₀
      haveI := hj₁
      have hj₀' : IsOpenImmersion j₀' := by
        rw [hj₀'def]
        infer_instance
      have hj₁' : IsOpenImmersion j₁' := by
        rw [hj₁'def]
        infer_instance
      refine ⟨q₀, q₁, hq, hatt, hq0, hq1, W, wC', ψ, wpt, hwC', hψ, hwCp', hψwpt,
        U₀, U₁, j₀', j₁', e₀, e₁, hj₀', hj₁', ?_, ?_, ?_, ?_, ?_⟩
      · intro z
        rcases hcover ((CategoryTheory.inv χ) z) with ⟨u₀, hu₀⟩ | ⟨u₁, hu₁⟩
        · left
          refine ⟨u₀, ?_⟩
          rw [hj₀'def, Scheme.Hom.comp_apply j₀ χ u₀, hu₀,
            ← Scheme.Hom.comp_apply, CategoryTheory.IsIso.inv_hom_id]
          rfl
        · right
          refine ⟨u₁, ?_⟩
          rw [hj₁'def, Scheme.Hom.comp_apply j₁ χ u₁, hu₁,
            ← Scheme.Hom.comp_apply, CategoryTheory.IsIso.inv_hom_id]
          rfl
      · obtain ⟨u₀, hfst, hsnd, hspec⟩ := hchart0
        refine ⟨u₀, ?_, ?_, hspec⟩
        · have h := (Scheme.Hom.comp_apply χ (pullback.fst r' wC') (j₀ u₀)).symm
          rw [hj₀'def, Scheme.Hom.comp_apply j₀ χ u₀, h, hχfst]
          exact hfst
        · have h := (Scheme.Hom.comp_apply χ (pullback.snd r' wC') (j₀ u₀)).symm
          rw [hj₀'def, Scheme.Hom.comp_apply j₀ χ u₀, h, hχsnd]
          exact hsnd
      · obtain ⟨u₁, hfst, hsnd, hspec⟩ := hchart1
        refine ⟨u₁, ?_, ?_, hspec⟩
        · have h := (Scheme.Hom.comp_apply χ (pullback.fst r' wC') (j₁ u₁)).symm
          rw [hj₁'def, Scheme.Hom.comp_apply j₁ χ u₁, h, hχfst]
          exact hfst
        · have h := (Scheme.Hom.comp_apply χ (pullback.snd r' wC') (j₁ u₁)).symm
          rw [hj₁'def, Scheme.Hom.comp_apply j₁ χ u₁, h, hχsnd]
          exact hsnd
      · rw [hj₀'def, Category.assoc, hχsnd]
        exact hj₀snd
      · rw [hj₁'def, Category.assoc, hχsnd]
        exact hj₁snd
  exact extraMarkGeometricFiberDescription_postcomp_iso ee he hmk forgotten remaining
    hextra h


end HodgeAtoms.Stack
