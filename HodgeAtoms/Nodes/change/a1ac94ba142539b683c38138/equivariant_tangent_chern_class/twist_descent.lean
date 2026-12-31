module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.Descent.Gluing

public noncomputable section
open CategoryTheory Limits TauCeti TauCeti.DescentDatum

namespace HodgeAtoms

/-- Descent along a split epimorphism is effective by restricting to the section. -/
theorem effective_of_section {C : Type*} [Category* C] [HasPullbacks C]
    {S U : C} {p : U ⟶ S} {X : Over U} (D : DescentDatum p X)
    (s : S ⟶ U) (hs : s ≫ p = 𝟙 S) :
    ∃ (Y : Over S) (g : DescentDatum.Hom (baseChange p Y) D), IsIso g.hom := by
  let Y : Over S := Over.mk (pullback.fst s X.hom)
  let j : Y.left ⟶ X.left := pullback.snd s X.hom
  have hj : j ≫ X.hom = Y.hom ≫ s := pullback.condition.symm
  have hjp : j ≫ X.hom ≫ p = Y.hom := by rw [← Category.assoc, hj, Category.assoc, hs, Category.comp_id]
  let a := pullback.fst Y.hom p
  let b := pullback.snd Y.hom p
  let t : pullback Y.hom p ⟶ pullback p (X.hom ≫ p) :=
    pullback.lift b (a ≫ j) (by rw [Category.assoc, hjp]; exact pullback.condition.symm)
  let l : X.left ⟶ pullback p (X.hom ≫ p) :=
    pullback.lift (X.hom ≫ p ≫ s) (𝟙 _) (by simp [hs])
  let r : X.left ⟶ Y.left :=
    pullback.lift (X.hom ≫ p) (l ≫ D.act) (by simp [l])
  have hr : r ≫ Y.hom = X.hom ≫ p := pullback.lift_fst _ _ _
  have hrj : r ≫ j = l ≫ D.act := pullback.lift_snd _ _ _
  let v : X.left ⟶ pullback Y.hom p := pullback.lift r X.hom hr
  have hundo {Z : C} (w : Z ⟶ pullback p (X.hom ≫ p)) (z : Z ⟶ pullback p (X.hom ≫ p))
      (h₁ : z ≫ pullback.fst _ _ = w ≫ pullback.snd _ _ ≫ X.hom)
      (h₂ : z ≫ pullback.snd _ _ = w ≫ D.act) :
      z ≫ D.act = w ≫ pullback.snd _ _ := by
    rw [← D.lift_act_comp_act, ← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp [h₁, h₂]
  have hv : v ≫ t ≫ D.act = 𝟙 _ := by
    rw [← Category.assoc, hundo l (v ≫ t) (by simp [v, t, b, l]) (by simp [v, t, a, hrj])]
    simp [l]
  have ht : (t ≫ D.act) ≫ v = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, show v ≫ a = r from pullback.lift_fst _ _ _, Category.id_comp]
      have hb : t ≫ D.act ≫ X.hom ≫ p = a ≫ Y.hom := by
        rw [D.act_comp_hom_comp, show t ≫ pullback.snd _ _ ≫ X.hom ≫ p =
          (a ≫ j) ≫ X.hom ≫ p from pullback.lift_snd_assoc _ _ _ _, Category.assoc, hjp]
      change _ = a
      apply pullback.hom_ext
      · change ((t ≫ D.act) ≫ r) ≫ Y.hom = a ≫ Y.hom
        rw [Category.assoc, hr, Category.assoc, hb]
      · change ((t ≫ D.act) ≫ r) ≫ j = a ≫ j
        rw [Category.assoc, hrj, ← Category.assoc]
        have h₁ : ((t ≫ D.act) ≫ l) ≫ pullback.fst _ _ =
            t ≫ pullback.snd _ _ ≫ X.hom := by
          rw [Category.assoc, show l ≫ pullback.fst _ _ = X.hom ≫ p ≫ s from
            pullback.lift_fst _ _ _, Category.assoc, ← Category.assoc X.hom p s,
            ← Category.assoc D.act, ← Category.assoc, hb,
            Category.assoc, ← hj]
          simp [t]
        rw [hundo t _ h₁ (by simp [l])]
        simp [t]
    · simp [v, t, b]
  let e : (Over.pullback p).obj Y ≅ X :=
    Over.isoMk (show pullback Y.hom p ≅ X.left from ⟨t ≫ D.act, v, ht, hv⟩)
      (by change (t ≫ D.act) ≫ X.hom = b; simp [t])
  refine ⟨Y, ⟨e.hom, ?_⟩, (inferInstance : IsIso e.hom)⟩
  let P := ((Over.pullback p).obj Y).hom
  let m := pullback.snd p (P ≫ p)
  let n := pullback.fst p (P ≫ p)
  have hw : n ≫ p = (m ≫ t) ≫ pullback.fst p (X.hom ≫ p) ≫ p := by
    rw [Category.assoc, show t ≫ pullback.fst _ _ ≫ p = b ≫ p from pullback.lift_fst_assoc _ _ _ _]
    exact pullback.condition
  have h := pullback.lift n (m ≫ t) hw ≫= D.act_assoc
  change _ ≫ D.act = (baseChange p Y).act ≫ t ≫ D.act
  simp only [← Category.assoc] at h ⊢
  convert h using 2 <;> apply pullback.hom_ext <;>
    simp [n, m, P, e, t, a, b]

open AlgebraicGeometry
universe u

/-- Schemes descend along a faithfully flat quasi-compact map admitting sections
on an open cover. -/
theorem effective_of_local_sections {S U : Scheme.{u}} {p : U ⟶ S} [Flat p] [Surjective p]
    [QuasiCompact p] {X : Over U} (D : DescentDatum p X) {I : Type*}
    (O : I → S.Opens) (hO : (⨆ i, O i) = ⊤)
    (s : ∀ i, (O i).toScheme ⟶ U) (hs : ∀ i, s i ≫ p = (O i).ι) :
    ∃ (Y : Over S) (g : DescentDatum.Hom (baseChange p Y) D), IsIso g.hom := by
  refine exists_baseChange_hom_isIso_of_iSup_eq_top (fun i => (X.hom ≫ p) ⁻¹ᵁ O i)
    (by rw [← Scheme.Hom.preimage_iSup, hO]; rfl) (fun i => D.isStable_comp_preimage (O i)) ?_
  intro i
  obtain ⟨Y, f, hf⟩ := effective_of_section (D.pullbackAlong (O i).ι)
    (pullback.lift (𝟙 _) (s i) (by rw [Category.id_comp, hs])) (pullback.lift_fst _ _ _)
  obtain ⟨g, hg, -⟩ := f.exists_baseChange_hom_isIso_restrict_of_pullbackAlong
  exact ⟨_, g, hg⟩

end HodgeAtoms
