module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.natural_descent
public import Mathlib.AlgebraicGeometry.Pullbacks

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The principal cover of an arrow in the total category of a stack in groupoids
splits both projections with a common section and is a principal overlap for testing
equality after a functor and an arrow. -/
theorem mixedPrincipalOverlap {M : StackInGroupoids.{0}} {C : Type*} [Category* C]
    (F : M.toSchPseudofunctor.CoGrothendieck ⥤ C)
    {w x : M.toSchPseudofunctor.CoGrothendieck} (p : w ⟶ x)
    {y : C} (t : F.obj w ⟶ y) :
    let V := pullback p.base p.base
    let z : M.toSchPseudofunctor.CoGrothendieck :=
      ⟨V, (M.toSchPseudofunctor.map (pullback.fst p.base p.base).op.toLoc).toFunctor.obj w.fiber⟩
    let i : z ⟶ w := ⟨pullback.fst p.base p.base, 𝟙 _⟩
    ∃ (j : z ⟶ w) (s : w ⟶ z),
      j.base = pullback.snd p.base p.base ∧
      i ≫ p = j ≫ p ∧
      s ≫ i = 𝟙 w ∧
      s ≫ j = 𝟙 w ∧
      (F.map i ≫ t = F.map j ≫ t →
        ∀ (u : M.toSchPseudofunctor.CoGrothendieck) (a b : u ⟶ w),
          a ≫ p = b ≫ p → F.map a ≫ t = F.map b ≫ t) := by
  let V := pullback p.base p.base
  let z : M.toSchPseudofunctor.CoGrothendieck :=
    ⟨V, (M.toSchPseudofunctor.map (pullback.fst p.base p.base).op.toLoc).toFunctor.obj w.fiber⟩
  let i : z ⟶ w := ⟨pullback.fst p.base p.base, 𝟙 _⟩
  change ∃ (j : z ⟶ w) (s : w ⟶ z),
    j.base = pullback.snd p.base p.base ∧
    i ≫ p = j ≫ p ∧
    s ≫ i = 𝟙 w ∧
    s ≫ j = 𝟙 w ∧
    (F.map i ≫ t = F.map j ≫ t →
      ∀ (u : M.toSchPseudofunctor.CoGrothendieck) (a b : u ⟶ w),
        a ≫ p = b ≫ p → F.map a ≫ t = F.map b ≫ t)
  have hfst_base : i.base = pullback.fst p.base p.base := rfl
  have ht_j : (i ≫ p).base = pullback.snd p.base p.base ≫ p.base := by
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, hfst_base]
    exact pullback.condition
  obtain ⟨j, ⟨hj_base, hj_comp⟩, hj_uniq⟩ :=
    total_arrow_factor_right (M := M) p (pullback.snd p.base p.base) (i ≫ p) ht_j
  let δ : w.base ⟶ V := pullback.lift (𝟙 w.base) (𝟙 w.base) (by simp)
  have hδ_fst : δ ≫ pullback.fst p.base p.base = 𝟙 w.base := by
    simp [δ]
  have hδ_snd : δ ≫ pullback.snd p.base p.base = 𝟙 w.base := by
    simp [δ]
  obtain ⟨s, ⟨hs_base, hs_i⟩, hs_uniq⟩ :=
    total_arrow_factor_right (M := M) i δ (𝟙 w) (by
      rw [Pseudofunctor.CoGrothendieck.categoryStruct_id_base, hfst_base]
      exact hδ_fst.symm)
  have hs_j : s ≫ j = 𝟙 w := by
    obtain ⟨kp, hkp, hkpuniq⟩ :=
      total_arrow_factor_right (M := M) p (𝟙 w.base) p
        (by exact (Category.id_comp p.base).symm)
    have hid : 𝟙 w = kp :=
      hkpuniq (𝟙 w)
        ⟨Pseudofunctor.CoGrothendieck.categoryStruct_id_base w, Category.id_comp p⟩
    have hsj : (s ≫ j).base = 𝟙 w.base ∧ (s ≫ j) ≫ p = p := by
      constructor
      · rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, hs_base, hj_base]
        exact hδ_snd
      · calc
          (s ≫ j) ≫ p = s ≫ (j ≫ p) := Category.assoc s j p
          _ = s ≫ (i ≫ p) := by rw [hj_comp]
          _ = (s ≫ i) ≫ p := (Category.assoc s i p).symm
          _ = p := by rw [hs_i, Category.id_comp]
    exact (hkpuniq (s ≫ j) hsj).trans hid.symm
  refine ⟨j, s, hj_base, hj_comp.symm, hs_i, hs_j, ?_⟩
  intro ht u a b hab
  have hab_base : a.base ≫ p.base = b.base ≫ p.base := by
    simpa only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base] using
      congrArg (fun f => f.base) hab
  let δab : u.base ⟶ V := pullback.lift a.base b.base hab_base
  have hδab_fst : δab ≫ pullback.fst p.base p.base = a.base := by
    simp [δab]
  have hδab_snd : δab ≫ pullback.snd p.base p.base = b.base := by
    simp [δab]
  have h_ai : a.base = δab ≫ i.base := by
    rw [hfst_base]
    exact hδab_fst.symm
  obtain ⟨ka, ⟨hka_base, hka_i⟩, hka_uniq⟩ :=
    total_arrow_factor_right (M := M) i δab a h_ai
  obtain ⟨kbp, hkbp, hkbpuniq⟩ :=
    total_arrow_factor_right (M := M) p b.base (b ≫ p)
      (Pseudofunctor.CoGrothendieck.categoryStruct_comp_base b p)
  have hkj : (ka ≫ j).base = b.base ∧ (ka ≫ j) ≫ p = b ≫ p := by
    constructor
    · rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, hka_base, hj_base]
      exact hδab_snd
    · calc
        (ka ≫ j) ≫ p = ka ≫ (j ≫ p) := Category.assoc ka j p
        _ = ka ≫ (i ≫ p) := by rw [hj_comp]
        _ = (ka ≫ i) ≫ p := (Category.assoc ka i p).symm
        _ = a ≫ p := by rw [hka_i]
        _ = b ≫ p := hab
  have hb : b.base = b.base ∧ b ≫ p = b ≫ p := ⟨rfl, rfl⟩
  have hkj_eq : ka ≫ j = b :=
    (hkbpuniq (ka ≫ j) hkj).trans (hkbpuniq b hb).symm
  calc
    F.map a ≫ t = F.map (ka ≫ i) ≫ t := by rw [hka_i]
    _ = (F.map ka ≫ F.map i) ≫ t := by rw [F.map_comp]
    _ = F.map ka ≫ (F.map i ≫ t) := Category.assoc (F.map ka) (F.map i) t
    _ = F.map ka ≫ (F.map j ≫ t) := by rw [ht]
    _ = (F.map ka ≫ F.map j) ≫ t := (Category.assoc (F.map ka) (F.map j) t).symm
    _ = F.map (ka ≫ j) ≫ t := by rw [F.map_comp]
    _ = F.map b ≫ t := by rw [hkj_eq]

end HodgeAtoms.Stack
