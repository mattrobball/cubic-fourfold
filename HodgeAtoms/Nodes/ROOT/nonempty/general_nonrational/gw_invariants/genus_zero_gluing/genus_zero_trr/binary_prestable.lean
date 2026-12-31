module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- The pushout of two prestable families of genus zero along closed-immersion sections lying in
their smooth loci is again prestable of genus zero, and smooth points of the two components away
from the glued sections remain smooth in the pushout. -/
theorem trr_binary_prestable
    {S X Y Q : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S)
    [PrestableFamily p] [PrestableFamily q]
    (hp : GenusZero p) (hq : GenusZero q)
    (s : S ⟶ X) (t : S ⟶ Y) [IsClosedImmersion s] [IsClosedImmersion t]
    (hs : s ≫ p = 𝟙 S) (ht : t ≫ q = 𝟙 S)
    (hsmooth : Set.range s ⊆ p.smoothLocus)
    (tsmooth : Set.range t ⊆ q.smoothLocus)
    (i : X ⟶ Q) (j : Y ⟶ Q) (r : Q ⟶ S)
    (hir : i ≫ r = p) (hjr : j ≫ r = q) (hpo : IsPushout s t i j) :
    PrestableFamily r ∧ GenusZero r ∧
      (∀ [LocallyOfFinitePresentation r] (x : X), x ∈ p.smoothLocus →
        x ∉ Set.range s → i x ∈ r.smoothLocus) ∧
      (∀ [LocallyOfFinitePresentation r] (y : Y), y ∈ q.smoothLocus →
        y ∉ Set.range t → j y ∈ r.smoothLocus) := by
  classical
  let X2 : Fin 2 → Scheme.{u} :=
    Fin.cases (motive := fun _ : Fin 2 => Scheme.{u}) X (fun _ => Y)
  let π2 : ∀ k : Fin 2, X2 k ⟶ S :=
    Fin.cases (motive := fun k : Fin 2 => X2 k ⟶ S) p (fun _ => q)
  let src : PUnit.{u+1} → Fin 2 := fun _ => 0
  let tgt : PUnit.{u+1} → Fin 2 := fun _ => 1
  let s0 : ∀ w : PUnit.{u+1}, S ⟶ X2 (src w) := fun _ => s
  let t0 : ∀ w : PUnit.{u+1}, S ⟶ X2 (tgt w) := fun _ => t
  let ι : ∀ k : Fin 2, X2 k ⟶ Q :=
    Fin.cases (motive := fun k : Fin 2 => X2 k ⟶ Q) i (fun _ => j)
  have hι0 : ι 0 = i := rfl
  have hι1 : ι 1 = j := rfl
  have hprest2 : ∀ k : Fin 2, PrestableFamily (π2 k) := by
    intro k
    refine Fin.cases ?_ (fun k' => ?_) k
    · exact ‹PrestableFamily p›
    · refine Fin.cases ?_ (fun k'' => Fin.elim0 k'') k'
      · exact ‹PrestableFamily q›
  have hgen2 : ∀ k : Fin 2, GenusZero (π2 k) :=
    Fin.cases (motive := fun k : Fin 2 => GenusZero (π2 k)) hp (fun _ => hq)
  have hsci : ∀ w : PUnit.{u+1}, IsClosedImmersion (s0 w) :=
    fun _ => (inferInstance : IsClosedImmersion s)
  have htci : ∀ w : PUnit.{u+1}, IsClosedImmersion (t0 w) :=
    fun _ => (inferInstance : IsClosedImmersion t)
  have hs0 : ∀ w : PUnit.{u+1}, s0 w ≫ π2 (src w) = 𝟙 S := by
    intro w
    cases w
    exact hs
  have ht0 : ∀ w : PUnit.{u+1}, t0 w ≫ π2 (tgt w) = 𝟙 S := by
    intro w
    cases w
    exact ht
  have hsmooth2 : ∀ w : PUnit.{u+1},
      Set.range (s0 w) ⊆ (π2 (src w)).smoothLocus ∧
      Set.range (t0 w) ⊆ (π2 (tgt w)).smoothLocus := by
    intro w
    constructor
    · exact hsmooth
    · exact tsmooth
  have hdisj :
      (∀ (k : Fin 2) (w w' : PUnit.{u+1}) (hw : src w = k) (hw' : src w' = k),
        w ≠ w' → Disjoint (Set.range (s0 w ≫ eqToHom (congrArg X2 hw)))
          (Set.range (s0 w' ≫ eqToHom (congrArg X2 hw')))) ∧
      (∀ (k : Fin 2) (w w' : PUnit.{u+1}) (hw : src w = k) (hw' : tgt w' = k),
        Disjoint (Set.range (s0 w ≫ eqToHom (congrArg X2 hw)))
          (Set.range (t0 w' ≫ eqToHom (congrArg X2 hw')))) ∧
      (∀ (k : Fin 2) (w w' : PUnit.{u+1}) (hw : tgt w = k) (hw' : src w' = k),
        Disjoint (Set.range (t0 w ≫ eqToHom (congrArg X2 hw)))
          (Set.range (s0 w' ≫ eqToHom (congrArg X2 hw')))) ∧
      (∀ (k : Fin 2) (w w' : PUnit.{u+1}) (hw : tgt w = k) (hw' : tgt w' = k),
        w ≠ w' → Disjoint (Set.range (t0 w ≫ eqToHom (congrArg X2 hw)))
          (Set.range (t0 w' ≫ eqToHom (congrArg X2 hw')))) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k w w' hw hw' hne
      exact absurd (Subsingleton.elim w w') hne
    · intro k w w' hw hw'
      have h01 : (0 : Fin 2) = 1 := by
        simpa [src, tgt] using hw.trans hw'.symm
      exact absurd h01 (by decide)
    · intro k w w' hw hw'
      have h10 : (1 : Fin 2) = 0 := by
        simpa [src, tgt] using hw.trans hw'.symm
      exact absurd h10 (by decide)
    · intro k w w' hw hw' hne
      exact absurd (Subsingleton.elim w w') hne
  have hconn : ∀ k l : Fin 2, Relation.ReflTransGen
      (fun a b : Fin 2 => ∃ w : PUnit.{u+1},
        (src w = a ∧ tgt w = b) ∨ (src w = b ∧ tgt w = a)) k l := by
    intro k l
    refine Fin.cases ?_ (fun k' => ?_) k
    · refine Fin.cases ?_ (fun l' => ?_) l
      · exact Relation.ReflTransGen.refl
      · refine Fin.cases ?_ (fun l'' => Fin.elim0 l'') l'
        · exact Relation.ReflTransGen.single
            ⟨PUnit.unit, Or.inl ⟨rfl, (Fin.succ_zero_eq_one).symm⟩⟩
    · refine Fin.cases ?_ (fun l' => ?_) l
      · refine Fin.cases ?_ (fun k'' => Fin.elim0 k'') k'
        · exact Relation.ReflTransGen.single
            ⟨PUnit.unit, Or.inr ⟨rfl, (Fin.succ_zero_eq_one).symm⟩⟩
      · refine Fin.cases ?_ (fun k'' => Fin.elim0 k'') k'
        · refine Fin.cases ?_ (fun l'' => Fin.elim0 l'') l'
          · exact Relation.ReflTransGen.refl
  have htree : ∀ (κ : Type u) [Field κ] (b : PUnit.{u+1} → κ),
      ∃ a : Fin 2 → κ, ∀ w, a (src w) - a (tgt w) = b w := by
    intro κ _ b
    refine ⟨Fin.cases (motive := fun _ : Fin 2 => κ) (b PUnit.unit) (fun _ => 0), ?_⟩
    intro w
    cases w
    have h0 : Fin.cases (motive := fun _ : Fin 2 => κ) (b PUnit.unit) (fun _ => (0 : κ))
        (0 : Fin 2) = b PUnit.unit :=
      Fin.cases_zero (motive := fun _ : Fin 2 => κ) (zero := b PUnit.unit)
        (succ := fun _ => (0 : κ))
    have h1 : Fin.cases (motive := fun _ : Fin 2 => κ) (b PUnit.unit) (fun _ => (0 : κ))
        (1 : Fin 2) = (0 : κ) := by
      rw [← Fin.succ_zero_eq_one]
      exact Fin.cases_succ (motive := fun _ : Fin 2 => κ) (zero := b PUnit.unit)
        (succ := fun _ => (0 : κ)) (0 : Fin 1)
    simp [src, tgt, h0, h1]
  have hover : ∀ k : Fin 2, ι k ≫ r = π2 k := by
    intro k
    refine Fin.cases ?_ (fun k' => ?_) k
    · exact hir
    · refine Fin.cases ?_ (fun k'' => Fin.elim0 k'') k'
      · exact hjr
  have hident : ∀ w : PUnit.{u+1}, s0 w ≫ ι (src w) = t0 w ≫ ι (tgt w) := by
    intro w
    cases w
    exact hpo.w
  have hdesc : ∀ (Z : Scheme.{u}) (f : ∀ k : Fin 2, X2 k ⟶ Z),
      (∀ w : PUnit.{u+1}, s0 w ≫ f (src w) = t0 w ≫ f (tgt w)) →
      ∃ φ : Q ⟶ Z, ∀ k, ι k ≫ φ = f k := by
    intro Z f hf
    have hf0 : s ≫ f 0 = t ≫ f 1 := by
      have h := hf PUnit.unit
      exact h
    refine ⟨hpo.desc (f 0) (f 1) hf0, ?_⟩
    intro k
    refine Fin.cases ?_ (fun k' => ?_) k
    · exact hpo.inl_desc (f 0) (f 1) hf0
    · refine Fin.cases ?_ (fun k'' => Fin.elim0 k'') k'
      · exact hpo.inr_desc (f 0) (f 1) hf0
  have hunique : ∀ (Z : Scheme.{u}) (φ ψ : Q ⟶ Z),
      (∀ k : Fin 2, ι k ≫ φ = ι k ≫ ψ) → φ = ψ := by
    intro Z φ ψ h
    refine hpo.hom_ext ?_ ?_
    · exact h 0
    · exact h 1
  have hmain := @gluePrestableGenusZero.{u}
    S 2 X2 π2 hprest2 hgen2 ⟨0⟩
    PUnit.{u+1} src tgt s0 t0 hs0 ht0 hsci htci
    hsmooth2 hdisj hconn htree Q r ι hover hident hdesc hunique
  obtain ⟨hprest, hgen, hsmoothQ, _⟩ := hmain
  refine ⟨hprest, hgen, ?_, ?_⟩
  · intro _ x hx hnot
    have hmain0 := hsmoothQ 0 x hx ?_ ?_
    · exact hmain0
    · intro w hw s0'
      have hcomp : s0 w ≫ eqToHom (congrArg X2 hw) = s := by
        simp only [s0, eqToHom_refl]
        exact Category.comp_id s
      have hpt : (s0 w ≫ eqToHom (congrArg X2 hw)) s0' = s s0' := by
        rw [hcomp]
        rfl
      rw [hpt]
      intro hxs
      exact hnot ⟨s0', hxs.symm⟩
    · intro w hw s0'
      simp [tgt] at hw
  · intro _ y hy hnot
    have hmain1 := hsmoothQ 1 y hy ?_ ?_
    · exact hmain1
    · intro w hw s0'
      simp [src] at hw
    · intro w hw s0'
      have hcomp : t0 w ≫ eqToHom (congrArg X2 hw) = t := by
        simp only [t0, eqToHom_refl]
        exact Category.comp_id t
      have hpt : (t0 w ≫ eqToHom (congrArg X2 hw)) s0' = t s0' := by
        rw [hcomp]
        rfl
      rw [hpt]
      intro hys
      exact hnot ⟨s0', hys.symm⟩

end HodgeAtoms.Stack
