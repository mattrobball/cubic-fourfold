module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The coproduct inclusions of an arbitrary family of schemes having a coproduct in
`Scheme.{u}` form an fppf covering presieve of the coproduct: each inclusion is flat and
locally of finite presentation, and the inclusions are jointly surjective on points. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_cover_general"]
theorem coproduct_summands_fppf_cover_general {K : Type*} (A : K → Scheme.{u})
    [Limits.HasCoproduct A] :
    Presieve.ofArrows A (fun k => Limits.Sigma.ι A k) ∈ Scheme.fppfPrecoverage (∐ A) := by
  classical
  rw [show Scheme.fppfPrecoverage = Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) from rfl,
    Scheme.ofArrows_mem_precoverage_iff]
  -- The summand ranges are pairwise disjoint. To see this, separate summand `i` from all
  -- others by a map from `∐ A` to a binary coproduct of two copies of the terminal scheme:
  -- a point in both ranges would land in both binary summands, which are disjoint.
  have hdisj : ∀ {i j : K}, i ≠ j →
      Disjoint (Set.range ⇑(Sigma.ι A i)) (Set.range ⇑(Sigma.ι A j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    let g2 : Fin 2 → Scheme.{u} := fun _ => ⊤_ Scheme.{u}
    let χ : (∐ A) ⟶ ∐ g2 := Sigma.desc (fun k =>
      if k = i then terminal.from (A k) ≫ Sigma.ι g2 0
      else terminal.from (A k) ≫ Sigma.ι g2 1)
    have hχi : Sigma.ι A i ≫ χ = terminal.from (A i) ≫ Sigma.ι g2 0 := by
      show Sigma.ι A i ≫ Sigma.desc _ = _
      rw [Sigma.ι_comp_desc]
      exact dite_eq_left rfl
    have hχj : Sigma.ι A j ≫ χ = terminal.from (A j) ≫ Sigma.ι g2 1 := by
      show Sigma.ι A j ≫ Sigma.desc _ = _
      rw [Sigma.ι_comp_desc]
      exact dite_eq_right (Ne.symm hij)
    have h1 : (Sigma.ι A i ≫ χ) a ∈ (Sigma.ι g2 0).opensRange := by
      rw [hχi]
      exact Scheme.Hom.mem_opensRange.2 ⟨terminal.from (A i) a, by simp⟩
    have h2 : (Sigma.ι A i ≫ χ) a ∈ (Sigma.ι g2 1).opensRange := by
      have heq : (Sigma.ι A i ≫ χ) a = (Sigma.ι A j ≫ χ) b := by
        simp [hb]
      rw [heq, hχj]
      exact Scheme.Hom.mem_opensRange.2 ⟨terminal.from (A j) b, by simp⟩
    have hd := disjoint_opensRange_sigmaι g2 (0 : Fin 2) (1 : Fin 2) (by decide)
    have hmem : (Sigma.ι A i ≫ χ) a ∈
        (Sigma.ι g2 0).opensRange ⊓ (Sigma.ι g2 1).opensRange := ⟨h1, h2⟩
    have hle : (Sigma.ι g2 0).opensRange ⊓ (Sigma.ι g2 1).opensRange ≤ ⊥ :=
      disjoint_iff_inf_le.1 hd
    simpa using hle hmem
  -- Hence the subtype of nonempty summands is `u`-small: choosing a point in each nonempty
  -- summand gives an injection into the points of `∐ A`, a type in universe `u`.
  have hsmall : Small.{u} {k // Nonempty (A k)} := by
    apply small_of_injective
      (f := fun s : {k // Nonempty (A k)} => Sigma.ι A s.val (Classical.choice s.property))
    intro s t hst
    by_contra hne
    have hval : s.val ≠ t.val := fun hv => hne (Subtype.ext hv)
    have hd := hdisj hval
    rw [Set.disjoint_left] at hd
    exact hd ⟨Classical.choice s.property, rfl⟩ ⟨Classical.choice t.property, hst.symm⟩
  haveI : Small.{u} {k // Nonempty (A k)} := hsmall
  -- The coproduct over the nonempty summands is isomorphic to `∐ A`: summands that are
  -- empty contribute a unique map back.
  let B : {k // Nonempty (A k)} → Scheme.{u} := fun s => A s.val
  let φ : (∐ B) ⟶ ∐ A := Sigma.desc (fun s => Sigma.ι A s.val)
  let ψ : (∐ A) ⟶ ∐ B := Sigma.desc (fun k =>
    if h : Nonempty (A k) then Sigma.ι B ⟨k, h⟩ else by
      haveI : IsEmpty (A k) := not_nonempty_iff.mp h
      exact isInitialOfIsEmpty.to (∐ B))
  have hφ : ∀ s, Sigma.ι B s ≫ φ = Sigma.ι A s.val := fun s => Sigma.ι_comp_desc _ s
  have hψ : ∀ k (h : Nonempty (A k)), Sigma.ι A k ≫ ψ = Sigma.ι B ⟨k, h⟩ := by
    intro k h
    show Sigma.ι A k ≫ Sigma.desc _ = _
    rw [Sigma.ι_comp_desc]
    exact dite_eq_left h
  have hφψ : φ ≫ ψ = 𝟙 (∐ B) := by
    apply Sigma.hom_ext
    intro s
    rw [← Category.assoc, hφ s, hψ s.val s.property, Category.comp_id]
  have hψφ : ψ ≫ φ = 𝟙 (∐ A) := by
    apply Sigma.hom_ext
    intro k
    by_cases hk : Nonempty (A k)
    · rw [← Category.assoc, hψ k hk, hφ ⟨k, hk⟩, Category.comp_id]
    · haveI : IsEmpty (A k) := not_nonempty_iff.mp hk
      exact isInitialOfIsEmpty.hom_ext _ _
  haveI : IsIso φ := ⟨⟨ψ, hφψ, hψφ⟩⟩
  refine ⟨fun x => ?_, fun k => ⟨?_, ?_⟩⟩
  · -- Joint surjectivity: pull the point back to the small coproduct, where the summands
    -- form an open cover, then push it forward along `φ`.
    have hy : ψ x ∈ (⊤ : (∐ B).Opens) := trivial
    rw [← Scheme.OpenCover.iSup_opensRange (sigmaOpenCover B)] at hy
    obtain ⟨s, hs⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    have hs' : ψ x ∈ (Sigma.ι B s).opensRange := hs
    obtain ⟨a, ha⟩ := Scheme.Hom.mem_opensRange.mp hs'
    refine ⟨s.val, a, ?_⟩
    have h1 : Sigma.ι A s.val a = φ (ψ x) := by
      rw [← ha, ← Scheme.Hom.comp_apply, hφ s]
    rw [h1, ← Scheme.Hom.comp_apply, hψφ]
    rfl
  · by_cases hk : Nonempty (A k)
    · haveI : IsOpenImmersion (Sigma.ι B ⟨k, hk⟩) := inferInstance
      haveI : IsOpenImmersion φ := IsOpenImmersion.of_isIso φ
      rw [← hφ ⟨k, hk⟩]
      infer_instance
    · haveI : IsEmpty (A k) := not_nonempty_iff.mp hk
      infer_instance
  · by_cases hk : Nonempty (A k)
    · haveI : IsOpenImmersion (Sigma.ι B ⟨k, hk⟩) := inferInstance
      haveI : IsOpenImmersion φ := IsOpenImmersion.of_isIso φ
      rw [← hφ ⟨k, hk⟩]
      infer_instance
    · haveI : IsEmpty (A k) := not_nonempty_iff.mp hk
      infer_instance

end HodgeAtoms.Stack
