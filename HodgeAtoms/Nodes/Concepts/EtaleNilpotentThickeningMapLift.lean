module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import StacksFrontier.AlgebraicGeometry.Etale.FormallyEtaleScheme
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.EtaleUnramified
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FormallyEtale.Lifting
public import StacksFrontier.AlgebraicGeometry.Thickenings.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- A morphism between étale schemes over a nilpotent closed subscheme lifts uniquely between
any chosen Cartesian étale lifts. -/
@[blueprint "etale_nilpotent_thickening_map_lift"]
theorem existsUnique_etale_nilpotent_thickening_map_lift
    {X₀ X : Scheme} (j : X₀ ⟶ X) [IsClosedImmersion j]
    (h_nilpotent : IsNilpotent (Scheme.Hom.ker j))
    {V W : X₀.Etale} (i : V ⟶ W)
    {V' W' : X.Etale} (cV : V.left ⟶ V'.left) (cW : W.left ⟶ W'.left)
    (hV : IsPullback cV V.hom V'.hom j) (hW : IsPullback cW W.hom W'.hom j) :
    ∃! k : V' ⟶ W', i.left ≫ cW = cV ≫ k.left := by
  -- A formally étale morphism lifts uniquely along any closed immersion whose
  -- kernel ideal sheaf has a vanishing power: factor such an immersion into
  -- first-order thickenings and lift step by step.
  have key : ∀ (n : ℕ) {A B : Scheme} (i : A ⟶ B) [IsClosedImmersion i],
      i.ker ^ (n + 1) = ⊥ → ∀ {Y S : Scheme} (f : Y ⟶ S),
        Stacks.AlgebraicGeometry.FormallyEtale f → ∀ (p : B ⟶ S) (g : A ⟶ Y),
        g ≫ f = i ≫ p → ∃! h : B ⟶ Y, i ≫ h = g ∧ h ≫ f = p := by
    intro n
    induction n with
    | zero =>
      intro A B i _inst _hi Y S f hf p g hg
      have hker : i.ker = ⊥ := by simpa using _hi
      have hfo : Stacks.Thickenings.IsFirstOrderThickening i :=
        ⟨inferInstance, by simp [pow_two, hker]⟩
      exact Stacks.AlgebraicGeometry.FormallyEtale.existsUnique_lift f hf i hfo p g hg
    | succ n ih =>
      intro A B i _inst _hi Y S f hf p g hg
      have hi2 : i.ker ^ (n + 2) = ⊥ := _hi
      obtain ⟨hfo_t, hthick, hker⟩ :=
        TauCeti.AlgebraicGeometry.IsThickening.factor_firstOrder i hi2
      set q : (i.ker ^ (n + 1)).subscheme ⟶ B := (i.ker ^ (n + 1)).subschemeι with hq_def
      set i' : A ⟶ (i.ker ^ (n + 1)).subscheme :=
        IsClosedImmersion.lift (i.ker ^ (n + 1)).subschemeι i
          (i.ker.ker_subschemeι_pow_le n.succ_ne_zero) with hi'_def
      haveI : TauCeti.AlgebraicGeometry.IsFirstOrderThickening q := hfo_t
      haveI : TauCeti.AlgebraicGeometry.IsThickening i' := hthick
      have hi'_fac : i' ≫ q = i := IsClosedImmersion.lift_fac _ _ _
      have hfo : Stacks.Thickenings.IsFirstOrderThickening q :=
        ⟨inferInstance, by rw [pow_two]; exact hfo_t.ker_mul_self⟩
      obtain ⟨h', hh', uniq'⟩ := ih i' hker f hf (q ≫ p) g (by
        rw [← Category.assoc, hi'_fac]; exact hg)
      obtain ⟨h, hh, uniq⟩ :=
        Stacks.AlgebraicGeometry.FormallyEtale.existsUnique_lift f hf q hfo p h' hh'.2
      refine ⟨h, ⟨?_, hh.2⟩, ?_⟩
      · rw [← hi'_fac, Category.assoc, hh.1, hh'.1]
      · intro h₂ hh₂
        have e1 : q ≫ h₂ = h' := uniq' _ ⟨by
          rw [← Category.assoc, hi'_fac]; exact hh₂.1, by
          rw [Category.assoc, hh₂.2]⟩
        exact uniq _ ⟨e1, hh₂.2⟩
  -- The comparison map `cV` is a base change of `j`, hence a closed immersion
  -- with nilpotent kernel ideal sheaf.
  haveI : IsClosedImmersion cV :=
    CategoryTheory.MorphismProperty.IsStableUnderBaseChange.of_isPullback hV.flip inferInstance
  obtain ⟨m, hm⟩ := h_nilpotent
  have hmc : cV.ker ^ (m + 1) = ⊥ := by
    have h1 := Stacks.Thickenings.ker_pow_eq_bot_of_isPullback hV inferInstance (n := m) hm
    simp [pow_succ, h1]
  -- The structure map of `W'` is étale, hence formally étale.
  haveI : Stacks.AlgebraicGeometry.Unramified W'.hom :=
    Stacks.AlgebraicGeometry.unramified_of_etale W'.hom
  have hf : Stacks.AlgebraicGeometry.FormallyEtale W'.hom :=
    Stacks.AlgebraicGeometry.formallyEtale_of_unramified_flat W'.hom
  -- The square built from `i.left ≫ cW` and `V'.hom` commutes.
  have hcomm : i.left ≫ cW ≫ W'.hom = cV ≫ V'.hom := by
    calc i.left ≫ cW ≫ W'.hom = i.left ≫ (W.hom ≫ j) := by rw [hW.w]
      _ = (i.left ≫ W.hom) ≫ j := by rw [Category.assoc]
      _ = V.hom ≫ j := by rw [MorphismProperty.Over.w i]
      _ = cV ≫ V'.hom := hV.w.symm
  obtain ⟨kleft, ⟨hk1, hk2⟩, uniq_left⟩ :=
    key m cV hmc W'.hom hf V'.hom (i.left ≫ cW) hcomm
  let k : V' ⟶ W' := MorphismProperty.Over.homMk kleft hk2
  refine ⟨k, ?_, ?_⟩
  · change i.left ≫ cW = cV ≫ kleft
    exact hk1.symm
  · intro k₂ hk₂
    apply MorphismProperty.Over.Hom.ext
    exact uniq_left _ ⟨hk₂.symm, MorphismProperty.Over.w k₂⟩

end HodgeAtoms
