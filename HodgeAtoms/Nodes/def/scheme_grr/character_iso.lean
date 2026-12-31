module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumComplex
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TensorTotalComplex

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree)

universe u

namespace HodgeAtoms.SchemeGRR

variable (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]

/-- The Chern character of a zero bundle is zero. -/
@[blueprint "scheme_grr.character_zero"]
theorem chernCharacter_of_isZero (E : X.Modules) (hE : IsZero E)
    [IsFiniteLocallyFree.{u, u, u} E] (p : ℕ) :
    chernCharacterOfFiniteLocallyFree C sX E p = 0 := by
  let S : ShortComplex X.Modules := ShortComplex.mk (0 : E ⟶ E) (0 : E ⟶ E) zero_comp
  have hS : S.ShortExact := ShortComplex.Splitting.shortExact
    { r := 0, s := 0, f_r := hE.eq_of_src _ _, s_g := hE.eq_of_src _ _, id := hE.eq_of_src _ _ }
  have : IsFiniteLocallyFree.{u, u, u} S.X₁ := ‹IsFiniteLocallyFree.{u, u, u} E›
  have : IsFiniteLocallyFree.{u, u, u} S.X₃ := ‹IsFiniteLocallyFree.{u, u, u} E›
  have h := chernCharacterOfFiniteLocallyFree_eq_add_of_shortExact C sX S hS p
  exact left_eq_add.mp h

/-- The Chern character of a split extension is the sum of the Chern characters. -/
@[blueprint "scheme_grr.character_split"]
theorem chernCharacter_of_splitting (S : ShortComplex X.Modules) (s : S.Splitting)
    [IsFiniteLocallyFree.{u, u, u} S.X₁] [IsFiniteLocallyFree.{u, u, u} S.X₂]
    [IsFiniteLocallyFree.{u, u, u} S.X₃] (p : ℕ) :
    chernCharacterOfFiniteLocallyFree C sX S.X₂ p =
      chernCharacterOfFiniteLocallyFree C sX S.X₁ p +
        chernCharacterOfFiniteLocallyFree C sX S.X₃ p :=
  chernCharacterOfFiniteLocallyFree_eq_add_of_shortExact C sX S s.shortExact p

/-- Isomorphic bundles have the same Chern character. -/
@[blueprint "scheme_grr.character_iso"]
theorem chernCharacter_iso (E F : X.Modules) (e : E ≅ F) [IsFiniteLocallyFree.{u, u, u} E]
    [IsFiniteLocallyFree.{u, u, u} F] (p : ℕ) :
    chernCharacterOfFiniteLocallyFree C sX E p = chernCharacterOfFiniteLocallyFree C sX F p := by
  let O : X.Modules := ⨁ fun _ : Fin 0 => E
  have hO : IsZero O := by
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext _ _ fun j => j.elim0
  have : IsFiniteLocallyFree.{u, u, u} O :=
    isFiniteLocallyFree_biproduct 0 (Fintype.card_fin 0) _ fun i => i.elim0
  let S : ShortComplex X.Modules := ShortComplex.mk (0 : O ⟶ E) e.hom zero_comp
  let s : S.Splitting :=
    { r := 0
      s := e.inv
      f_r := hO.eq_of_src _ _
      s_g := e.inv_hom_id
      id := by simp [S] }
  have : IsFiniteLocallyFree.{u, u, u} S.X₁ := ‹IsFiniteLocallyFree.{u, u, u} O›
  have : IsFiniteLocallyFree.{u, u, u} S.X₂ := ‹IsFiniteLocallyFree.{u, u, u} E›
  have : IsFiniteLocallyFree.{u, u, u} S.X₃ := ‹IsFiniteLocallyFree.{u, u, u} F›
  have h := chernCharacter_of_splitting C sX S s p
  have h0 := chernCharacter_of_isZero C sX S.X₁ hO p
  rw [h0, zero_add] at h
  exact h

/-- The Chern character of a direct sum of `m` copies of a bundle is `m` times its Chern
character. -/
@[blueprint "scheme_grr.character_copies"]
theorem chernCharacter_copies (E : X.Modules) [IsFiniteLocallyFree.{u, u, u} E] (m : ℕ)
    [hm : IsFiniteLocallyFree.{u, u, u} (⨁ fun _ : Fin m => E : X.Modules)] (p : ℕ) :
    chernCharacterOfFiniteLocallyFree C sX (⨁ fun _ : Fin m => E : X.Modules) p =
      (m : ℚ) • chernCharacterOfFiniteLocallyFree C sX E p := by
  revert hm
  induction m with
  | zero =>
    intro hm
    have hO : IsZero (⨁ fun _ : Fin 0 => E : X.Modules) := by
      rw [IsZero.iff_id_eq_zero]
      exact biproduct.hom_ext _ _ fun j => j.elim0
    rw [chernCharacter_of_isZero C sX _ hO p, Nat.cast_zero, zero_smul]
  | succ m ih =>
    intro hm
    have h1 : IsFiniteLocallyFree.{u, u, u} (⨁ fun _ : Fin m => E : X.Modules) :=
      isFiniteLocallyFree_biproduct m (Fintype.card_fin m) _ fun _ => inferInstance
    let S : ShortComplex X.Modules := ShortComplex.mk
      (biproduct.desc fun j : Fin m => biproduct.ι (fun _ : Fin (m + 1) => E) j.succ)
      (biproduct.π (fun _ : Fin (m + 1) => E) 0)
      (biproduct.hom_ext' _ _ fun j => by
        rw [biproduct.ι_desc_assoc, biproduct.ι_π_ne _ (Fin.succ_ne_zero j), comp_zero])
    let s : S.Splitting :=
      { r := biproduct.lift fun j : Fin m => biproduct.π (fun _ : Fin (m + 1) => E) j.succ
        s := biproduct.ι (fun _ : Fin (m + 1) => E) 0
        f_r := by
          refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun k => ?_
          by_cases h : j = k
          · subst h; simp [S]
          · simp [S, biproduct.ι_π_ne _ h, biproduct.ι_π_ne _ (fun h' => h (Fin.succ_inj.mp h'))]
        s_g := by simp [S]
        id := by
          have h0 : biproduct.ι (fun _ : Fin (m + 1) => E) 0 ≫
              biproduct.lift (fun j : Fin m => biproduct.π (fun _ : Fin (m + 1) => E) j.succ) = 0 :=
            biproduct.hom_ext _ _ fun k => by
              rw [Category.assoc, biproduct.lift_π, zero_comp,
                biproduct.ι_π_ne _ (Fin.succ_ne_zero k).symm]
          have h1 : ∀ j : Fin m, biproduct.ι (fun _ : Fin (m + 1) => E) j.succ ≫
              biproduct.lift (fun j : Fin m => biproduct.π (fun _ : Fin (m + 1) => E) j.succ) =
              biproduct.ι (fun _ : Fin m => E) j := fun j =>
            biproduct.hom_ext _ _ fun k => by
              rw [Category.assoc, biproduct.lift_π]
              by_cases h : j = k
              · subst h; rw [biproduct.ι_π_self, biproduct.ι_π_self]
              · rw [biproduct.ι_π_ne _ h, biproduct.ι_π_ne _ (fun h' => h (Fin.succ_inj.mp h'))]
          refine biproduct.hom_ext' _ _ fun j => ?_
          rw [Preadditive.comp_add, Category.comp_id]
          refine Fin.cases ?_ (fun j => ?_) j
          · rw [reassoc_of% h0, zero_comp, zero_add]
            exact (biproduct.ι_π_self_assoc (fun _ : Fin (m + 1) => E) 0 _)
          · rw [reassoc_of% (h1 j)]
            dsimp only [S]
            rw [biproduct.ι_desc, biproduct.ι_π_ne_assoc _ (Fin.succ_ne_zero j), zero_comp,
              add_zero] }
    have : IsFiniteLocallyFree.{u, u, u} S.X₁ := h1
    have : IsFiniteLocallyFree.{u, u, u} S.X₂ := hm
    have : IsFiniteLocallyFree.{u, u, u} S.X₃ := ‹IsFiniteLocallyFree.{u, u, u} E›
    have h := chernCharacter_of_splitting C sX S s p
    have h' := ih (hm := h1)
    refine h.trans ?_
    rw [Nat.cast_succ, add_smul, one_smul]
    exact congrArg (· + chernCharacterOfFiniteLocallyFree C sX E p) h'

end HodgeAtoms.SchemeGRR
