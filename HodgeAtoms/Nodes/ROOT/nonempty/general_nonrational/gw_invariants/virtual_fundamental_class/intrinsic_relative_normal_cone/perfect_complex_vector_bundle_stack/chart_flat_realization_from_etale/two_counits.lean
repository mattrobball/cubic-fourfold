module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.NatIso

public section

open CategoryTheory

namespace HodgeAtoms

/-- **Undoing two direct images.** Let `L` be, on the objects of `ℬ`, the direct image under `D₁` of
an equivalence `M` applied to the direct image under `D₂` of `G`. If the counits of both adjunctions
are invertible at the objects that come from `𝒜`, then on `𝒜` the two pullbacks and the inverse of
`M` take `L` back to `G`. -/
theorem nonempty_pullbacks_iso_of_counits {𝒜 ℬ ℬ' 𝒞 ℰ 𝒮 𝒯 : Type*} [Category* 𝒜] [Category* ℬ]
    [Category* ℬ'] [Category* 𝒞] [Category* ℰ] [Category* 𝒮] [Category* 𝒯]
    (j : 𝒜 ⥤ ℬ) (ι : ℬ ⥤ ℬ') (j' : 𝒜 ⥤ ℬ') (hj : j ⋙ ι = j') (L : ℬ' ⥤ 𝒞)
    {P₁ : 𝒞 ⥤ ℰ} {D₁ : ℰ ⥤ 𝒞} (adj₁ : P₁ ⊣ D₁) (M : 𝒮 ⥤ ℰ) [M.IsEquivalence]
    {P₂ : 𝒮 ⥤ 𝒯} {D₂ : 𝒯 ⥤ 𝒮} (c₂ : D₂ ⋙ P₂ ⟶ 𝟭 𝒯) {𝒯' : Type*} [Category* 𝒯']
    (G : ℬ ⥤ 𝒯') (O : 𝒯' ⥤ 𝒯)
    (i : Nonempty (ι ⋙ L ≅ ((G ⋙ O) ⋙ D₂ ⋙ M) ⋙ D₁))
    (h₁ : ∀ a, IsIso (adj₁.counit.app (M.obj (D₂.obj (O.obj (G.obj (j.obj a)))))))
    (h₂ : ∀ a, IsIso (c₂.app (O.obj (G.obj (j.obj a))))) :
    Nonempty (j' ⋙ (L ⋙ P₁) ⋙ M.asEquivalence.inverse ⋙ P₂ ≅ j ⋙ G ⋙ O) := by
  subst hj
  obtain ⟨i⟩ := i
  let N : 𝒜 ⥤ 𝒮 := j ⋙ (G ⋙ O) ⋙ D₂
  have k₁ : ∀ a, IsIso ((Functor.whiskerLeft (N ⋙ M) adj₁.counit).app a) := h₁
  have k₂ : ∀ a, IsIso ((Functor.whiskerLeft (j ⋙ G ⋙ O) c₂).app a) := h₂
  have : IsIso (Functor.whiskerLeft (N ⋙ M) adj₁.counit) := NatIso.isIso_of_isIso_app _
  have : IsIso (Functor.whiskerLeft (j ⋙ G ⋙ O) c₂) := NatIso.isIso_of_isIso_app _
  let α₁ : (N ⋙ M) ⋙ D₁ ⋙ P₁ ≅ N ⋙ M := asIso (Functor.whiskerLeft (N ⋙ M) adj₁.counit)
  let α₂ : (j ⋙ G ⋙ O) ⋙ D₂ ⋙ P₂ ≅ j ⋙ G ⋙ O :=
    asIso (Functor.whiskerLeft (j ⋙ G ⋙ O) c₂)
  let u : M ⋙ M.asEquivalence.inverse ≅ 𝟭 𝒮 := M.asEquivalence.unitIso.symm
  let s₁ : (j ⋙ ι) ⋙ (L ⋙ P₁) ⋙ M.asEquivalence.inverse ⋙ P₂ ≅
      ((N ⋙ M) ⋙ D₁ ⋙ P₁) ⋙ M.asEquivalence.inverse ⋙ P₂ :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft j i) (P₁ ⋙ M.asEquivalence.inverse ⋙ P₂)
  let s₂ : ((N ⋙ M) ⋙ D₁ ⋙ P₁) ⋙ M.asEquivalence.inverse ⋙ P₂ ≅
      (N ⋙ M) ⋙ M.asEquivalence.inverse ⋙ P₂ := Functor.isoWhiskerRight α₁ _
  let s₃ : (N ⋙ M) ⋙ M.asEquivalence.inverse ⋙ P₂ ≅ (j ⋙ G ⋙ O) ⋙ D₂ ⋙ P₂ :=
    Functor.isoWhiskerLeft N (Functor.isoWhiskerRight u P₂)
  exact ⟨s₁ ≪≫ s₂ ≪≫ s₃ ≪≫ α₂⟩

/-- The same as `nonempty_pullbacks_iso_of_counits`, with the invertibility of the counits given in
the form: the second counit is invertible and the objects of `ℰ` that occur have a property `Q`
that makes the first counit invertible. -/
theorem nonempty_pullbacks_iso_of_counit_and_property {𝒜 ℬ ℬ' 𝒞 ℰ 𝒮 𝒯 𝒯' : Type*} [Category* 𝒜]
    [Category* ℬ] [Category* ℬ'] [Category* 𝒞] [Category* ℰ] [Category* 𝒮] [Category* 𝒯]
    [Category* 𝒯'] (j : 𝒜 ⥤ ℬ) (G : ℬ ⥤ 𝒯') (O : 𝒯' ⥤ 𝒯) (M : 𝒮 ⥤ ℰ) [M.IsEquivalence]
    {P₂ : 𝒮 ⥤ 𝒯} {D₂ : 𝒯 ⥤ 𝒮} (c₂ : D₂ ⋙ P₂ ⟶ 𝟭 𝒯) (Q : ℰ → Prop)
    (hc : ∀ a, IsIso (c₂.app (O.obj (G.obj (j.obj a)))) ∧
      Q (M.obj (D₂.obj (O.obj (G.obj (j.obj a))))))
    {P₁ : 𝒞 ⥤ ℰ} {D₁ : ℰ ⥤ 𝒞} (adj₁ : P₁ ⊣ D₁) (hQ : ∀ x, Q x → IsIso (adj₁.counit.app x))
    (ι : ℬ ⥤ ℬ') (L : ℬ' ⥤ 𝒞) (i : Nonempty (ι ⋙ L ≅ ((G ⋙ O) ⋙ D₂ ⋙ M) ⋙ D₁))
    (j' : 𝒜 ⥤ ℬ') (hj : j ⋙ ι = j') :
    Nonempty (j' ⋙ (L ⋙ P₁) ⋙ M.asEquivalence.inverse ⋙ P₂ ≅ j ⋙ G ⋙ O) :=
  nonempty_pullbacks_iso_of_counits j ι j' hj L adj₁ M c₂ G O i (fun a => hQ _ (hc a).2)
    (fun a => (hc a).1)

end HodgeAtoms
