module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.FpqcCoequalizer
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Injectivity on points from subsingleton geometric fibres

A morphism of schemes over `Spec R` whose base change to every geometric fibre has
subsingleton fibres over closed points is injective on underlying scheme points.
Equality of scheme points is kept separate from equality of morphisms out of a
spectrum throughout: the argument produces two lifts in a fibre product and
concludes equality of the points `a` and `b` of `X`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Injectivity on points from subsingleton geometric fibres: if the base change of
`f` along every `s : Spec Ω ⟶ Spec R` with `Ω` algebraically closed has subsingleton
fibres over closed points of `pullback fy s`, then `f` is injective on points. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.geometric_fibre_injective"]
theorem injective_of_subsingleton_geometric_fibres {R : Type u} [CommRing R]
    {X Y : Scheme.{u}} {fx : X ⟶ Spec (.of R)} {fy : Y ⟶ Spec (.of R)} [IsSeparated fy]
    (f : X ⟶ Y) (hf : f ≫ fy = fx)
    (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of R)),
      ∀ y : ↥(pullback fy s), IsClosed ({y} : Set ↥(pullback fy s)) →
        ∀ x₁ x₂ : ↥(pullback fx s),
          Stacks.AlgebraicGeometry.baseChangeHom f fx fy s hf x₁ = y → Stacks.AlgebraicGeometry.baseChangeHom f fx fy s hf x₂ = y → x₁ = x₂) :
    Function.Injective f := by
  intro a b hab
  obtain ⟨w, hw1, hw2⟩ := Scheme.Pullback.exists_preimage_pullback a b hab
  -- Work with a general algebraically closed field `Ω` and a morphism `Φ` from
  -- `Spec Ω` to the spectrum of the residue field at `w`; this avoids naming an
  -- algebraic closure in the proof.
  have key : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (Φ : Spec (.of Ω) ⟶ Spec ((pullback f f).residueField w)), a = b := by
    intro Ω _ _ Φ
    -- The two `Ω`-points of `X` lying over `a` and `b`, as morphisms.
    let z₁ : Spec (.of Ω) ⟶ X :=
      Φ ≫ (pullback f f).fromSpecResidueField w ≫ pullback.fst f f
    let z₂ : Spec (.of Ω) ⟶ X :=
      Φ ≫ (pullback f f).fromSpecResidueField w ≫ pullback.snd f f
    let s : Spec (.of Ω) ⟶ Spec (.of R) := z₁ ≫ fx
    have hY : z₁ ≫ f = z₂ ≫ f := by
      change (Φ ≫ (pullback f f).fromSpecResidueField w ≫ pullback.fst f f) ≫ f =
        (Φ ≫ (pullback f f).fromSpecResidueField w ≫ pullback.snd f f) ≫ f
      simp only [Category.assoc, pullback.condition]
    have hs2 : z₂ ≫ fx = s := by
      have e : ∀ z : Spec (.of Ω) ⟶ X, z ≫ fx = (z ≫ f) ≫ fy := by
        intro z
        rw [← hf, Category.assoc]
      exact (e z₂).trans ((congrArg (· ≫ fy) hY.symm).trans (e z₁).symm)
    -- Lifts of the two points to the geometric fibre over `s`.
    let l₁ : Spec (.of Ω) ⟶ pullback fx s := pullback.lift z₁ (𝟙 _) (by simp [s])
    let l₂ : Spec (.of Ω) ⟶ pullback fx s := pullback.lift z₂ (𝟙 _) (by simp [hs2])
    let t₁ : Spec (.of Ω) ⟶ pullback fy s :=
      pullback.lift (z₁ ≫ f) (𝟙 _) (by
        simp only [Category.assoc, hf, Category.id_comp]
        rfl)
    let t₂ : Spec (.of Ω) ⟶ pullback fy s :=
      pullback.lift (z₂ ≫ f) (𝟙 _) (by
        simp only [Category.assoc, hf, Category.id_comp]
        exact hs2)
    let g : pullback fx s ⟶ pullback fy s := Stacks.AlgebraicGeometry.baseChangeHom f fx fy s hf
    have hg_fst : g ≫ pullback.fst fy s = pullback.fst fx s ≫ f :=
      pullback.lift_fst _ _ _
    have hg_snd : g ≫ pullback.snd fy s = pullback.snd fx s :=
      pullback.lift_snd _ _ _
    have hl₁fst : l₁ ≫ pullback.fst fx s = z₁ := pullback.lift_fst _ _ _
    have hl₁snd : l₁ ≫ pullback.snd fx s = 𝟙 (Spec (.of Ω)) := pullback.lift_snd _ _ _
    have hl₂fst : l₂ ≫ pullback.fst fx s = z₂ := pullback.lift_fst _ _ _
    have hl₂snd : l₂ ≫ pullback.snd fx s = 𝟙 (Spec (.of Ω)) := pullback.lift_snd _ _ _
    have ht₁fst : t₁ ≫ pullback.fst fy s = z₁ ≫ f := pullback.lift_fst _ _ _
    have ht₂fst : t₂ ≫ pullback.fst fy s = z₂ ≫ f := pullback.lift_fst _ _ _
    have ht₁snd2 : t₁ ≫ pullback.snd fy s = 𝟙 (Spec (.of Ω)) := pullback.lift_snd _ _ _
    have ht₂snd2 : t₂ ≫ pullback.snd fy s = 𝟙 (Spec (.of Ω)) := pullback.lift_snd _ _ _
    have heq1 : l₁ ≫ g = t₁ := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hg_fst, ← Category.assoc, hl₁fst, ht₁fst]
      · rw [Category.assoc, hg_snd, hl₁snd, ht₁snd2]
    have heq2 : l₂ ≫ g = t₂ := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hg_fst, ← Category.assoc, hl₂fst, ht₂fst]
      · rw [Category.assoc, hg_snd, hl₂snd, ht₂snd2]
    have heq12 : t₁ = t₂ := by
      refine pullback.hom_ext ?_ ?_
      · rw [ht₁fst, ht₂fst]
        exact hY
      · rw [ht₁snd2, ht₂snd2]
    obtain ⟨ptΩ⟩ : Nonempty ↥(Spec (.of Ω)) := inferInstance
    have hptclosed : IsClosed ({ptΩ} : Set ↥(Spec (.of Ω))) := by
      have h1 : ({ptΩ} : Set ↥(Spec (.of Ω))) = Set.univ :=
        Set.eq_univ_of_forall fun x =>
          Set.mem_singleton_iff.mpr (Subsingleton.elim x ptΩ)
      rw [h1]
      exact isClosed_univ
    have ht₁snd : t₁ ≫ pullback.snd fy s = 𝟙 (Spec (.of Ω)) :=
      pullback.lift_snd _ _ _
    haveI : IsSeparated (pullback.snd fy s) := inferInstance
    have hci : IsClosedImmersion t₁ := t₁.isClosedImmersion_of_comp_eq_id ht₁snd
    have hyclosed : IsClosed ({t₁ ptΩ} : Set ↥(pullback fy s)) := by
      have himg := (hci.isClosedEmbedding.isClosed_iff_image_isClosed).mp hptclosed
      simpa [Set.image_singleton] using himg
    have hgx₁ : g (l₁ ptΩ) = t₁ ptΩ := by
      have e := congrArg (fun m : Spec (.of Ω) ⟶ pullback fy s => m ptΩ) heq1
      simpa [Scheme.Hom.comp_apply] using e
    have hgx₂ : g (l₂ ptΩ) = t₁ ptΩ := by
      have e := congrArg (fun m : Spec (.of Ω) ⟶ pullback fy s => m ptΩ) heq2
      have e' : g (l₂ ptΩ) = t₂ ptΩ := by simpa [Scheme.Hom.comp_apply] using e
      rw [e', ← heq12]
    have hx : l₁ ptΩ = l₂ ptΩ := h Ω s (t₁ ptΩ) hyclosed (l₁ ptΩ) (l₂ ptΩ) hgx₁ hgx₂
    have hz₁pt : z₁ ptΩ = a := by
      change (Φ ≫ (pullback f f).fromSpecResidueField w ≫ pullback.fst f f) ptΩ = a
      simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
      exact hw1
    have hz₂pt : z₂ ptΩ = b := by
      change (Φ ≫ (pullback f f).fromSpecResidueField w ≫ pullback.snd f f) ptΩ = b
      simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
      exact hw2
    have ha1 : pullback.fst fx s (l₁ ptΩ) = a := by
      have e : (l₁ ≫ pullback.fst fx s) ptΩ = z₁ ptΩ :=
        congrArg (fun m : Spec (.of Ω) ⟶ X => m ptΩ) (pullback.lift_fst _ _ _)
      simpa [Scheme.Hom.comp_apply, hz₁pt] using e
    have ha2 : pullback.fst fx s (l₂ ptΩ) = b := by
      have e : (l₂ ≫ pullback.fst fx s) ptΩ = z₂ ptΩ :=
        congrArg (fun m : Spec (.of Ω) ⟶ X => m ptΩ) (pullback.lift_fst _ _ _)
      simpa [Scheme.Hom.comp_apply, hz₂pt] using e
    exact ha1.symm.trans ((congrArg (pullback.fst fx s) hx).trans ha2)
  exact key (AlgebraicClosure ↥((pullback f f).residueField w))
    (Spec.map (CommRingCat.ofHom
      (algebraMap ↥((pullback f f).residueField w)
        (AlgebraicClosure ↥((pullback f f).residueField w)))))

end HodgeAtoms.Stack
