module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.FlatBaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.whiskerLeft_open_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.chart_comparison

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

universe u

namespace HodgeAtoms

/-- Let `τ : L ⊗ A ⟶ Q` be a monomorphism over `c : A ⟶ P` which carries the point `ε` of `L` to
the section `s` of `π : Q ⟶ P`. Then the preimage of `Z ⊗ P` under `X ⊗ τ` is `(Z ⊗ 1) ⊗ A`. -/
theorem isPullback_product_section {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {Z X L P Q A : C} (ι : Z ⟶ X) (ε : 𝟙_ C ⟶ L) (s : P ⟶ Q) (π : Q ⟶ P) (c : A ⟶ P)
    (τ : L ⊗ A ⟶ Q) [Mono τ] (hπ : τ ≫ π = snd L A ≫ c) (hs : s ≫ π = 𝟙 P)
    (h0 : lift (toUnit A ≫ ε) (𝟙 A) ≫ τ = c ≫ s) :
    IsPullback ((ι ⊗ₘ ε) ▷ A) (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ c))
      ((α_ X L A).hom ≫ (X ◁ τ)) (ι ⊗ₘ s) := by
  have hw : ((ι ⊗ₘ ε) ▷ A) ≫ (α_ X L A).hom ≫ (X ◁ τ) =
      lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ c) ≫ (ι ⊗ₘ s) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · have h1 : (((ι ⊗ₘ ε) ▷ A) ≫ (α_ X L A).hom) ≫ snd X (L ⊗ A) =
          snd (Z ⊗ 𝟙_ C) A ≫ lift (toUnit A ≫ ε) (𝟙 A) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, associator_hom_snd_fst, whiskerRight_fst_assoc,
            tensorHom_snd, lift_fst, comp_toUnit_assoc]
          exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ε) (toUnit_unique _ _))
        · simp
      simp only [Category.assoc, whiskerLeft_snd, tensorHom_snd, lift_snd_assoc]
      rw [← Category.assoc (α_ X L A).hom, ← Category.assoc ((ι ⊗ₘ ε) ▷ A),
        ← Category.assoc ((ι ⊗ₘ ε) ▷ A), h1, Category.assoc, h0]
  have hfst : ∀ {T : C} (a : T ⟶ (X ⊗ L) ⊗ A) (b : T ⟶ Z ⊗ P),
      a ≫ (α_ X L A).hom ≫ (X ◁ τ) = b ≫ (ι ⊗ₘ s) →
      a ≫ fst _ _ ≫ fst _ _ = b ≫ fst _ _ ≫ ι ∧
        a ≫ fst _ _ ≫ snd _ _ = toUnit T ≫ ε ∧ a ≫ snd _ _ ≫ c = b ≫ snd _ _ := by
    intro T a b h
    have h1 : a ≫ fst _ _ ≫ fst _ _ = b ≫ fst _ _ ≫ ι := by
      simpa using congrArg (· ≫ fst X Q) h
    have h2 : lift (a ≫ fst _ _ ≫ snd _ _) (a ≫ snd _ _) ≫ τ = b ≫ snd _ _ ≫ s := by
      have h3 := congrArg (· ≫ snd X Q) h
      simp only [Category.assoc, whiskerLeft_snd, tensorHom_snd] at h3
      have h4 : (α_ X L A).hom ≫ snd X (L ⊗ A) =
          lift (fst _ _ ≫ snd _ _) (snd (X ⊗ L) A) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc (α_ X L A).hom, h4, ← Category.assoc, comp_lift] at h3
      exact h3
    have h5 : a ≫ snd _ _ ≫ c = b ≫ snd _ _ := by
      have h6 := congrArg (· ≫ π) h2
      simp only [Category.assoc, hπ, hs, Category.comp_id, lift_snd_assoc] at h6
      exact h6
    refine ⟨h1, ?_, h5⟩
    have h7 : lift (a ≫ fst _ _ ≫ snd _ _) (a ≫ snd _ _) =
        lift (toUnit T ≫ ε) (a ≫ snd _ _) := by
      refine (cancel_mono τ).1 ?_
      have h8 : lift (toUnit T ≫ ε) (a ≫ snd _ _) =
          (a ≫ snd _ _) ≫ lift (toUnit A ≫ ε) (𝟙 A) := by
        rw [comp_lift, Category.comp_id, comp_toUnit_assoc]
      rw [h2, h8, Category.assoc (a ≫ snd (X ⊗ L) A), h0]
      have h9 := congrArg (· ≫ s) h5
      simp only [Category.assoc] at h9 ⊢
      exact h9.symm
    simpa only [lift_fst] using congrArg (· ≫ fst L A) h7
  refine IsPullback.of_isLimit (c := Limits.PullbackCone.mk _ _ hw)
    (Limits.PullbackCone.IsLimit.mk _
      (fun t => lift (lift (t.snd ≫ fst _ _) (toUnit _)) (t.fst ≫ snd _ _))
      (fun t => ?_) (fun t => ?_) (fun t m h1 h2 => ?_))
  · obtain ⟨h1, h2, -⟩ := hfst t.fst t.snd t.condition
    refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
    · simp only [Category.assoc, whiskerRight_fst_assoc, tensorHom_fst, lift_fst_assoc]
      exact h1.symm
    · simp only [Category.assoc, whiskerRight_fst_assoc, tensorHom_snd]
      rw [h2]
      simp only [← Category.assoc]
      exact congrArg (· ≫ ε) (toUnit_unique _ _)
    · simp
  · obtain ⟨-, -, h3⟩ := hfst t.fst t.snd t.condition
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp
    · simp only [Category.assoc, lift_snd, lift_snd_assoc]
      exact h3
  · refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_
      (toUnit_unique _ _)) ?_
    · have h3 := congrArg (· ≫ fst Z P) h2
      simp only [Category.assoc, lift_fst] at h3
      rw [lift_fst, lift_fst, Category.assoc]
      exact h3
    · have h3 := congrArg (· ≫ snd (X ⊗ L) A) h1
      simp only [Category.assoc, whiskerRight_snd] at h3
      rw [lift_snd]
      exact h3

/-- A product over `S` of two morphisms which are closed immersions is a closed immersion. -/
theorem isClosedImmersion_tensorHom_left {S : Scheme.{u}} {A B C D : Over S} (f : A ⟶ B)
    (g : C ⟶ D) [IsClosedImmersion f.left] [IsClosedImmersion g.left] :
    IsClosedImmersion (f ⊗ₘ g).left := by
  have h1 : IsClosedImmersion (f ▷ C).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      ((isPullback_whiskerRight_fst f C).map (Over.forget S)).flip (by simpa)
  have h2 : IsClosedImmersion (B ◁ g).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      ((isPullback_whiskerLeft_snd B g).map (Over.forget S)).flip (by simpa)
  rw [tensorHom_def, Over.comp_left]
  infer_instance

/-- If `φ : W ⟶ U` blows up `C`, and the open immersion `τ : U ⊗ A ⟶ Y` carries the preimage of
`C` to the preimage of `J`, then `τ` lifts to the blow-up of `Y` along `J` in a pullback square
over `φ ⊗ A`. -/
theorem exists_isPullback_blowUp_product {S : Scheme.{u}} {W U A : Over S} {Y : Scheme.{u}}
    (φ : W ⟶ U) (C : U.left.IdealSheafData) (hφ : IsBlowUp C φ.left)
    (J : Y.IdealSheafData) (τ : (U ⊗ A).left ⟶ Y) [IsOpenImmersion τ] [Flat (fst U A).left]
    (h : J.comap τ = C.comap (fst U A).left) :
    ∃ σ : (W ⊗ A).left ⟶ J.blowUp, IsPullback σ (φ ▷ A).left J.blowUpπ τ := by
  have hsq : IsPullback (fst W A).left (φ ▷ A).left φ.left (fst U A).left :=
    ((isPullback_whiskerRight_fst φ A).map (Over.forget S)).flip
  have hD : IsBlowUp (C.comap (fst U A).left) (C.comap (fst U A).left).blowUpπ :=
    Scheme.IdealSheafData.blowUp.isBlowUp _
  obtain ⟨χ, hχ⟩ := IsBlowUp.exists_isPullback_of_flat (fst U A).left hφ hD
  have he := hsq.isoIsPullback_hom_snd _ _ hχ
  have key : ∀ K : (U ⊗ A).left.IdealSheafData, K = J.comap τ → IsBlowUp K K.blowUpπ →
      ∃ ψ : K.blowUp ⟶ J.blowUp, IsPullback ψ K.blowUpπ J.blowUpπ τ := by
    rintro K rfl hK
    exact IsBlowUp.exists_isPullback_of_flat τ (Scheme.IdealSheafData.blowUp.isBlowUp J) hK
  obtain ⟨ψ, hψ⟩ := key _ h.symm hD
  have h1 : IsPullback (hsq.isoIsPullback _ _ hχ).hom (φ ▷ A).left
      (C.comap (fst U A).left).blowUpπ (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
  exact ⟨_, by simpa only [Category.id_comp] using h1.paste_horiz hψ⟩

/-- The kernel ideal of `Z ⊗ P` pulls back along `X ⊗ τ` to the preimage of the kernel ideal of
`Z ⊗ 1`. -/
theorem comap_ker_product_section {S : Scheme.{u}} {Z X L P Q A : Over S} (ι : Z ⟶ X)
    (ε : 𝟙_ (Over S) ⟶ L) (s : P ⟶ Q) (π : Q ⟶ P) (c : A ⟶ P) (τ : L ⊗ A ⟶ Q)
    [IsOpenImmersion τ.left] [IsClosedImmersion ι.left] [IsClosedImmersion ε.left]
    [IsClosedImmersion s.left] [Flat (fst (X ⊗ L) A).left]
    (hπ : τ ≫ π = snd L A ≫ c) (hs : s ≫ π = 𝟙 P)
    (h0 : lift (toUnit A ≫ ε) (𝟙 A) ≫ τ = c ≫ s) :
    (ι ⊗ₘ s).left.ker.comap ((α_ X L A).hom ≫ (X ◁ τ)).left =
      (ι ⊗ₘ ε).left.ker.comap (fst (X ⊗ L) A).left := by
  have : Mono τ := Over.mono_of_mono_left τ
  have h1 := isClosedImmersion_tensorHom_left ι s
  have h2 := isClosedImmersion_tensorHom_left ι ε
  have : IsOpenImmersion (X ◁ τ).left := (whiskerLeft_isOpenImmersion_range X τ).1
  have : IsOpenImmersion ((α_ X L A).hom ≫ (X ◁ τ)).left := by
    have : IsIso (α_ X L A).hom.left :=
      (inferInstance : IsIso ((Over.forget S).map (α_ X L A).hom))
    rw [Over.comp_left]
    infer_instance
  have sq1 := (isPullback_product_section ι ε s π c τ hπ hs h0).map (Over.forget S)
  have sq2 := (isPullback_whiskerRight_fst (ι ⊗ₘ ε) A).map (Over.forget S)
  have e1 := Scheme.IdealSheafData.ker_eq_comap_of_isPullback (ι ⊗ₘ s).left sq1
  have e2 := Scheme.IdealSheafData.ker_eq_comap_of_isPullback (ι ⊗ₘ ε).left sq2
  exact e1.symm.trans e2

end HodgeAtoms
