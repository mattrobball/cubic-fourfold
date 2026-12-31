module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.principalization_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.toric_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.blowup_last_integral
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.split_torus_irreducible
import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.IsoLocus
import Hironaka.Resolution.Algebraic.Kol07.Thm36.AffineTheorem36
import Hironaka.Scheme.BlowUpSequence.Projective
import Hironaka.Scheme.ProjectiveBundle.Proper
import StacksFrontier.AlgebraicGeometry.RestrictIso
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# The principalization of an invariant ideal on a smooth toric variety is toric
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- Let `X` be a smooth complex toric variety and `T` a triple on `X` with empty boundary whose
ideal is torus-invariant and is the unit ideal on the torus. Then the canonical principalization
of `T` is a toric variety with the same torus, and the principalization morphism is equivariant. -/
theorem ToricVarietyOver.exists_principalization (X : ToricVarietyOver 𝐒) (hsm : Smooth X.X.hom)
    (T : Triple ℂ) (e : T.X.left ≅ X.X.left) (he : e.hom ≫ X.X.hom = T.X.hom)
    (hE : IsEmpty T.E.ι)
    (hI : (T.I.comap e.inv).comap X.action.smul.left = (T.I.comap e.inv).comap
      (snd (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X X.X).left)
    (hT : ∀ x ∈ Set.range X.embedding.left, x ∉ (T.I.comap e.inv).support) :
    ∃ (Y : ToricVarietyOver 𝐒) (i : Y.X.left ≅ (Hironaka.Sequence.BP T).last) (ρ : Y.X ⟶ X.X)
      (g : splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank)) ⟶ splitTorusOver 𝐒 (ULift.{0} (Fin X.rank)))
      (_ : IsIso g),
      ρ.left = i.hom ≫ (Hironaka.Sequence.BP T).composite ≫ e.hom ∧
      Y.embedding ≫ ρ = (Grp.forget (Over 𝐒)).map g ≫ X.embedding ∧
      ((Grp.forget (Over 𝐒)).map g ⊗ₘ ρ) ≫ X.action.smul = Y.action.smul ≫ ρ ∧
      ∀ y : Y.X.left,
        ρ.left y ∈ Set.range X.embedding.left ↔ y ∈ Set.range Y.embedding.left := by
  have hint : AlgebraicGeometry.IsIntegral X.X.left := X.integral
  have : IsSeparated X.X.hom := X.separated
  have : QuasiCompact X.X.hom := X.quasiCompact
  have : LocallyOfFiniteType X.X.hom := X.locallyOfFiniteType
  let G := splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))
  let eT : G.X ≅ (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin X.rank))).X :=
    (Grp.forget (Over 𝐒)).mapIso (splitTorusOverSpecIso ℂ (ULift.{0} (Fin X.rank)))
  have : IsIso eT.hom.left := ((Over.forget 𝐒).mapIso eT).isIso_hom
  have hGsm : Smooth G.X.hom := smooth_splitTorusOver X.rank
  have hGI : GeometricallyIrreducible
      (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin X.rank))).X.hom :=
    splitTorus_geometricallyIrreducible _
  have hGirr : GeometricallyIrreducible G.X.hom := by
    rw [← Over.w eT.hom]
    rw [GeometricallyIrreducible.eq_geometrically]
    refine (MorphismProperty.cancel_left_of_respectsIso _ _ _).2 ?_
    rw [← GeometricallyIrreducible.eq_geometrically]
    exact hGI
  have hGqc : QuasiCompact G.X.hom := by
    rw [← Over.w eT.hom]
    infer_instance
  have hGsep : IsSeparated G.X.hom := by
    rw [← Over.w eT.hom]
    infer_instance
  obtain ⟨P, t, La, Lq, hLa, hLq⟩ : ∃ (P : Scheme) (t : P ⟶ (G.X ⊗ X.X).left)
      (La Lq : P ⟶ (Hironaka.Sequence.BP T).last),
      IsPullback La t ((Hironaka.Sequence.BP T).composite ≫ e.hom) X.action.smul.left ∧
      IsPullback Lq t ((Hironaka.Sequence.BP T).composite ≫ e.hom) (snd G.X X.X).left := by
    let : ModObj G.X (Over.mk X.X.hom) := X.action
    exact exists_isPullback_principalization G.X X.X.hom T e he hE hI
  have : AlgebraicGeometry.IsIntegral T.X.left := by
    have : Nonempty T.X.left := ⟨e.inv (Classical.arbitrary X.X.left)⟩
    exact isIntegral_of_isOpenImmersion e.hom
  have : CompactSpace X.X.left :=
    AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace X.X.hom
  have : AlgebraicGeometry.IsNoetherian X.X.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian X.X.hom }
  have : AlgebraicGeometry.IsNoetherian T.X.left :=
    (T.X.left ↘ Spec (CommRingCat.of ℂ)).isNoetherian_of_field
  have hproj : IsGrothendieckProjective (Hironaka.Sequence.BP T).composite :=
    Scheme.BlowUpSequence.isProjective_composite _
  have hprop : IsProper (Hironaka.Sequence.BP T).composite := inferInstance
  have : Smooth ((Hironaka.Sequence.BP T).composite ≫ T.X.hom) :=
    Hironaka.Resolution.smooth_composite_BP T
  have hnormal : TauCeti.AlgebraicGeometry.IsNormalScheme (Hironaka.Sequence.BP T).last := by
    have : TauCeti.AlgebraicGeometry.IsRegular (Hironaka.Sequence.BP T).last :=
      TauCeti.AlgebraicGeometry.IsRegular.of_smooth (target := 𝐒)
        ((Hironaka.Sequence.BP T).composite ≫ T.X.hom)
    infer_instance
  have hemb : IsOpenImmersion X.embedding.left := X.embedding_isOpenImmersion
  let R : X.X.left.Opens := X.embedding.left.opensRange
  -- the principalization is an isomorphism over the torus
  have hle : e.hom ⁻¹ᵁ R ≤ (T.I.support ⊔ T.E.singularLocus).compl := by
    intro x hx h
    have h' : x ∈ ((T.I.support ⊔ T.E.singularLocus : Closeds T.X.left) : Set T.X.left) := h
    rw [Closeds.coe_sup] at h'
    rcases h' with h' | h'
    · refine hT (e.hom x) hx ?_
      rw [Scheme.IdealSheafData.support_comap]
      change e.inv (e.hom x) ∈ T.I.support
      rw [← Scheme.Hom.comp_apply, e.hom_inv_id]
      exact h'
    · have h2 : T.E.singularLocus = ⊥ := by
        simp only [Scheme.DivisorFamily.singularLocus]
        exact iSup_eq_bot.mpr fun i => hE.elim i
      rw [h2] at h'
      exact h'
  have h1 : IsIso ((Hironaka.Sequence.BP T).composite ∣_ (e.hom ⁻¹ᵁ R)) :=
    Stacks.RestrictIso.isIso_morphismRestrict_of_le _ hle (Hironaka.Sequence.BP_isIso_restrict T)
  have h2 : IsIso (e.hom ∣_ R) := inferInstance
  have hiso : IsIso (((Hironaka.Sequence.BP T).composite ≫ e.hom) ∣_ R) := by
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' h1 h2
  have : Nonempty G.X.left :=
    ⟨(1 : 𝟙_ (Over 𝐒) ⟶ G.X).left (IsLocalRing.closedPoint ℂ)⟩
  have hne : Nonempty (Hironaka.Sequence.BP T).last :=
    ⟨((inv (((Hironaka.Sequence.BP T).composite ≫ e.hom) ∣_ R))
      ⟨X.embedding.left (Classical.arbitrary G.X.left), ⟨_, rfl⟩⟩).1⟩
  have : AlgebraicGeometry.IsIntegral (Hironaka.Sequence.BP T).last :=
    isIntegral_blowUpSequence_last _ _ inferInstance inferInstance hne
  exact X.exists_of_isPullback ((Hironaka.Sequence.BP T).composite ≫ e.hom) R rfl t hLa hLq

end HodgeAtoms
