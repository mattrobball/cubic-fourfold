module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.toric_refinement_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.restricted_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_to_over_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.toric_modification
import TauCeti.AlgebraicGeometry.Scheme.Normal
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.Separated

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- An open subscheme of a complex toric variety which contains the torus and is stable under
the torus action is a toric variety with the same torus. -/
theorem exists_toricVariety_of_invariant_open (X : ToricVariety) {Y : Scheme}
    (j : Y ⟶ X.X.left) [IsOpenImmersion j] [QuasiCompact j]
    (hT : Set.range X.embedding.left ⊆ Set.range j)
    (a : (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X ⊗ Over.mk (j ≫ X.X.hom) ⟶
      Over.mk (j ≫ X.X.hom))
    (ha : a ≫ (Over.homMk j rfl : Over.mk (j ≫ X.X.hom) ⟶ X.X) =
      ((TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X ◁
        (Over.homMk j rfl : Over.mk (j ≫ X.X.hom) ⟶ X.X)) ≫ X.action.smul) :
    ∃ (Z : ToricVariety) (i : Z.X.left ≅ Y)
      (β : TauCeti.SplitTorus.groupScheme ℂ (Fin Z.rank) ≅
        TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)),
      Z.X.hom = i.hom ≫ j ≫ X.X.hom ∧
        Z.embedding.left ≫ i.hom ≫ j = β.hom.hom.hom.left ≫ X.embedding.left := by
  have : IsIntegral X.X.left := X.integral
  have : IsSeparated X.X.hom := X.separated
  have : LocallyOfFiniteType X.X.hom := X.locallyOfFiniteType
  have : QuasiCompact X.X.hom := X.quasiCompact
  have : IsOpenImmersion X.embedding.left := X.embedding_isOpenImmersion
  have : TauCeti.AlgebraicGeometry.IsNormalScheme X.X.left := X.toToricVarietyOver.normal
  have hne : Nonempty Y := by
    obtain ⟨t⟩ : Nonempty (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X.left :=
      ⟨(1 : 𝟙_ (Over 𝐒) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X).left
        (IsLocalRing.closedPoint ℂ)⟩
    obtain ⟨y, -⟩ := hT ⟨t, rfl⟩
    exact ⟨y⟩
  have : IsIntegral Y := isIntegral_of_isOpenImmersion j
  have : TauCeti.AlgebraicGeometry.IsNormalScheme Y :=
    TauCeti.AlgebraicGeometry.IsNormalScheme.of_isOpenImmersion j
  have : IsOpenImmersion X.toToricVarietyOver.embedding.left :=
    X.toToricVarietyOver.embedding_isOpenImmersion
  have hR : (X.toToricVarietyOver.embedding.left.opensRange : Set X.toToricVarietyOver.X.left) =
      Set.range X.toToricVarietyOver.embedding.left := rfl
  have hRj : X.toToricVarietyOver.embedding.left.opensRange ≤ j.opensRange := by
    intro x hx
    have hx' : x ∈ Set.range X.toToricVarietyOver.embedding.left := hx
    rw [range_embedding_toToricVarietyOver X] at hx'
    exact hT hx'
  let j' : Y ⟶ X.toToricVarietyOver.X.left := j
  have : IsOpenImmersion j' := inferInstanceAs (IsOpenImmersion j)
  have : QuasiCompact j' := inferInstanceAs (QuasiCompact j)
  have : IsSeparated j' := IsSeparated.isSeparated_of_mono j'
  have : IsIso (j' ∣_ X.toToricVarietyOver.embedding.left.opensRange) := by
    have : IsOpenImmersion (j' ∣_ X.toToricVarietyOver.embedding.left.opensRange) :=
      IsZariskiLocalAtTarget.restrict (P := @IsOpenImmersion) inferInstance _
    have : Surjective (j' ∣_ X.toToricVarietyOver.embedding.left.opensRange) := by
      refine ⟨fun y => ?_⟩
      obtain ⟨z, hz⟩ := hRj y.2
      refine ⟨⟨z, by change j' z ∈ X.toToricVarietyOver.embedding.left.opensRange; rw [show j' z = y.1 from hz]; exact y.2⟩,
        ?_⟩
      apply Subtype.ext
      exact (morphismRestrict_base_coe j' _ _).trans hz
    exact (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, this⟩
  let ψ : (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X ⟶
      (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X := (eTop X.rank).hom.hom.hom
  have hψmon : IsMonHom ψ := inferInstanceAs (IsMonHom (eTop X.rank).hom.hom.hom)
  let J : Over.mk (j ≫ X.X.hom) ⟶ X.X := Over.homMk j rfl
  have : Mono J := ⟨fun f g h => Over.OverMorphism.ext
    ((cancel_mono j).mp (congrArg CommaMorphism.left h))⟩
  let : ModObj (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X X.X := X.toToricVarietyOver.action
  obtain ⟨act, hact⟩ := exists_modObj_of_mono
    (T := (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X) J
    ((ψ ▷ Over.mk (j ≫ X.X.hom)) ≫ a) (by
      have h1 : γ[(splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X, X.X] =
          (ψ ▷ X.X) ≫ X.action.smul := toOver_smul X
      rw [Category.assoc, ha, h1]
      exact (whisker_exchange_assoc ψ J X.action.smul).symm)
  obtain ⟨Y', i, ρ, g, hg, hρl, hρe, -, -⟩ :=
    ToricVarietyOver.exists_of_action X.toToricVarietyOver j' _ hR act hact.smul_hom
  obtain ⟨eY, hY1, -⟩ := Y'.exists_toComplex_torusIso
  let gg : splitTorusOver 𝐒 (ULift.{0} (Fin Y'.rank)) ⟶
      splitTorusOver 𝐒 (ULift.{0} (Fin X.rank)) := g
  have : IsIso gg := hg
  refine ⟨Y'.toComplex, i, eY ≪≫ asIso gg ≪≫ eTop X.rank, ?_, ?_⟩
  · have h := Over.w ρ
    rw [hρl, Category.assoc] at h
    exact h.symm
  · have h1 : Y'.toComplex.embedding.left = eY.hom.hom.hom.left ≫ Y'.embedding.left :=
      congrArg CommaMorphism.left hY1
    have h2 : Y'.embedding.left ≫ ρ.left =
        gg.hom.hom.left ≫ X.toToricVarietyOver.embedding.left :=
      congrArg CommaMorphism.left hρe
    have h3 : X.toToricVarietyOver.embedding.left = ψ.left ≫ X.embedding.left :=
      congrArg CommaMorphism.left (toOver_embedding X)
    rw [hρl] at h2
    refine (congrArg (· ≫ i.hom ≫ j) h1).trans ((Category.assoc _ _ _).trans
      ((congrArg (eY.hom.hom.hom.left ≫ ·) (h2.trans (congrArg (gg.hom.hom.left ≫ ·) h3))).trans ?_))
    exact (congrArg (eY.hom.hom.hom.left ≫ ·) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm

end HodgeAtoms
