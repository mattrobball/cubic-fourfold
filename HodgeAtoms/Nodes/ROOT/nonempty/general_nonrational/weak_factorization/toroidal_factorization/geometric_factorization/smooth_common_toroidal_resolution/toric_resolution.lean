module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.BR
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.group_action_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.split_torus_irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.toric_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.toric_morphism_to_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.blowup_last_integral
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Theorem36Assembly
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ClassClosure
import Hironaka.Scheme.BlowUpSequence.Projective
import Hironaka.Scheme.ProjectiveBundle.Proper
import StacksFrontier.AlgebraicGeometry.RestrictIso
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Smooth

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ModObj
  TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Kollár's functorial resolution of a toric variety over `ℂ` is a toric variety with the same
torus, the resolution morphism is equivariant, and the torus is exactly the preimage of the
torus. -/
theorem ToricVarietyOver.exists_functorialResolution (X : ToricVarietyOver 𝐒) :
    letI : X.X.left.Over 𝐒 := ⟨X.X.hom⟩
    have : LocallyOfFiniteType (X.X.left ↘ 𝐒) := X.locallyOfFiniteType
    have : QuasiCompact (X.X.left ↘ 𝐒) := X.quasiCompact
    have : IsSeparated (X.X.left ↘ 𝐒) := X.separated
    ∃ (Y : ToricVarietyOver 𝐒)
      (i : Y.X.left ≅ ((Hironaka.Resolution.BRFunctor ℂ).seq X.X.left).last) (ρ : Y.X ⟶ X.X)
      (g : splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank)) ⟶ splitTorusOver 𝐒 (ULift.{0} (Fin X.rank)))
      (_ : IsIso g),
      ρ.left = i.hom ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X.X.left).composite ∧
      Y.embedding ≫ ρ = (Grp.forget (Over 𝐒)).map g ≫ X.embedding ∧
      ((Grp.forget (Over 𝐒)).map g ⊗ₘ ρ) ≫ X.action.smul = Y.action.smul ≫ ρ ∧
      ∀ y : Y.X.left,
        ρ.left y ∈ Set.range X.embedding.left ↔ y ∈ Set.range Y.embedding.left := by
  let : X.X.left.Over 𝐒 := ⟨X.X.hom⟩
  have : AlgebraicGeometry.IsIntegral X.X.left := X.integral
  have : IsSeparated (X.X.left ↘ 𝐒) := X.separated
  have : LocallyOfFiniteType (X.X.left ↘ 𝐒) := X.locallyOfFiniteType
  have : QuasiCompact (X.X.left ↘ 𝐒) := X.quasiCompact
  -- the torus, transported from the split torus over `ℂ`
  let T := splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))
  let eT : T.X ≅ (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin X.rank))).X :=
    (Grp.forget (Over 𝐒)).mapIso (splitTorusOverSpecIso ℂ (ULift.{0} (Fin X.rank)))
  have : Smooth (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin X.rank))).X.hom :=
    (TauCeti.DiagonalizableGroup.smooth_groupScheme_iff ℂ 1 _).mpr fun g hg => by simpa using hg
  have hGI : GeometricallyIrreducible
      (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin X.rank))).X.hom :=
    splitTorus_geometricallyIrreducible _
  have : IsIso eT.hom.left := ((Over.forget 𝐒).mapIso eT).isIso_hom
  have hTsm : Smooth T.X.hom := by
    rw [← Over.w eT.hom]
    infer_instance
  have hTirr : GeometricallyIrreducible T.X.hom := by
    rw [← Over.w eT.hom]
    rw [GeometricallyIrreducible.eq_geometrically]
    refine (MorphismProperty.cancel_left_of_respectsIso _ _ _).2 ?_
    rw [← GeometricallyIrreducible.eq_geometrically]
    exact hGI
  have hTqc : QuasiCompact T.X.hom := by
    rw [← Over.w eT.hom]
    infer_instance
  have hTsep : IsSeparated T.X.hom := by
    rw [← Over.w eT.hom]
    infer_instance
  have : IsSeparated X.X.hom := X.separated
  have : LocallyOfFiniteType X.X.hom := X.locallyOfFiniteType
  have : QuasiCompact X.X.hom := X.quasiCompact
  set S := (Hironaka.Resolution.BRFunctor ℂ).seq X.X.left with hS
  let π : Over.mk (S.composite ≫ X.X.hom) ⟶ X.X := Over.homMk S.composite rfl
  obtain ⟨act, hsmul⟩ : ∃ act : ModObj T.X (Over.mk (S.composite ≫ X.X.hom)),
      act.smul ≫ π = T.X ◁ π ≫ X.action.smul := by
    let : ModObj T.X (Over.mk (X.X.left ↘ 𝐒)) := X.action
    obtain ⟨act, hact⟩ := groupFunctorialResolutionActionLift T.X (Y := X.X.left)
    exact ⟨act, hact.smul_hom⟩
  have hXre : X.X.left.IsReducedEquidimensional ℂ :=
    Hironaka.Resolution.isReducedEquidimensional_of_isIntegral _
  have hiso : IsIso (S.composite ∣_ (X.X.left ↘ 𝐒).smoothLocus) :=
    Hironaka.Resolution.BR_isIso_over_smoothLocus_of_class X.X.left hXre
  have hsm : Smooth (S.composite ≫ X.X.hom) :=
    Hironaka.Resolution.BR_smooth_last_of_class X.X.left hXre
  have : CompactSpace X.X.left :=
    AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace X.X.hom
  have : AlgebraicGeometry.IsNoetherian X.X.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian X.X.hom }
  have hproj : IsGrothendieckProjective S.composite :=
    Scheme.BlowUpSequence.isProjective_composite S
  have hprop : IsProper S.composite := inferInstance
  have hnormal : TauCeti.AlgebraicGeometry.IsNormalScheme S.last := by
    have : TauCeti.AlgebraicGeometry.IsRegular S.last :=
      TauCeti.AlgebraicGeometry.IsRegular.of_smooth (S.composite ≫ X.X.hom)
    infer_instance
  -- the torus lies in the smooth locus, hence lifts to the resolution
  have hemb : IsOpenImmersion X.embedding.left := X.embedding_isOpenImmersion
  have hsl : ∀ t : T.X.left, X.embedding.left t ∈ (X.X.left ↘ 𝐒).smoothLocus := by
    intro t
    have h1 : Smooth (X.embedding.left ≫ X.X.hom) := by
      rw [Over.w X.embedding]
      exact hTsm
    have h2 := Scheme.Hom.preimage_smoothLocus_eq X.embedding.left X.X.hom
    rw [Scheme.Hom.smoothLocus_eq_top (X.embedding.left ≫ X.X.hom)] at h2
    have h3 : t ∈ X.embedding.left ⁻¹ᵁ X.X.hom.smoothLocus := by rw [h2]; trivial
    exact h3
  have hR : IsIso (S.composite ∣_ X.embedding.left.opensRange) := by
    refine Stacks.RestrictIso.isIso_morphismRestrict_of_le _ ?_ hiso
    rintro _ ⟨t, rfl⟩
    exact hsl t
  have hne : Nonempty S.last :=
    ⟨((inv (S.composite ∣_ X.embedding.left.opensRange))
      ⟨X.embedding.left ((1 : 𝟙_ (Over 𝐒) ⟶ T.X).left (IsLocalRing.closedPoint ℂ)), ⟨_, rfl⟩⟩).1⟩
  have hint : AlgebraicGeometry.IsIntegral S.last :=
    isIntegral_blowUpSequence_last _ S inferInstance inferInstance hne
  exact X.exists_of_action S.composite X.embedding.left.opensRange rfl act hsmul

/-- Kollár's functorial resolution of a toric variety over `ℂ` is a toric variety, and the
resolution morphism is a toric morphism under which the torus is exactly the preimage of the
torus. -/
@[blueprint "toric_variety_resolution"]
theorem exists_toricVarietyOver_resolution (X : ToricVarietyOver 𝐒) :
    letI : X.X.left.Over 𝐒 := ⟨X.X.hom⟩
    have : LocallyOfFiniteType (X.X.left ↘ 𝐒) := X.locallyOfFiniteType
    have : QuasiCompact (X.X.left ↘ 𝐒) := X.quasiCompact
    have : IsSeparated (X.X.left ↘ 𝐒) := X.separated
    ∃ (Y : ToricVarietyOver 𝐒)
      (i : Y.X.left ≅ ((Hironaka.Resolution.BRFunctor ℂ).seq X.X.left).last) (ρ : Y.X ⟶ X.X),
      ρ.left = i.hom ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X.X.left).composite ∧
      IsToricMorphism (X := Y.toComplex) (X' := X.toComplex) ρ ∧
      ∀ y : Y.X.left,
        ρ.left y ∈ Set.range X.embedding.left ↔ y ∈ Set.range Y.embedding.left := by
  obtain ⟨Y, i, ρ, g, -, h1, h2, h3, h4⟩ := X.exists_functorialResolution
  exact ⟨Y, i, ρ, h1, ToricVarietyOver.isToricMorphism_toComplex Y X ρ g h2 h3, h4⟩

end HodgeAtoms
