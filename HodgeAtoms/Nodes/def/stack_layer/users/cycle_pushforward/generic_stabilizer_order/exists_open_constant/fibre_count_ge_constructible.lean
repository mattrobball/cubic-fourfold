module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Constructible
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.fibre_count_ge_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.fibre_count_ge_constructible_affine
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.spectral_constructible_isCompact

public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For the geometric fibre count `d` of a finite, formally unramified morphism `p : I ⟶ T`
locally of finite presentation, every superlevel set `{s | m ≤ d s}` is constructible: its
complement is open and retrocompact (quasi-compact opens of `T` are finite unions of affine
opens, on which constructibility holds by `fibre_count_ge_constructible_affine` and the
prespectral affine pieces are quasi-separated, so constructible opens are compact); the
complement of a constructible set is constructible. -/
@[blueprint "fibre_count_ge_constructible"]
theorem fibre_count_ge_constructible {I T : Scheme.{u}} (p : I ⟶ T) [IsFinite p]
    [FormallyUnramified p] [LocallyOfFinitePresentation p] (d : T → ℕ)
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ T),
      Finite {σ : Spec (.of K) ⟶ I // σ ≫ p = g} ∧
        Nat.card {σ : Spec (.of K) ⟶ I // σ ≫ p = g} = d (g default)) :
    ∀ m : ℕ, IsConstructible {s : T | m ≤ d s} := by
  classical
  intro m
  have hSclosed : IsClosed {s : T | m ≤ d s} := fibre_count_ge_closed p d hd m
  have hRetro : IsRetrocompact ({s : T | m ≤ d s}ᶜ) := by
    intro V hVc hVo
    let 𝔘 : T.Opens := ⟨V, hVo⟩
    obtain ⟨Us, hsub, hfin, heq⟩ := T.isBasis_affineOpens.exists_finite_of_isCompact (U := 𝔘) hVc
    have hUeq : V = ⋃ U' ∈ Us, (U' : Set T) := by
      have h2 := congrArg (fun W : T.Opens ↦ (W : Set T)) heq
      rwa [Opens.coe_sSup] at h2
    rw [hUeq, Set.inter_iUnion₂]
    refine hfin.isCompact_biUnion fun U' hU' => ?_
    have hUaff : IsAffine (Scheme.Opens.toScheme U') := hsub hU'
    have : CompactSpace (Scheme.Opens.toScheme U') :=
      inferInstanceAs (CompactSpace (Scheme.Opens.toScheme U'))
    have : QuasiSeparatedSpace (Scheme.Opens.toScheme U') :=
      inferInstanceAs (QuasiSeparatedSpace (Scheme.Opens.toScheme U'))
    have : PrespectralSpace (Scheme.Opens.toScheme U') :=
      inferInstanceAs (PrespectralSpace (Scheme.Opens.toScheme U'))
    -- the restricted morphism over the affine open
    let j : Scheme.Opens.toScheme U' ⟶ T := Scheme.Opens.ι U'
    have hemb : IsOpenEmbedding j := j.isOpenEmbedding
    let p' : Limits.pullback j p ⟶ Scheme.Opens.toScheme U' := Limits.pullback.fst j p
    have : IsFinite p' := inferInstance
    have : FormallyUnramified p' :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback j p).flip ‹FormallyUnramified p›
    have : LocallyOfFinitePresentation p' := inferInstance
    let d' : Scheme.Opens.toScheme U' → ℕ := fun x => d (j x)
    have hd' : ∀ (K : Type u) [Field K] [IsAlgClosed K]
        (g' : Spec (.of K) ⟶ Scheme.Opens.toScheme U'),
        Finite {σ : Spec (.of K) ⟶ Limits.pullback j p // σ ≫ p' = g'} ∧
          Nat.card {σ : Spec (.of K) ⟶ Limits.pullback j p // σ ≫ p' = g'}
            = d' (g' default) := by
      intro K hK hAlg g'
      let A := {σI : Spec (.of K) ⟶ I // σI ≫ p = g' ≫ j}
      have hA := hd K (g' ≫ j)
      have e : {σ : Spec (.of K) ⟶ Limits.pullback j p // σ ≫ p' = g'} ≃ A := {
        toFun := fun σ => ⟨σ.1 ≫ Limits.pullback.snd j p, by
          have hcond : Limits.pullback.fst j p ≫ j = Limits.pullback.snd j p ≫ p :=
            Limits.pullback.condition
          have hσ : σ.1 ≫ Limits.pullback.fst j p = g' := σ.2
          calc σ.1 ≫ (Limits.pullback.snd j p ≫ p)
              = σ.1 ≫ (Limits.pullback.fst j p ≫ j) := by rw [← hcond]
            _ = (σ.1 ≫ Limits.pullback.fst j p) ≫ j := by rw [Category.assoc]
            _ = g' ≫ j := by rw [hσ]⟩
        invFun := fun τ => ⟨Limits.pullback.lift g' τ.1 τ.2.symm, by
          show Limits.pullback.lift g' τ.1 τ.2.symm ≫ Limits.pullback.fst j p = g'
          exact Limits.pullback.lift_fst _ _ _⟩
        left_inv := fun σ => by
          apply Subtype.ext
          apply Limits.pullback.hom_ext
          · rw [Limits.pullback.lift_fst]
            exact σ.2.symm
          · exact Limits.pullback.lift_snd _ _ _
        right_inv := fun τ => Subtype.ext (Limits.pullback.lift_snd _ _ _)
      }
      have := hA.1
      refine ⟨Finite.of_equiv _ e.symm, ?_⟩
      rw [Nat.card_congr e]
      have hpt : d' (g' default) = d ((g' ≫ j) default) := rfl
      rw [hpt]
      exact hA.2
    -- constructibility in the affine open, from the affine case
    have hCA : IsConstructible {x : Scheme.Opens.toScheme U' | m ≤ d' x} :=
      fibre_count_ge_constructible_affine p' d' hd' m
    have hSset : (Scheme.Opens.ι U') ⁻¹' {s : T | m ≤ d s}
        = {x : Scheme.Opens.toScheme U' | m ≤ d' x} := by
      ext x
      rfl
    rw [← hSset] at hCA
    have hCUc : IsConstructible ((Scheme.Opens.ι U') ⁻¹' {s : T | m ≤ d s}ᶜ) := by
      rw [Set.preimage_compl]
      exact hCA.compl
    have hCompact : IsCompact ((Scheme.Opens.ι U') ⁻¹' {s : T | m ≤ d s}ᶜ) :=
      spectral_constructible_isCompact hCUc
    have hImgCompact :
        IsCompact ((Scheme.Opens.ι U') '' ((Scheme.Opens.ι U') ⁻¹' {s : T | m ≤ d s}ᶜ)) :=
      hCompact.image hemb.continuous
    have hImgEq : (Scheme.Opens.ι U') '' ((Scheme.Opens.ι U') ⁻¹' {s : T | m ≤ d s}ᶜ)
        = {s : T | m ≤ d s}ᶜ ∩ (U' : Set T) := by
      rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
    rw [hImgEq] at hImgCompact
    exact hImgCompact
  have hUcon : IsConstructible ({s : T | m ≤ d s}ᶜ) :=
    hRetro.isConstructible hSclosed.isOpen_compl
  have hC : IsConstructible ({s : T | m ≤ d s}ᶜ)ᶜ := hUcon.compl
  rwa [compl_compl] at hC

end HodgeAtoms.Stack.IntegralSubstack
