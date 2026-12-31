module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_map_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_map_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_rational_section_pullback_ne_zero

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Isomorphism invariance of `firstChernNormalizedDivisor`: given an isomorphism `M₁ ≅ M₂` of
invertible `𝒪_W`-modules on an integral closed substack `W` of `Y` and a nonzero rational section
`s₁` of `M₁`, there exists a nonzero rational section `s₂` of `M₂` whose normalized section divisor
agrees with that of `s₁` for every normalization datum `a` of `W` and every degree `d`. -/
@[blueprint "first_chern_normalized_divisor_of_iso"]
theorem firstChernNormalizedDivisor_of_iso
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (M₁ M₂ : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hM₁ : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) M₁)
    (hM₂ : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) M₂)
    (hiso : Nonempty (M₁ ≅ M₂))
    (s₁ : rationalSection W.W.toStack M₁)
    (hs₁ : s₁ ≠ zeroRationalSection W.W.toStack M₁) :
    ∃ (s₂ : rationalSection W.W.toStack M₂)
      (hs₂ : s₂ ≠ zeroRationalSection W.W.toStack M₂),
      ∀ (a : normalizationDatum Y W) (d : ℤ),
        firstChernNormalizedDivisor Y W hWDM M₂ hM₂ s₂ hs₂ a d =
          firstChernNormalizedDivisor Y W hWDM M₁ hM₁ s₁ hs₁ a d := by
  obtain ⟨e⟩ := hiso
  let s₂ := rationalSectionMapIso e s₁
  have hs₂ : s₂ ≠ zeroRationalSection W.W.toStack M₂ :=
    rationalSectionMapIso_ne_zero e s₁ hs₁
  refine ⟨s₂, hs₂, ?_⟩
  intro a d
  let hPts := points_map_continuous_existsUnique
    (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
  let fPts := hPts.choose
  let hfPts := hPts.choose_spec.1.1
  let hfPtsEq := hPts.choose_spec.1.2
  let hPullDense := fun A hOpen hDense =>
    normalization_points_dense_preimage Y W a fPts hfPts hfPtsEq A hOpen hDense
  let P₁ := rationalSectionPullbackTarget a.nu.left a.sourceWhole.isDeligneMumford hWDM M₁
  let P₂ := rationalSectionPullbackTarget a.nu.left a.sourceWhole.isDeligneMumford hWDM M₂
  let t₁ : rationalSection a.source.X P₁ := rationalSectionPullback a.nu.left
    a.sourceWhole.isDeligneMumford hWDM M₁ fPts hfPts hfPtsEq hPullDense s₁
  let t₂ : rationalSection a.source.X P₂ := rationalSectionPullback a.nu.left
    a.sourceWhole.isDeligneMumford hWDM M₂ fPts hfPts hfPtsEq hPullDense s₂
  letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf a.source.X.toSchPseudofunctor) P₁ :=
    isInvertible_rationalSectionPullbackTarget a.nu.left a.sourceWhole.isDeligneMumford hWDM M₁ hM₁
  letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf a.source.X.toSchPseudofunctor) P₂ :=
    isInvertible_rationalSectionPullbackTarget a.nu.left a.sourceWhole.isDeligneMumford hWDM M₂ hM₂
  have ht₁ : t₁ ≠ zeroRationalSection a.source.X P₁ :=
    normalization_rationalSectionPullback_ne_zero Y W a hWDM M₁ fPts hfPts hfPtsEq hPullDense s₁ hs₁
  have ht₂ : t₂ ≠ zeroRationalSection a.source.X P₂ :=
    normalization_rationalSectionPullback_ne_zero Y W a hWDM M₂ fPts hfPts hfPtsEq hPullDense s₂ hs₂
  obtain ⟨ι, hι⟩ := rationalSectionPullback_rationalSectionMapIso a.nu.left
    a.sourceWhole.isDeligneMumford hWDM e fPts hfPts hfPtsEq hPullDense s₁
  have htransport : t₂ = rationalSectionMapIso ι t₁ := hι
  have horder (D : IntegralClosedSubstack a.source) :
      sectionOrder Y W a P₂ t₂ ht₂ D = sectionOrder Y W a P₁ t₁ ht₁ D := by
    have hcongr : ∀ (x y : rationalSection a.source.X P₂)
        (hx : x ≠ zeroRationalSection a.source.X P₂)
        (hy : y ≠ zeroRationalSection a.source.X P₂), x = y →
        sectionOrder Y W a P₂ x hx D = sectionOrder Y W a P₂ y hy D := by
      intro x y hx hy h
      cases h
      rfl
    exact (hcongr t₂ (rationalSectionMapIso ι t₁) ht₂
      (rationalSectionMapIso_ne_zero ι t₁ ht₁) htransport).trans
      (sectionOrder_rationalSectionMapIso Y W a P₁ P₂ ι t₁ ht₁ D)
  rw [firstChernNormalizedDivisor_eq_sectionDivisor, firstChernNormalizedDivisor_eq_sectionDivisor]
  ext i
  change sectionDivisor Y W a P₂ t₂ ht₂ d i = sectionDivisor Y W a P₁ t₁ ht₁ d i
  rw [sectionDivisor_apply Y W a P₂ t₂ ht₂ d i,
    sectionDivisor_apply Y W a P₁ t₁ ht₁ d i]
  exact congrArg (fun z : ℤ => (z : ℚ)) (horder i.val)

end HodgeAtoms.Stack
