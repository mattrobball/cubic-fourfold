module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target_points
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.good_quotient_factorization.c.global_invariants
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weight_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.saturated_restriction.restrict_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.saturated_restriction.restrict_good_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.chart_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.principal_open
import StacksFrontier.AlgebraicGeometry.Pushout.QuasiFiniteFunctoriality

/-!
# The cartesian square of a chart of a chamber quotient

Let an affine scheme `V` with an action of `𝔾ₘ` be the base change of the spectrum of the algebra of
a monoid along a morphism to the spectrum of the algebra of a monoid of weight zero. The quotient of
the locus where a monomial is invertible is the base change of the spectrum of the algebra of the
characters of weight zero of the localized monoid.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

/-- The functions on a fibre product with the spectrum of a ring. -/
private theorem isPushout_of_isPullback_spec {R₀ R : Type} [CommRing R₀] [CommRing R]
    {V QV : Scheme.{0}} [IsAffine QV] (m : R₀ →+* R) {κ : V ⟶ Spec (CommRingCat.of R)}
    {π : V ⟶ QV} {κ₀ : QV ⟶ Spec (CommRingCat.of R₀)}
    (h : IsPullback κ π (Spec.map (CommRingCat.ofHom m)) κ₀) :
    IsPushout (CommRingCat.ofHom m) ((Scheme.ΓSpecIso (CommRingCat.of R₀)).inv ≫ κ₀.appTop)
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ κ.appTop) π.appTop := by
  refine (isPushout_appTop_of_isPullback h).of_iso (Scheme.ΓSpecIso (CommRingCat.of R₀))
    (Scheme.ΓSpecIso (CommRingCat.of R)) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom m)
  · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
  · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
  · rw [Iso.refl_hom, Category.comp_id, Iso.refl_hom, Category.id_comp]

/-- A cocartesian square of rings gives a cartesian square of affine schemes. -/
private theorem isPullback_of_isPushout_spec {R₀ R : Type} [CommRing R₀] [CommRing R]
    {P QV : Scheme.{0}} [IsAffine P] [IsAffine QV] (m : R₀ →+* R)
    {θ : P ⟶ Spec (CommRingCat.of R)} {a : P ⟶ QV} {κ₀ : QV ⟶ Spec (CommRingCat.of R₀)}
    (h : IsPushout (CommRingCat.ofHom m) ((Scheme.ΓSpecIso (CommRingCat.of R₀)).inv ≫ κ₀.appTop)
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ θ.appTop) a.appTop) :
    IsPullback θ a (Spec.map (CommRingCat.ofHom m)) κ₀ := by
  refine Stacks.AlgebraicGeometry.isPullback_of_isPushout_appTop (h.of_iso
    (Scheme.ΓSpecIso (CommRingCat.of R₀)).symm
    (Scheme.ΓSpecIso (CommRingCat.of R)).symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_)
  · exact Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom m)
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
  · rw [Iso.refl_hom, Category.comp_id, Iso.refl_hom, Category.id_comp]

/-- Every ring homomorphism to the functions on an affine scheme comes from a morphism to the
spectrum. -/
private theorem exists_hom_spec_of_ringHom {P : Scheme.{0}} [IsAffine P] {R : Type} [CommRing R]
    (G : R →+* Γ(P, ⊤)) : ∃ θ : P ⟶ Spec (CommRingCat.of R),
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ θ.appTop = CommRingCat.ofHom G := by
  refine ⟨P.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom G), CommRingCat.hom_ext <|
    RingHom.ext fun r => ?_⟩
  change (P.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom G)).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) = G r
  rw [← weightedSpecPullback_apply]
  exact (weightedSpecPullback_comp (R := CommRingCat.of R) _ _ _).trans
    (weightedSpecPullback_toSpecΓ _)

/-- The image of the inverse image of an open subset of the image of an open immersion. -/
private theorem image_top_of_eq {X Y : Scheme.{0}} (i : X ⟶ Y) [IsOpenImmersion i] (O : X.Opens)
    (U : Y.Opens) (hU : U ≤ i.opensRange) (hO : O = i ⁻¹ᵁ U) (f : O.toScheme ⟶ Y)
    [IsOpenImmersion f] (hf : f = O.ι ≫ i) : f ''ᵁ ⊤ = U := by
  subst hf hO
  rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf]
  exact inf_eq_right.mpr hU

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)

/-- Let the affine scheme `V` over `QV` be the base change of `Spec ℂ[S] ⟶ Spec ℂ[S₀]`, with an
action of `𝔾ₘ` for which the monomials have the weights `wt (f x)`. Let `V₁` be the locus where the
monomial of `s` is invertible, with an affine good quotient `P₁` over `QV`. Let `S → T` invert `s`,
and let `Q` be the monoid of the elements of `T` of weight zero. Then `P₁` is the base change of
`Spec ℂ[Q] ⟶ Spec ℂ[S₀]`. -/
private theorem exists_isPullback_of_localization {S₀ S Q T : Type} [AddCommMonoid S₀]
    [AddCommMonoid S] [AddCommMonoid Q] [AddCommMonoid T] (j₀ : S₀ →+ S) (f : S →+ T)
    (hf : Function.Injective f) (s : S) (hs : IsAddUnit (f s))
    (hsurj : ∀ y, ∃ k : ℕ, y + k • f s ∈ Set.range f) (j : Q →+ T) (hj : Function.Injective j)
    (f₀ : S₀ →+ Q) (hc : j.comp f₀ = f.comp j₀) (wt : T →+ ℤ)
    (hwt : ∀ x, wt x = 0 ↔ x ∈ Set.range j) (V QV V₁ P₁ : Over 𝐒) [IsAffine V.left]
    [IsAffine QV.left] [IsAffine V₁.left] [IsAffine P₁.left] [ModObj 𝔾 V] [actV₁ : ModObj 𝔾 V₁]
    (π : V ⟶ QV) (p₁ : V₁ ⟶ P₁) (hp₁ : actV₁.smul ≫ p₁ = snd 𝔾 V₁ ≫ p₁)
    (hgood₁ : affineGoodQuotient 𝔾 V₁ P₁ actV₁ p₁ hp₁) (i : V₁ ⟶ V) [IsModHom 𝔾 i]
    [IsOpenImmersion i.left] (a : P₁ ⟶ QV) (hpa : p₁ ≫ a = i ≫ π)
    (κ : V.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
    (κ₀ : QV.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S₀)))
    (hsq : IsPullback κ π.left
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ j₀))) κ₀)
    (hκ : ∀ x, IsWeightFunction ℂ V (wt (f x))
      (weightedSpecPullback κ (AddMonoidAlgebra.single x 1)))
    (hi : i.left ''ᵁ ⊤ = V.left.basicOpen (weightedSpecPullback κ (AddMonoidAlgebra.single s 1))) :
    ∃ θ : P₁.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ Q)),
      (∀ (q : Q) (x : S) (k : ℕ), f x = j q + k • f s →
        p₁.left.appTop (weightedSpecPullback θ (AddMonoidAlgebra.single q 1)) *
          i.left.appTop (weightedSpecPullback κ (AddMonoidAlgebra.single s 1)) ^ k =
            i.left.appTop (weightedSpecPullback κ (AddMonoidAlgebra.single x 1))) ∧
      IsPullback θ a.left
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ f₀))) κ₀ := by
  let ψ : AddMonoidAlgebra ℂ S →+* Γ(V.left, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv ≫ κ.appTop).hom
  have hψ : ∀ r, weightedSpecPullback κ r = ψ r := fun r => weightedSpecPullback_apply κ r
  let algVV₁ : Algebra Γ(V.left, ⊤) Γ(V₁.left, ⊤) := i.left.appTop.hom.toAlgebra
  let algPV₁ : Algebra Γ(P₁.left, ⊤) Γ(V₁.left, ⊤) := p₁.left.appTop.hom.toAlgebra
  have loc : IsLocalization.Away (ψ (AddMonoidAlgebra.single s 1)) Γ(V₁.left, ⊤) :=
    isLocalization_away_appTop i.left _ (by rw [hi, hψ])
  obtain ⟨𝒞, gr, h𝒞₀, h𝒞w⟩ := exists_weight_grading ℂ V₁ P₁ p₁ (congrArg CommaMorphism.left hp₁)
    hgood₁ fun _ => rfl
  have hinj : Function.Injective p₁.left.appTop :=
    (goodQuotientGlobalInvariants _ V₁ P₁ actV₁ p₁ hp₁ hgood₁).1
  have hcomm : a.left.appTop ≫ p₁.left.appTop = π.left.appTop ≫ i.left.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
    exact congrArg Scheme.Hom.appTop (congrArg CommaMorphism.left hpa)
  obtain ⟨G, hG, hGP⟩ := exists_isPushout_chart_ring j₀ f hf s hs hsurj j hj f₀ hc wt hwt
    π.left.appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S₀))).inv ≫ κ₀.appTop).hom ψ
    (isPushout_of_isPullback_spec _ hsq) (C₀ := Γ(P₁.left, ⊤)) (C := Γ(V₁.left, ⊤)) hinj
    a.left.appTop.hom (congrArg CommRingCat.Hom.hom hcomm) 𝒞 h𝒞₀ fun x =>
      (h𝒞w _ _).mpr ((hψ (AddMonoidAlgebra.single x 1) ▸ hκ x).pullback i)
  obtain ⟨θ, hθ⟩ := exists_hom_spec_of_ringHom G
  have hθ' : ∀ r, weightedSpecPullback θ r = G r := fun r =>
    (weightedSpecPullback_apply θ r).trans (ConcreteCategory.congr_hom hθ r)
  refine ⟨θ, fun q x k h => ?_, isPullback_of_isPushout_spec _ ?_⟩
  · rw [hθ', hψ, hψ]
    exact hG q x k h
  · rw [hθ]
    exact hGP

/-- Let the affine scheme `V` over `QV` be the base change of `Spec ℂ[S] ⟶ Spec ℂ[S₀]`, with an
action of `𝔾ₘ` for which the monomials have the weights `wt (f x)`. Let `V'` be an invariant open
subscheme of `V` with an affine good quotient `P` over `QV`, and `D` an affine open of `P` whose
preimage is the locus where the monomial of `s` is invertible. Let `S → T` invert `s`, and let `Q`
be the monoid of the elements of `T` of weight zero. Then `D` is the base change of
`Spec ℂ[Q] ⟶ Spec ℂ[S₀]`, such that the monomial of `q` pulls back to the quotient of the monomials
of `x` and `k • s` if `f x = j q + k • f s`. -/
theorem exists_isPullback_chamber_chart {S₀ S Q T : Type} [AddCommMonoid S₀]
    [AddCommMonoid S] [AddCommMonoid Q] [AddCommMonoid T] (j₀ : S₀ →+ S) (f : S →+ T)
    (hf : Function.Injective f) (s : S) (hs : IsAddUnit (f s))
    (hsurj : ∀ y, ∃ k : ℕ, y + k • f s ∈ Set.range f) (j : Q →+ T) (hj : Function.Injective j)
    (f₀ : S₀ →+ Q) (hc : j.comp f₀ = f.comp j₀) (wt : T →+ ℤ)
    (hwt : ∀ x, wt x = 0 ↔ x ∈ Set.range j) (V QV V' P : Over 𝐒) [IsAffine V.left]
    [IsAffine QV.left] [ModObj 𝔾 V] [actV' : ModObj 𝔾 V'] (π : V ⟶ QV) (p : V' ⟶ P)
    (hp : actV'.smul ≫ p = snd 𝔾 V' ≫ p) (hgood : affineGoodQuotient 𝔾 V' P actV' p hp)
    (i : V' ⟶ V) [IsModHom 𝔾 i] [IsOpenImmersion i.left] (a : P ⟶ QV) (hpa : p ≫ a = i ≫ π)
    (κ : V.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
    (κ₀ : QV.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S₀)))
    (hsq : IsPullback κ π.left
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ j₀))) κ₀)
    (hκ : ∀ x, IsWeightFunction ℂ V (wt (f x))
      (weightedSpecPullback κ (AddMonoidAlgebra.single x 1)))
    (hi : V.left.basicOpen (weightedSpecPullback κ (AddMonoidAlgebra.single s 1)) ≤
      i.left.opensRange) (D : P.left.Opens) (hD : IsAffineOpen D)
    (hDs : p.left ⁻¹ᵁ D =
      i.left ⁻¹ᵁ V.left.basicOpen (weightedSpecPullback κ (AddMonoidAlgebra.single s 1))) :
    ∃ θ : D.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ Q)),
      (∀ (q : Q) (x : S) (k : ℕ), f x = j q + k • f s →
        (p.left ∣_ D).appTop (weightedSpecPullback θ (AddMonoidAlgebra.single q 1)) *
          ((p.left ⁻¹ᵁ D).ι ≫ i.left).appTop
            (weightedSpecPullback κ (AddMonoidAlgebra.single s 1)) ^ k =
          ((p.left ⁻¹ᵁ D).ι ≫ i.left).appTop
            (weightedSpecPullback κ (AddMonoidAlgebra.single x 1))) ∧
      IsPullback θ (D.ι ≫ a.left)
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ f₀))) κ₀ := by
  obtain ⟨act₁, iY, iQ, p₁, hp₁, hiY, hiQ, hmod, hcompat, hp₁left, -⟩ :=
    modObjRestrict_openPreimage 𝔾 V' P actV' p hp D
  have hgood₁ := affineGoodQuotient_restrict_preimage 𝔾 V' P actV' p hp hgood D hD act₁ iY hiY iQ
    hiQ p₁ hp₁ hmod hcompat hp₁left
  have : IsAffineHom p.left := hgood.1
  have hV₁ : IsAffine (Over.mk ((p.left ⁻¹ᵁ D).ι ≫ V'.hom)).left := hD.preimage p.left
  have hP₁ : IsAffine (Over.mk (D.ι ≫ P.hom)).left := hD
  have : IsOpenImmersion (iY ≫ i).left := by
    rw [Over.comp_left, hiY]
    infer_instance
  have : IsModHom 𝔾 (iY ≫ i) := inferInstance
  have h1 : (iY ≫ i).left ''ᵁ ⊤ =
      V.left.basicOpen (weightedSpecPullback κ (AddMonoidAlgebra.single s 1)) :=
    image_top_of_eq i.left _ _ hi hDs _ (by rw [Over.comp_left, hiY])
  obtain ⟨θ, hθ, hP⟩ := exists_isPullback_of_localization j₀ f hf s hs hsurj j hj f₀ hc wt hwt V QV
    (Over.mk ((p.left ⁻¹ᵁ D).ι ≫ V'.hom)) (Over.mk (D.ι ≫ P.hom)) π p₁ hp₁ hgood₁ (iY ≫ i)
    (iQ ≫ a) (by rw [← Category.assoc, hcompat, Category.assoc, hpa, Category.assoc]) κ κ₀ hsq hκ h1
  rw [hp₁left, Over.comp_left, hiY] at hθ
  rw [Over.comp_left, hiQ] at hP
  exact ⟨θ, hθ, hP⟩

end HodgeAtoms
