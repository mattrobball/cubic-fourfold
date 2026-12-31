module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup.bundle_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup.colon_ideal
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Defs
public import Hironaka.Scheme.BlowUp.Glue.Global
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.RegularLocalRing.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup.affine_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup.generic_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup.local_generator
import Hironaka.Scheme.Modules.Sections
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (E : X.Modules)
  [E.IsQuasicoherent] (l : ∀ (U : X.affineOpens) [Nonempty U.1],
    Γ(E, U) →ₗ[Γ(X, U)] X.functionField) (I : X.IdealSheafData)

/-- Near a point with regular local ring the ideal sheaf defined by the linear maps `l` is the
image of a multiple of `l`, and this multiple has no common denominator. -/
theorem exists_affine_generator (hE : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(E, U))
    (hl : ∀ (U V : X.affineOpens) [Nonempty U.1] [Nonempty V.1] (h : U.1 ≤ V.1),
      ∃ c : X.functionField, c ≠ 0 ∧ ∀ m, l U (E.restrictionMap h m) = c * l V m)
    (hl0 : ∀ (U : X.affineOpens) [Nonempty U.1], ∃ s, l U s ≠ 0)
    (hI : ∀ (U : X.affineOpens) [Nonempty U.1], I.ideal U = colonIdeal (l U)) (x : X)
    (hx : IsRegularLocalRing (X.presheaf.stalk x)) (O : X.Opens) (hxO : x ∈ O) :
    ∃ (W : X.affineOpens) (_ : Nonempty W.1) (k : Γ(E, W) →ₗ[Γ(X, W)] Γ(X, W))
      (h : X.functionField), x ∈ W.1 ∧ W.1 ≤ O ∧ h ≠ 0 ∧
      (∀ m, algebraMap Γ(X, W) X.functionField (k m) = h * l W m) ∧
      I.ideal W = LinearMap.range k ∧
      ∀ c : X.functionField, (∀ m, c * algebraMap Γ(X, W) X.functionField (k m) ∈
        (algebraMap Γ(X, W) X.functionField).range) →
          c ∈ (algebraMap Γ(X, W) X.functionField).range := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUO⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxO O.isOpen
  let U' : X.affineOpens := ⟨U, hU⟩
  have hUn : Nonempty U'.1 := ⟨⟨x, hxU⟩⟩
  have := hE U'
  have : IsNoetherianRing Γ(X, U'.1) := IsLocallyNoetherian.component_noetherian U'
  have : IsFractionRing Γ(X, U'.1) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U'.1 U'.2
  let y : U'.1 := ⟨x, hxU⟩
  have : IsRegularLocalRing (X.presheaf.stalk (y : X)) := hx
  let := X.presheaf.algebra_section_stalk y
  have : IsScalarTower Γ(X, U'.1) (X.presheaf.stalk (y : X)) X.functionField :=
    functionField_isScalarTower X U'.1 y
  have : IsLocalization.AtPrime (X.presheaf.stalk (y : X)) (U'.2.primeIdealOf y).asIdeal :=
    U'.2.isLocalization_stalk y
  obtain ⟨s, hs⟩ := hl0 U'
  obtain ⟨f, hf, h, hh, h1, h2⟩ := exists_colon_generator (l U') s hs
    (U'.2.primeIdealOf y).asIdeal (X.presheaf.stalk (y : X))
  obtain ⟨W, hWU, hxW, hWf⟩ : ∃ (W : X.affineOpens) (h : W.1 ≤ U'.1), x ∈ W.1 ∧
      letI := (X.presheaf.map (homOfLE h).op).hom.toAlgebra; IsLocalization.Away f Γ(X, W.1) :=
    ⟨X.affineBasicOpen f, X.basicOpen_le f,
      (U'.2.mem_basicOpen_iff_notMem_primeIdealOf y f).mpr hf, U'.2.isLocalization_basicOpen f⟩
  let := (X.presheaf.map (homOfLE hWU).op).hom.toAlgebra
  have hWn : Nonempty W.1 := ⟨⟨x, hxW⟩⟩
  have : IsScalarTower Γ(X, U'.1) Γ(X, W.1) X.functionField :=
    IsScalarTower.of_algebraMap_eq fun r =>
      (X.presheaf.germ_res_apply (homOfLE hWU) _ _ r).symm
  obtain ⟨c, hc, hcl⟩ := hl W U' hWU
  obtain ⟨k, hk, hkr, hk3⟩ := colonIdeal_eq_range f (l U') (c⁻¹ • l W) (E.restrictionMap hWU)
    (Scheme.Modules.span_range_restrictionMap_eq_top E W.2 U'.2 hWU)
    (fun m => by
      rw [LinearMap.smul_apply, hcl, smul_eq_mul, inv_mul_cancel_left₀ hc]) h hh h1 h2
  refine ⟨W, hWn, k, h * c⁻¹, hxW, hWU.trans hUO, mul_ne_zero hh (inv_ne_zero hc), fun m => ?_,
    ?_, hk3⟩
  · rw [hk, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
  · rw [hI W, ← hkr]
    exact (colonIdeal_congr (inv_ne_zero hc) fun m => rfl).symm

omit [IsLocallyNoetherian X] in
/-- Let `r : Y ⟶ X` be a closed subscheme `i` of the projective bundle of `E` with a dense point
`q` over the generic point of `X`, and let the linear maps `l` give `q`. Over an affine open subset
where the ideal sheaf `I` is the image of a multiple of `l`, `Y` is the affine blow-up of `I`. -/
theorem exists_iso_affineBlowUp_restrict [IsIntegral Y] (i : Y ⟶ E.projectiveBundle)
    [IsClosedImmersion i] (r : Y ⟶ X) (hr : i ≫ E.projectiveBundleπ = r)
    (q : Spec (.of X.functionField) ⟶ Y)
    (hq : q ≫ r = X.fromSpecStalk (genericPoint X)) (hd : DenseRange q) (W : X.affineOpens)
    [Nonempty W.1] (j : affineProjectiveBundle Γ(X, W) Γ(E, W) ⟶ E.projectiveBundle)
    (hj : IsPullback (affineProjectiveBundle.π Γ(X, W) Γ(E, W)) j W.2.fromSpec
      E.projectiveBundleπ) (s : Γ(E, W)) (hs : l W s ≠ 0)
    (hls : bundlePoint (l W) s hs ≫ j = q ≫ i) (k : Γ(E, W) →ₗ[Γ(X, W)] Γ(X, W))
    (h : X.functionField) (hh : h ≠ 0)
    (hk : ∀ m, algebraMap Γ(X, W) X.functionField (k m) = h * l W m)
    (hI : I.ideal W = LinearMap.range k) :
    ∃ e : (r ⁻¹ᵁ W.1).toScheme ≅ affineBlowUp (I.ideal W),
      e.hom ≫ affineBlowUp.π (I.ideal W) = restrictToSpec r W := by
  obtain ⟨q', hq', hd'⟩ := exists_dense_restrict r q hq hd W.1
  have hne : Nonempty (r ⁻¹ᵁ W.1) := ⟨q' (IsLocalRing.closedPoint X.functionField)⟩
  have hint : IsIntegral (r ⁻¹ᵁ W.1).toScheme := isIntegral_of_isOpenImmersion (r ⁻¹ᵁ W.1).ι
  have hopen : IsOpenImmersion W.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec W.2
  have hmono : Mono W.2.fromSpec := inferInstance
  have hbig : IsPullback (restrictToSpec r W) (r ⁻¹ᵁ W.1).ι W.2.fromSpec r := by
    refine (isPullback_morphismRestrict r W.1).of_iso (Iso.refl _) W.2.isoSpec
      (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (IsAffineOpen.isoSpec_hom_fromSpec W.2).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  obtain ⟨v, hv1, hv2⟩ := hj.exists_lift (restrictToSpec r W) ((r ⁻¹ᵁ W.1).ι ≫ i)
    (by rw [hbig.w, Category.assoc, hr])
  have hsq : IsPullback v (r ⁻¹ᵁ W.1).ι j i :=
    IsPullback.of_right (by rw [hv1, hr]; exact hbig) hv2 hj
  have hvc : IsClosedImmersion v := MorphismProperty.of_isPullback hsq.flip ‹IsClosedImmersion i›
  have hqv : q' ≫ v = bundlePoint (l W) s hs := by
    refine hj.hom_ext ?_ ?_
    · rw [Category.assoc, hv1, bundlePoint_π, ← cancel_mono W.2.fromSpec, Category.assoc, hbig.w,
        ← Category.assoc, hq', hq, specMap_algebraMap_fromSpec]
    · rw [Category.assoc, hv2, ← Category.assoc, hq', hls]
  obtain ⟨e, he⟩ := exists_iso_affineBlowUp (l W) s hs h hh k hk (I.ideal W) hI v q' hd' hqv
  exact ⟨e, he.trans hv1⟩

end HodgeAtoms
