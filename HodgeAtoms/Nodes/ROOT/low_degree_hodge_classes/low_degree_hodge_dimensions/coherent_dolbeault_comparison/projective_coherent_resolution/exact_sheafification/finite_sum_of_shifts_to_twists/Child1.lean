module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.associated_graded_module_sheaf_functor
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

public meta import HodgeAtoms.Blueprint.Attr

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- For each integer shift, the canonical pointwise map from the associated sheaf of the shifted
regular graded module to the local-fraction twisting sheaf is a morphism of sheaves of modules.
On every open, it sends a section to its image under the localization map at each point. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.finite_sum_of_shifts_to_twists.Child1"]
theorem shiftToTwist_exists (k : ℤ) :
    ∃ f : associatedGradedModuleSheafFunctor.obj
        ((TauCeti.GradedModuleCat.shiftFunctor (-k)).obj
          (@TauCeti.GradedModuleCat.regular _ _ _ _ _ 𝒜ℤ _ _)) ⟶
      Proj.twistingSheaf 𝒜 k,
      ∀ (U : Opens (ProjectiveSpectrum.top 𝒜))
        (s : (associatedGradedModuleSheafFunctor.obj
          ((TauCeti.GradedModuleCat.shiftFunctor (-k)).obj
            (@TauCeti.GradedModuleCat.regular _ _ _ _ _ 𝒜ℤ _ _))).val.obj (op U))
        (x : U),
        (f.val.app (op U) s).1 x =
          IsLocalizedModule.iso
            (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)
            (Algebra.linearMap R (Localization
              (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)))
            (s.1 x) := by
  classical
  let Msh := ((TauCeti.GradedModuleCat.shiftFunctor (-k)).obj
    (@TauCeti.GradedModuleCat.regular _ _ _ _ _ 𝒜ℤ _ _))
  let 𝓜 := Msh.grading.piece
  let Tm : ProjectiveSpectrum.top 𝒜 → Type := fun x =>
    LocalizedModule (@Ideal.primeCompl R _ x.asHomogeneousIdeal.toIdeal x.isPrime) R
  let Tn : ProjectiveSpectrum.top 𝒜 → Type := fun x =>
    AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Localizations 𝒜 x
  let Pm : TopCat.PrelocalPredicate Tm :=
    { pred := fun {U} f => ∃ (i : ℕ) (b : R) (t : R) (_ : b ∈ 𝓜 (i : ℤ))
          (_ : t ∈ 𝒜 i) (h : ∀ y : U, t ∉ y.1.asHomogeneousIdeal),
          ∀ y : U, f y = LocalizedModule.mk b ⟨t, h y⟩
      res := by
        intro U V iVU f hf
        rcases hf with ⟨i, b, t, hb, ht, h, heq⟩
        exact ⟨i, b, t, hb, ht, fun y => h (iVU y), fun y => heq (iVU y)⟩ }
  have hiso : ∀ (S : Submonoid R) (b : R) (t : R) (ht : t ∈ S),
      IsLocalizedModule.iso S (Algebra.linearMap R (Localization S))
        (LocalizedModule.mk b ⟨t, ht⟩) = Localization.mk b ⟨t, ht⟩ := by
    intro S b t ht
    rw [Localization.mk_eq_mk'_apply, IsLocalization.mk'_eq_mk']
    rfl
  have hsmul_iso : ∀ (S : Submonoid R) (c : Localization S) (m : LocalizedModule S R),
      IsLocalizedModule.iso S (Algebra.linearMap R (Localization S))
          (@SMul.smul (Localization S) (LocalizedModule S R)
            (LocalizedModule.smulOfIsLocalization (S := S) (T := Localization S)
              (M := R)) c m) =
        c * (IsLocalizedModule.iso S (Algebra.linearMap R (Localization S)) m) := by
    intro S c m
    induction m using LocalizedModule.induction_on with
    | h b t =>
      change IsLocalizedModule.mk' (Algebra.linearMap R (Localization S))
            ((IsLocalization.sec S c).1 • b) ((IsLocalization.sec S c).2 * t) =
          c * IsLocalizedModule.mk' (Algebra.linearMap R (Localization S)) b t
      simp only [← IsLocalization.mk'_eq_mk']
      rw [smul_eq_mul, IsLocalization.mk'_mul, IsLocalization.mk'_sec]
  let rawAt (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
      (s : ∀ x : U.unop, Tm x.1) : ∀ x : U.unop, Tn x.1 := fun x =>
    IsLocalizedModule.iso
      (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)
      (Algebra.linearMap R (Localization
        (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime))) (s x)
  have raw_preserves (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
      (s : ∀ x : U.unop, Tm x.1) (hs : Pm.sheafify.pred s) :
      (AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.isLocallyFraction 𝒜 k).pred
        (rawAt U s) := by
    intro x
    obtain ⟨V, hxV, iVU, hlocal⟩ := hs x
    obtain ⟨d, b, t, hb, ht, hnot, heq⟩ := hlocal
    have hb𝒜 : b ∈ 𝒜ℤ ((d : ℤ) + k) := by
      have h1 : b ∈ ((TauCeti.GradedModuleCat.shiftFunctor (-k)).obj
          (@TauCeti.GradedModuleCat.regular _ _ _ _ _ 𝒜ℤ _ _)).grading.piece
          ((d : ℤ)) := hb
      simp only [TauCeti.GradedModuleCat.shiftFunctor_obj,
        TauCeti.GradedModuleCat.mem_shiftObj_piece_iff,
        TauCeti.InternalGrading.shift_piece,
        TauCeti.InternalGrading.ofDecomposition_piece,
        TauCeti.GradedModuleCat.regular_grading_piece, sub_neg_eq_add, neg_neg] at h1
      exact h1
    by_cases hsign : (0 : ℤ) ≤ (d : ℤ) + k
    · refine ⟨V, hxV, iVU, d, ((d : ℤ) + k).toNat, by
        rw [Int.toNat_of_nonneg hsign], ⟨b, ?_⟩, ⟨t, ht⟩, hnot, fun y => ?_⟩
      · change (∀ ⦃d₀⦄, b.coeff d₀ ≠ 0 →
          Finsupp.weight (1 : Fin 6 → ℕ) d₀ = ((d : ℤ) + k).toNat)
        intro d₀ hd₀
        have hw := (MvPolynomial.mem_weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)
          ((d : ℤ) + k) b).mp hb𝒜 hd₀
        rw [Finsupp.weight_apply] at hw ⊢
        simp only [Pi.one_apply, nsmul_one] at hw ⊢
        have h2 : ((d₀.sum fun _ c => c : ℕ) : ℤ) = (d : ℤ) + k := by
          rw [← hw]; simp
        rw [← Int.toNat_of_nonneg hsign] at h2
        exact Nat.cast_injective h2
      · have e := heq y
        change s (iVU y) = _ at e
        change IsLocalizedModule.iso _ _ (s (iVU y)) = _
        rw [e]
        exact hiso _ _ _ _
    · have hb0 : b = 0 := by
        apply MvPolynomial.ext
        intro d₀
        by_contra hc
        have hw := (MvPolynomial.mem_weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)
          ((d : ℤ) + k) b).mp hb𝒜 hc
        rw [Finsupp.weight_apply] at hw
        simp only [Pi.one_apply, nsmul_one] at hw
        have hsum : ((d₀.sum fun _ c => c : ℕ) : ℤ) = (d : ℤ) + k := by
          rw [← hw]; simp
        have hnonneg : (0 : ℤ) ≤ ((d₀.sum fun _ c => c : ℕ) : ℤ) := by
          exact_mod_cast Nat.zero_le _
        exact hsign (hsum ▸ hnonneg)
      obtain ⟨i₀, hi₀, u, hu, hux⟩ := x.1.exists_le_mem_notMem (-k).toNat
      refine ⟨V ⊓ Proj.basicOpen 𝒜 u, ⟨hxV, hux⟩,
        homOfLE inf_le_left ≫ iVU, i₀, ((i₀ : ℤ) + k).toNat, by omega,
        ⟨0, by exact zero_mem _⟩, ⟨u, hu⟩, fun y => y.property.2, fun y => ?_⟩
      change rawAt U s ((homOfLE inf_le_left ≫ iVU) y) =
        Localization.mk (0 : R) ⟨u, y.property.2⟩
      have h0 : rawAt U s ((homOfLE inf_le_left ≫ iVU) y) = 0 := by
        rw [show (homOfLE inf_le_left ≫ iVU) y =
          iVU ⟨y, y.property.1⟩ from rfl]
        change IsLocalizedModule.iso _ _ (s (iVU ⟨y, y.property.1⟩)) = 0
        have e := heq ⟨y, y.property.1⟩
        change s (iVU ⟨y, y.property.1⟩) = _ at e
        rw [e, hb0]
        exact (hiso _ _ _ _).trans (Localization.mk_zero _)
      rw [h0, Localization.mk_zero]
  let O := (Proj 𝒜).ringCatSheaf.obj
  let build (P Q : PresheafOfModules O)
      (maps : ∀ U, P.obj U → Q.obj U)
      (hadd : ∀ U s t, maps U (s + t) = maps U s + maps U t)
      (hsmul : ∀ U (r : O.obj U) s, maps U (r • s) = r • maps U s)
      (hres : ∀ {U V} (f : U ⟶ V) s,
        maps V (P.map f s) = Q.map f (maps U s)) : P ⟶ Q := by
    let app (U) : P.obj U ⟶ Q.obj U :=
      (ModuleCat.homEquiv (M := P.obj U) (N := Q.obj U)).symm
        { toFun := maps U
          map_add' := hadd U
          map_smul' := hsmul U }
    refine PresheafOfModules.Hom.mk app ?_
    intro U V f
    ext s
    exact hres f s
  let F : ∀ U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ,
      { f : (associatedGradedModuleSheafOnProj 𝓜).val.obj U →
          (Proj.twistingSheaf 𝒜 k).val.obj U //
        (∀ s x, (f s).1 x =
          IsLocalizedModule.iso
            (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)
            (Algebra.linearMap R (Localization
              (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)))
            (s.1 x)) } :=
    fun U => ⟨fun s => ⟨rawAt U s.1, raw_preserves U s.1 s.2⟩, fun s x => rfl⟩
  refine ⟨⟨build (associatedGradedModuleSheafOnProj 𝓜).val
    (Proj.twistingSheaf 𝒜 k).val (fun U => (F U).1) ?_ ?_ ?_⟩, fun U s x =>
    (F (op U)).2 s x⟩
  · intro U s t
    apply Subtype.ext
    funext x
    change ((F U).1 (s + t)).1 x = ((F U).1 s).1 x + ((F U).1 t).1 x
    have e1 := (F U).2 (s + t) x
    have e2 := (F U).2 s x
    have e3 := (F U).2 t x
    rw [e1, e2, e3, show (s + t).1 x = s.1 x + t.1 x from rfl,
      (IsLocalizedModule.iso _ _).map_add]
  · intro U r s
    apply Subtype.ext
    funext x
    change ((F U).1 (r • s)).1 x = ((r • (F U).1 s)).1 x
    have e1 := (F U).2 (r • s) x
    have e3 : ((r • (F U).1 s)).1 x = ((r.1 x).val * IsLocalizedModule.iso _ _ (s.1 x)) := rfl
    rw [e1, e3]
    change IsLocalizedModule.iso _ _
        (@SMul.smul (Localization (@Ideal.primeCompl R _
          x.1.asHomogeneousIdeal.toIdeal x.1.isPrime))
          (LocalizedModule (@Ideal.primeCompl R _
            x.1.asHomogeneousIdeal.toIdeal x.1.isPrime) R)
          (LocalizedModule.smulOfIsLocalization
            (S := @Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)
            (T := Localization (@Ideal.primeCompl R _
              x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)) (M := R))
          ((r.1 x).val) (s.1 x)) =
      ((r.1 x).val) * IsLocalizedModule.iso _ _ (s.1 x)
    exact hsmul_iso _ _ _
  · intro U V f s
    apply Subtype.ext
    funext x
    change ((F V).1 ((associatedGradedModuleSheafOnProj 𝓜).val.map f s)).1 x =
      ((F U).1 s).1 (f.unop x)
    have e1 := (F V).2 ((associatedGradedModuleSheafOnProj 𝓜).val.map f s) x
    have e2 := (F U).2 s (f.unop x)
    exact e1.trans e2.symm

end HodgeAtoms
