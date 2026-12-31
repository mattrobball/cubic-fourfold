module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.associated_graded_module_sheaf_functor_additive
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.finite_sum_of_shifts_to_twists.Child2
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.graded_module_category
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.standard_open_restriction_public.standardHomogeneous_mem_integer

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

private theorem isIso_shiftToTwist (k : ℤ) : IsIso (shiftToTwist k) := by
  classical
  let Msh := (TauCeti.GradedModuleCat.shiftFunctor (-k)).obj
    (@TauCeti.GradedModuleCat.regular _ _ _ _ _ 𝒜ℤ _ _)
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
  have hiso_symm : ∀ (S : Submonoid R) (b : R) (t : R) (ht : t ∈ S),
      (IsLocalizedModule.iso S (Algebra.linearMap R (Localization S))).symm
        (Localization.mk b ⟨t, ht⟩) = LocalizedModule.mk b ⟨t, ht⟩ := by
    intro S b t ht
    rw [← hiso S b t ht, LinearEquiv.symm_apply_apply]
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
  have hsmul_symm : ∀ (S : Submonoid R) (c : Localization S) (m : Localization S),
      (IsLocalizedModule.iso S (Algebra.linearMap R (Localization S))).symm (c * m) =
        @SMul.smul (Localization S) (LocalizedModule S R)
          (LocalizedModule.smulOfIsLocalization (S := S) (T := Localization S)
            (M := R)) c
          ((IsLocalizedModule.iso S (Algebra.linearMap R (Localization S))).symm m) := by
    intro S c m
    apply (IsLocalizedModule.iso S (Algebra.linearMap R (Localization S))).injective
    rw [LinearEquiv.apply_symm_apply, hsmul_iso, LinearEquiv.apply_symm_apply]
  let invRawAt (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
      (s : ∀ x : U.unop, Tn x.1) : ∀ x : U.unop, Tm x.1 := fun x =>
    (IsLocalizedModule.iso
      (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)
      (Algebra.linearMap R (Localization
        (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)))).symm (s x)
  have invRaw_preserves (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
      (s : ∀ x : U.unop, Tn x.1)
      (hs : (AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.isLocallyFraction 𝒜 k).pred s) :
      Pm.sheafify.pred (invRawAt U s) := by
    intro x
    obtain ⟨V, hxV, iVU, i, j, hij, ⟨b, hb⟩, ⟨t, ht⟩, hnot, heq⟩ := hs x
    have hbM : b ∈ 𝓜 (i : ℤ) := by
      have hbZ : b ∈ 𝒜ℤ (j : ℤ) := standardHomogeneous_mem_integer j b hb
      have hdeg : (j : ℤ) = (i : ℤ) + k := by omega
      rw [hdeg] at hbZ
      simpa only [𝓜, Msh, TauCeti.GradedModuleCat.shiftFunctor_obj,
        TauCeti.GradedModuleCat.mem_shiftObj_piece_iff,
        TauCeti.InternalGrading.shift_piece,
        TauCeti.InternalGrading.ofDecomposition_piece,
        TauCeti.GradedModuleCat.regular_grading_piece, sub_neg_eq_add, neg_neg] using hbZ
    refine ⟨V, hxV, iVU, i, b, t, hbM, ht, hnot, fun y => ?_⟩
    have e := heq y
    change s (iVU y) = Localization.mk b ⟨t, hnot y⟩ at e
    change (IsLocalizedModule.iso _ _).symm (s (iVU y)) = _
    rw [e]
    exact hiso_symm _ _ _ _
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
  let G : ∀ U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ,
      (Proj.twistingSheaf 𝒜 k).val.obj U →
        (associatedGradedModuleSheafFunctor.obj Msh).val.obj U :=
    fun U s => ⟨invRawAt U s.1, invRaw_preserves U s.1 s.2⟩
  let invHom : Proj.twistingSheaf 𝒜 k ⟶ associatedGradedModuleSheafFunctor.obj Msh :=
    ⟨build (Proj.twistingSheaf 𝒜 k).val (associatedGradedModuleSheafFunctor.obj Msh).val G
      (fun U s t => by
        apply Subtype.ext
        funext x
        exact (IsLocalizedModule.iso _ _).symm.map_add (s.1 x) (t.1 x))
      (fun U r s => by
        apply Subtype.ext
        funext x
        exact hsmul_symm _ ((r.1 x).val) (s.1 x))
      (fun {_ _} f s => by
        apply Subtype.ext
        funext x
        rfl)⟩
  have hspec := Classical.choose_spec (shiftToTwist_exists k)
  refine ⟨⟨invHom, ?_, ?_⟩⟩
  · ext U s
    apply Subtype.ext
    funext x
    change (IsLocalizedModule.iso _ _).symm (((shiftToTwist k).val.app (op U) s).1 x) = s.1 x
    rw [show (shiftToTwist k) = Classical.choose (shiftToTwist_exists k) from rfl,
      hspec U s x, LinearEquiv.symm_apply_apply]
  · ext U s x
    change ((shiftToTwist k).val.app (op U) (invHom.val.app (op U) s)).1 x = s.1 x
    rw [show (shiftToTwist k) = Classical.choose (shiftToTwist_exists k) from rfl,
      hspec U (invHom.val.app (op U) s) x]
    exact (IsLocalizedModule.iso _ _).apply_symm_apply (s.1 x)

/-- For every finite family of integers `a : Fin m → ℤ`, including `m = 0`, the canonical
comparison from the associated sheaf of the native finite biproduct of the shifted regular graded
modules `S(a j)` to the native finite biproduct of the twisting sheaves `O(a j)` is an isomorphism.
The comparison is the canonical biproduct isomorphism supplied by additivity of
`associatedGradedModuleSheafFunctor`, followed by the biproduct map whose components are the
canonical pointwise localization maps `shiftToTwist (a j)`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.finite_sum_of_shifts_to_twists"]
theorem finiteSumOfShiftsToTwists_isIso : ∀ (m : ℕ) (a : Fin m → ℤ),
    letI : HasFiniteBiproducts (TauCeti.GradedModuleCat.{0} 𝒜ℤ) := gradedModuleCategoryStructure.1
    letI : HasFiniteBiproducts (Proj 𝒜).Modules := HasFiniteBiproducts.of_hasFiniteProducts
    letI : associatedGradedModuleSheafFunctor.Additive := associatedGradedModuleSheafFunctor_additive.1
    letI : PreservesFiniteBiproducts associatedGradedModuleSheafFunctor :=
      associatedGradedModuleSheafFunctor.preservesFiniteBiproductsOfAdditive
    IsIso ((associatedGradedModuleSheafFunctor.mapBiproduct
        (fun j => (TauCeti.GradedModuleCat.shiftFunctor (-a j)).obj
          (@TauCeti.GradedModuleCat.regular _ _ _ _ _ 𝒜ℤ _ _))).hom ≫
      biproduct.map (fun j => shiftToTwist (a j))) := by
  intro m a
  have : HasFiniteBiproducts (TauCeti.GradedModuleCat.{0} 𝒜ℤ) := gradedModuleCategoryStructure.1
  have : HasFiniteBiproducts (Proj 𝒜).Modules := HasFiniteBiproducts.of_hasFiniteProducts
  have : associatedGradedModuleSheafFunctor.Additive := associatedGradedModuleSheafFunctor_additive.1
  have : PreservesFiniteBiproducts associatedGradedModuleSheafFunctor :=
    associatedGradedModuleSheafFunctor.preservesFiniteBiproductsOfAdditive
  have hshift : ∀ j : Fin m, IsIso (shiftToTwist (a j)) := fun j => isIso_shiftToTwist (a j)
  let e := biproduct.mapIso (fun j => @asIso _ _ _ _ (shiftToTwist (a j)) (hshift j))
  exact inferInstanceAs (IsIso (_ ≫ e.hom))

end HodgeAtoms
