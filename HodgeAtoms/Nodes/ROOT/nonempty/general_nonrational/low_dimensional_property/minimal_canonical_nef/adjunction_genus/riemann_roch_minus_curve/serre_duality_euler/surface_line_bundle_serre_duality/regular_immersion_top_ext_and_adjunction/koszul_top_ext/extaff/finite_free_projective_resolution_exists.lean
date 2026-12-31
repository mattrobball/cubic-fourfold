module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.Algebra.Category.ModuleCat.Abelian

@[expose] public section

/-!
For every Noetherian commutative ring and every finitely generated module, a
natural-number-indexed projective resolution exists whose terms are all finite
rank free modules. The resolution and its augmentation use Mathlib's native
`CategoryTheory.ProjectiveResolution` structure.
-/

universe u

open CategoryTheory CategoryTheory.Limits

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.extaff.finite_free_projective_resolution_exists"]
theorem finite_free_projective_resolution_exists
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ P : CategoryTheory.ProjectiveResolution (ModuleCat.of A M),
      ∀ i : ℕ, ∃ n : ℕ,
        Nonempty (P.complex.X i ≅ ModuleCat.of A (Fin n → A)) := by
  classical
  -- The native inductive constructor accepts covers of arbitrary objects;
  -- on finite modules we choose finite free covers.
  have covers : ∀ X : ModuleCat.{u} A,
      ∃ Q : CategoryTheory.ProjectivePresentation X,
        Module.Finite A X → ∃ n : ℕ,
          Nonempty (Q.p ≅ ModuleCat.of A (Fin n → A)) := by
    intro X
    by_cases hX : Module.Finite A X
    · have := hX
      obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A X
      let Q : CategoryTheory.ProjectivePresentation X :=
        { p := ModuleCat.of A (Fin n → A)
          f := ModuleCat.ofHom f
          epi := (ModuleCat.epi_iff_surjective _).2 hf }
      exact ⟨Q, fun _ => ⟨n, ⟨CategoryTheory.Iso.refl _⟩⟩⟩
    · exact ⟨(CategoryTheory.EnoughProjectives.presentation X).some,
        fun h => (hX h).elim⟩
  choose cover hcover using covers
  -- Noetherianity keeps each successive kernel finitely generated.
  have kernel_finite : ∀ {X Y : ModuleCat.{u} A} (f : X ⟶ Y),
      Module.Finite A X → Module.Finite A (CategoryTheory.Limits.kernel f : ModuleCat.{u} A) := by
    intro X Y f hX
    have := hX
    have : Module.Finite A f.hom.ker := inferInstance
    exact Module.Finite.equiv (ModuleCat.kernelIsoKer f).toLinearEquiv.symm
  let d := fun {X Y : ModuleCat.{u} A} (f : X ⟶ Y) =>
    (cover (CategoryTheory.Limits.kernel f)).f ≫ CategoryTheory.Limits.kernel.ι f
  have dz : ∀ {X Y : ModuleCat.{u} A} (f : X ⟶ Y), d f ≫ f = 0 := by
    intro X Y f
    simp [d, CategoryTheory.Category.assoc]
  have de : ∀ {X Y : ModuleCat.{u} A} (f : X ⟶ Y),
      (CategoryTheory.ShortComplex.mk (d f) f (dz f)).Exact := by
    intro X Y f
    let α : CategoryTheory.ShortComplex.mk (d f) f (dz f) ⟶
        CategoryTheory.ShortComplex.mk (CategoryTheory.Limits.kernel.ι f) f
          (CategoryTheory.Limits.kernel.condition f) :=
      { τ₁ := (cover (CategoryTheory.Limits.kernel f)).f
        τ₂ := 𝟙 _
        τ₃ := 𝟙 _ }
    rw [CategoryTheory.ShortComplex.exact_iff_of_epi_of_isIso_of_mono α]
    exact CategoryTheory.ShortComplex.exact_of_f_is_kernel _
      (CategoryTheory.Limits.kernelIsKernel f)
  let ε := (cover (ModuleCat.of A M)).f
  let next := fun {X Y : ModuleCat.{u} A} (f : X ⟶ Y) =>
    (⟨(cover (CategoryTheory.Limits.kernel f)).p, d f, dz f⟩ :
      Σ' (Z : ModuleCat.{u} A) (g : Z ⟶ X), g ≫ f = 0)
  let K := ChainComplex.mk' (cover (ModuleCat.of A M)).p
    (cover (CategoryTheory.Limits.kernel ε)).p (d ε) next
  have Kprojective : ∀ n, CategoryTheory.Projective (K.X n) := by
    intro n
    obtain (_ | _ | _ | n) := n <;>
      change CategoryTheory.Projective (cover _).p <;> infer_instance
  have Kexact : ∀ n, K.ExactAt (n + 1) := by
    intro n
    rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
    simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', K,
      ChainComplex.mk', ChainComplex.mk, ChainComplex.of_d]
    cases n with
    | zero => apply de
    | succ n => apply de
  have Kfree : ∀ i : ℕ, ∃ n : ℕ,
      Nonempty (K.X i ≅ ModuleCat.of A (Fin n → A)) := by
    have finite_of_free : ∀ X : ModuleCat.{u} A,
        (∃ n : ℕ, Nonempty (X ≅ ModuleCat.of A (Fin n → A))) → Module.Finite A X := by
      rintro X ⟨n, ⟨e⟩⟩
      exact Module.Finite.equiv e.toLinearEquiv.symm
    intro i
    induction i using Nat.twoStepInduction with
    | zero => exact hcover _ inferInstance
    | one =>
      exact hcover _ (kernel_finite ε (finite_of_free _ (hcover _ inferInstance)))
    | more i hi hi' =>
      obtain ⟨n, ⟨e⟩⟩ := hcover _ (kernel_finite (K.d (i + 1) i)
        (finite_of_free _ hi'))
      exact ⟨n, ⟨ChainComplex.mk'XIso _ _ _ next i ≪≫ e⟩⟩
  let π : K ⟶ (ChainComplex.single₀ (ModuleCat.{u} A)).obj (ModuleCat.of A M) :=
    (ChainComplex.toSingle₀Equiv _ _).symm ⟨ε, by
      change d ε ≫ ε = 0
      exact dz ε⟩
  have hπ : QuasiIso π := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, CategoryTheory.ShortComplex.quasiIso_iff_of_zeros']
      · dsimp [π]
        refine (CategoryTheory.ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨de ε, by dsimp [ε]; infer_instance⟩
        exact CategoryTheory.ShortComplex.isoMk (CategoryTheory.Iso.refl _)
          (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _)
          (by simp [K]) (by simp)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact Kexact n
      · apply ChainComplex.exactAt_succ_single_obj⟩
  exact ⟨{ complex := K, projective := Kprojective, π := π, quasiIso := hπ }, Kfree⟩
