module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.graded_module_category
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.associated_graded_module_sheaf_functor_additive
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.finite_sum_of_shifts_to_twists
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.associated_graded_module_sheaf_functor_exact

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.finite_sum_of_shifts_to_twists.Child2
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- For `S = ℂ[x₀,…,x₅]` graded by total degree and `P = Proj(S)`, the associated-sheaf functor
`associatedGradedModuleSheafFunctor` on `ℤ`-graded `S`-modules sends each `M` to
`associatedGradedModuleSheafOnProj M.grading.piece` and each degree-preserving `S`-linear map `u`
to `gradedModuleInducedSheafMorphism`, preserves identities, compositions, zero morphisms, sums,
and additive inverses, is an additive functor that carries short exact sequences to short exact
sequences and preserves binary and finite biproducts, identifies the associated sheaf of each
shifted regular module `S(a)` (with degree-`n` piece `S_{a+n}`) with the twisting sheaf `𝒪_P(a)`
via `shiftToTwist a`, and sends every finite biproduct of shifts `S(a j)` isomorphically to the
corresponding finite biproduct of twisting sheaves `𝒪_P(a j)`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification"]
theorem exactSheafification :
    letI : HasFiniteBiproducts (TauCeti.GradedModuleCat.{0} 𝒜ℤ) := gradedModuleCategoryStructure.1
    letI : HasFiniteBiproducts (Proj 𝒜).Modules := HasFiniteBiproducts.of_hasFiniteProducts
    letI : associatedGradedModuleSheafFunctor.Additive := associatedGradedModuleSheafFunctor_additive.1
    letI : PreservesFiniteBiproducts associatedGradedModuleSheafFunctor :=
      associatedGradedModuleSheafFunctor.preservesFiniteBiproductsOfAdditive
    letI : PreservesBinaryBiproducts associatedGradedModuleSheafFunctor :=
      preservesBinaryBiproducts_of_preservesBiproducts associatedGradedModuleSheafFunctor
    (HasFiniteBiproducts (TauCeti.GradedModuleCat.{0} 𝒜ℤ) ∧
      Nonempty (TauCeti.GradedModuleCat.{0} 𝒜ℤ ⥤ ModuleCat.{0} R)) ∧
    (∀ (M : TauCeti.GradedModuleCat.{0} 𝒜ℤ),
      associatedGradedModuleSheafFunctor.obj M =
        associatedGradedModuleSheafOnProj M.grading.piece) ∧
    (∀ {M N : TauCeti.GradedModuleCat.{0} 𝒜ℤ} (u : M ⟶ N),
      associatedGradedModuleSheafFunctor.map u =
        gradedModuleInducedSheafMorphism M.grading.piece N.grading.piece u.hom u.isHomogeneous) ∧
    (∀ {M N : TauCeti.GradedModuleCat.{0} 𝒜ℤ} (u : M ⟶ N)
      (U : (Opens (Proj 𝒜))ᵒᵖ)
      (s : (associatedGradedModuleSheafFunctor.obj M).val.obj U)
      (x : U.unop),
      ((associatedGradedModuleSheafFunctor.map u).val.app U s).1 x =
        LocalizedModule.map
          (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)
          u.hom (s.1 x)) ∧
    (∀ (M : TauCeti.GradedModuleCat.{0} 𝒜ℤ),
      associatedGradedModuleSheafFunctor.map (𝟙 M) =
        𝟙 (associatedGradedModuleSheafFunctor.obj M)) ∧
    (∀ {M N P : TauCeti.GradedModuleCat.{0} 𝒜ℤ} (u : M ⟶ N) (v : N ⟶ P),
      associatedGradedModuleSheafFunctor.map (u ≫ v) =
        associatedGradedModuleSheafFunctor.map u ≫ associatedGradedModuleSheafFunctor.map v) ∧
    associatedGradedModuleSheafFunctor.Additive ∧
    Functor.PreservesZeroMorphisms associatedGradedModuleSheafFunctor ∧
    (∀ (M N : TauCeti.GradedModuleCat.{0} 𝒜ℤ),
      associatedGradedModuleSheafFunctor.map (0 : M ⟶ N) = 0) ∧
    (∀ (M N : TauCeti.GradedModuleCat.{0} 𝒜ℤ) (u v : M ⟶ N),
      associatedGradedModuleSheafFunctor.map (u + v) =
        associatedGradedModuleSheafFunctor.map u + associatedGradedModuleSheafFunctor.map v) ∧
    (∀ (M N : TauCeti.GradedModuleCat.{0} 𝒜ℤ) (u : M ⟶ N),
      associatedGradedModuleSheafFunctor.map (-u) =
        -associatedGradedModuleSheafFunctor.map u) ∧
    (∀ (S : ShortComplex (TauCeti.GradedModuleCat.{0} 𝒜ℤ)),
      S.ShortExact →
      ∃ (hzero : associatedGradedModuleSheafFunctor.map S.f ≫
          associatedGradedModuleSheafFunctor.map S.g = 0),
        (ShortComplex.mk (associatedGradedModuleSheafFunctor.map S.f)
          (associatedGradedModuleSheafFunctor.map S.g) hzero).ShortExact) ∧
    PreservesBinaryBiproducts associatedGradedModuleSheafFunctor ∧
    (∀ (M N : TauCeti.GradedModuleCat.{0} 𝒜ℤ),
      IsIso (associatedGradedModuleSheafFunctor.mapBiprod M N).hom) ∧
    PreservesFiniteBiproducts associatedGradedModuleSheafFunctor ∧
    (∀ (m : ℕ) (F : Fin m → TauCeti.GradedModuleCat.{0} 𝒜ℤ),
      IsIso (associatedGradedModuleSheafFunctor.mapBiproduct F).hom) ∧
    (∀ (a n : ℤ) (r : R),
      r ∈ (((TauCeti.GradedModuleCat.shiftFunctor (-a)).obj
        (@TauCeti.GradedModuleCat.regular _ _ _ _ _ 𝒜ℤ _ _)).grading.piece n) ↔
        r ∈ 𝒜ℤ (a + n)) ∧
    (∀ (a : ℤ) (U : Opens (ProjectiveSpectrum.top 𝒜))
      (s : (associatedGradedModuleSheafFunctor.obj
        ((TauCeti.GradedModuleCat.shiftFunctor (-a)).obj
          (@TauCeti.GradedModuleCat.regular _ _ _ _ _ 𝒜ℤ _ _))).val.obj (op U))
      (x : U),
      ((shiftToTwist a).val.app (op U) s).1 x =
        IsLocalizedModule.iso
          (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)
          (Algebra.linearMap R (Localization
            (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)))
          (s.1 x)) ∧
    (∀ (a : ℤ), IsIso (shiftToTwist a)) ∧
    (∀ (m : ℕ) (a : Fin m → ℤ),
      IsIso ((associatedGradedModuleSheafFunctor.mapBiproduct
          (fun j => (TauCeti.GradedModuleCat.shiftFunctor (-a j)).obj
            (@TauCeti.GradedModuleCat.regular _ _ _ _ _ 𝒜ℤ _ _))).hom ≫
        biproduct.map (fun j => shiftToTwist (a j)))) := by
  have : HasFiniteBiproducts (TauCeti.GradedModuleCat.{0} 𝒜ℤ) := gradedModuleCategoryStructure.1
  have : HasFiniteBiproducts (Proj 𝒜).Modules := HasFiniteBiproducts.of_hasFiniteProducts
  have : associatedGradedModuleSheafFunctor.Additive := associatedGradedModuleSheafFunctor_additive.1
  have : PreservesFiniteBiproducts associatedGradedModuleSheafFunctor :=
    associatedGradedModuleSheafFunctor.preservesFiniteBiproductsOfAdditive
  have : PreservesBinaryBiproducts associatedGradedModuleSheafFunctor :=
    preservesBinaryBiproducts_of_preservesBiproducts associatedGradedModuleSheafFunctor
  refine ⟨gradedModuleCategoryStructure,
    fun _ => rfl,
    fun _ => rfl,
    fun {M N} u U s x =>
      associatedGradedModuleSheafFunctor_map_id_and_pointwise.2
        M.grading.piece N.grading.piece u.hom u.isHomogeneous U s x,
    fun M => associatedGradedModuleSheafFunctor.map_id M,
    fun u v => associatedGradedModuleSheafFunctor.map_comp u v,
    associatedGradedModuleSheafFunctor_additive.1,
    associatedGradedModuleSheafFunctor_additive.2.1,
    associatedGradedModuleSheafFunctor_additive.2.2.1,
    associatedGradedModuleSheafFunctor_additive.2.2.2,
    fun M N u => associatedGradedModuleSheafFunctor.map_neg,
    associatedGradedModuleSheafFunctor_exact,
    inferInstance,
    fun M N => inferInstance,
    inferInstance,
    fun m F => inferInstance,
    ?_,
    fun a U s x => Classical.choose_spec (shiftToTwist_exists a) U s x,
    ?_,
    finiteSumOfShiftsToTwists_isIso⟩
  · intro a n r
    simp [TauCeti.InternalGrading.ofDecomposition_piece, add_comm]
  · intro a
    let M : Fin 1 → TauCeti.GradedModuleCat.{0} 𝒜ℤ := fun _ =>
      (TauCeti.GradedModuleCat.shiftFunctor (-a)).obj
        (@TauCeti.GradedModuleCat.regular _ _ _ _ _ 𝒜ℤ _ _)
    let F : Fin 1 → (Proj 𝒜).Modules := fun j => associatedGradedModuleSheafFunctor.obj (M j)
    let G : Fin 1 → (Proj 𝒜).Modules := fun _ => Proj.twistingSheaf 𝒜 a
    have hcomp : IsIso ((associatedGradedModuleSheafFunctor.mapBiproduct M).hom ≫
        biproduct.map (fun _ : Fin 1 => shiftToTwist a)) :=
      finiteSumOfShiftsToTwists_isIso 1 (fun _ => a)
    have hmap : IsIso (biproduct.map (fun _ : Fin 1 => shiftToTwist a)) :=
      IsIso.of_isIso_comp_left (associatedGradedModuleSheafFunctor.mapBiproduct M).hom
        (biproduct.map (fun _ : Fin 1 => shiftToTwist a))
    have hι : IsIso (biproduct.ι F (0 : Fin 1)) := by
      refine ⟨⟨biproduct.π F (0 : Fin 1), biproduct.ι_π_self F (0 : Fin 1), ?_⟩⟩
      simpa [Fin.sum_univ_one] using (biproduct.total (f := F))
    have hπ : IsIso (biproduct.π G (0 : Fin 1)) := by
      refine ⟨⟨biproduct.ι G (0 : Fin 1), ?_, biproduct.ι_π_self G (0 : Fin 1)⟩⟩
      simpa [Fin.sum_univ_one] using (biproduct.total (f := G))
    have heq : shiftToTwist a =
        biproduct.ι F (0 : Fin 1) ≫
          biproduct.map (fun _ : Fin 1 => shiftToTwist a) ≫
            biproduct.π G (0 : Fin 1) := by
      rw [biproduct.map_π, biproduct.ι_π_self_assoc]
    rw [heq]
    infer_instance

end HodgeAtoms
