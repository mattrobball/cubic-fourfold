module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation.scaling.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.koszulTopUnique
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_ext_carrying_theta_base_change_koszul
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import StacksFrontier.Algebra.Homology.Resolution.ProjectiveResolution.KProjective
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.KoszulComplex.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective

public section

open CategoryTheory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The Koszul complex of a sequence, placed in degrees at most zero, is K-projective. -/
theorem isKProjective_koszulComplex_extend {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) :
    CochainComplex.IsKProjective ((TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).extend
      ComplexShape.embeddingDownNat) := by
  let K := TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)
  have hK (n : ℕ) : Projective (K.X n) := by
    have : Module.Projective A (⋀[A]^n (Fin c → A)) := inferInstance
    exact (IsProjective.iff_projective (ModuleCat.of A (⋀[A]^n (Fin c → A)))).mp this
  have hle : CochainComplex.IsStrictlyLE (K.extend ComplexShape.embeddingDownNat) 0 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact K.isZero_extend_X _ i fun n hn => by
      have : -(n : ℤ) = i := hn
      omega
  have hP (i : ℤ) : Projective ((K.extend ComplexShape.embeddingDownNat).X i) := by
    by_cases h : ∃ n : ℕ, ComplexShape.embeddingDownNat.f n = i
    · obtain ⟨n, hn⟩ := h
      have := hK n
      exact Projective.of_iso (K.extendXIso ComplexShape.embeddingDownNat hn).symm this
    · exact (K.isZero_extend_X _ i fun n hn => h ⟨n, hn⟩).projective
  exact CochainComplex.isKProjective_of_projective _ 0

/-- For a weakly regular sequence every map from the shifted quotient to the shifted module is the
Koszul class of some top value. -/
theorem IsKoszulTopEvaluation.exists_value
    {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A)
    (hr : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r)) (T : ModuleCat.{u} A)
    (τ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj T) :
    ∃ t : T, IsKoszulTopEvaluation A r T t τ := by
  obtain ⟨σ, hσ, -⟩ := IsKoszulTopEvaluation.existsUnique r hr T 0
  obtain ⟨-, -, hi, -⟩ := hσ
  let φ := dotProductEquiv A (Fin c) r
  let B := ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range φ)))
  let K := TauCeti.koszulComplex φ
  let e := ComplexShape.embeddingDownNat
  let k : ℤ := -(c : ℤ)
  let α := (e.extendFunctor (ModuleCat.{u} A)).map (koszulAugmentationChainMap A (Fin c → A) φ)
  let β := HomologicalComplex.extendSingleIso e B 0 0 rfl
  let s := DerivedCategory.singleFunctors (ModuleCat.{u} A)
  let shift := shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)
  let b := (s.shiftIso 1 (-1) 0 (by omega)).hom.app B
  let t' := (s.shiftIso 1 (-1 - c) k (by dsimp [k]; omega)).hom.app T
  have hKp : CochainComplex.IsKProjective (K.extend e) := isKProjective_koszulComplex_extend r
  obtain ⟨g, hg⟩ := shift.map_surjective
    (shift.map (DerivedCategory.Q.map (α ≫ β.hom)) ≫ b ≫ τ ≫ inv t')
  obtain ⟨q, rfl⟩ := Stacks.CochainComplex.IsKProjective.Q_map_surjective (K.extend e)
    ((CochainComplex.singleFunctor (ModuleCat.{u} A) k).obj T) g
  refine ⟨_, q, rfl, hi, ?_⟩
  change shift.map (DerivedCategory.Q.map (α ≫ β.hom)) ≫ b ≫ τ =
    shift.map (DerivedCategory.Q.map q) ≫ t'
  rw [hg]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- For a weakly regular sequence every map from the shifted quotient to the shifted ring is a
multiple of the normalized Koszul class. -/
theorem IsKoszulTopEvaluation.exists_eq_smul_comp
    {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A)
    (hr : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (σ τ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj (ModuleCat.of A A))
    (hσ : IsKoszulTopEvaluation A r (ModuleCat.of A A) ((-1 : A) ^ (c * (c - 1) / 2)) σ) :
    ∃ x : A, τ = (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).map (x • 𝟙 _) ≫ σ := by
  obtain ⟨t, ht⟩ := IsKoszulTopEvaluation.exists_value r hr (ModuleCat.of A A) τ
  let t₀ : A := t
  let s : A := (-1 : A) ^ (c * (c - 1) / 2)
  have hs : s * s = 1 := by
    change (-1 : A) ^ _ * (-1 : A) ^ _ = 1
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hx : (t₀ * s) • s = t₀ := by
    rw [smul_eq_mul, mul_assoc, hs, mul_one]
  have h1 := IsKoszulTopEvaluation.comp_smul r (ModuleCat.of A A) s (t₀ * s) σ hσ
  have h2 : IsKoszulTopEvaluation A r (ModuleCat.of A A) t (σ ≫
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).map ((t₀ * s) • 𝟙 _)) := by
    have h3 : ((t₀ * s) • (s : ModuleCat.of A A) : ModuleCat.of A A) = t := hx
    exact h3 ▸ h1
  refine ⟨t₀ * s, (IsKoszulTopEvaluation.unique ht h2).trans ?_⟩
  rw [Functor.map_smul, Functor.map_smul, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
    Category.id_comp]

end HodgeAtoms
