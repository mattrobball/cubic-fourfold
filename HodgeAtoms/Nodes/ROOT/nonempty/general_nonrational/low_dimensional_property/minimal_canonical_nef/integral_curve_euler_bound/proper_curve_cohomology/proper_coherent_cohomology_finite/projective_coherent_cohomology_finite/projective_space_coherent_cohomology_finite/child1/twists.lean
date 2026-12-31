module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.parameter_space_of_cubics.cubic_hypersurface.relative_proj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.basis_proj_comparison
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Finite
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
public import TauCeti.LinearAlgebra.SymmetricAlgebra.GradedMap
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation

public section

open AlgebraicGeometry CategoryTheory Limits

universe u v w

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra


section bridge

variable (k : Type u) [Field k] (n : ℕ)

/-- The graded ring isomorphism `Sym_R(M) → R[Xᵢ]` induced by a basis `b` of `M`. -/
noncomputable def symToMvPolynomialGraded (R : Type u) [CommSemiring R] {ι : Type v}
    (M : Type w) [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M) :
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) →+*ᵍ
      (MvPolynomial.homogeneousSubmodule ι R) where
  toRingHom := (SymmetricAlgebra.equivMvPolynomial b).toRingEquiv.toRingHom
  map_mem := by
    intro i x hx
    exact (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff
      R M b i x).mpr hx

/-- The inverse graded ring isomorphism `R[Xᵢ] → Sym_R(M)` induced by a basis `b` of `M`. -/
noncomputable def mvPolynomialToSymGraded (R : Type u) [CommSemiring R] {ι : Type v}
    (M : Type w) [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M) :
    (MvPolynomial.homogeneousSubmodule ι R) →+*ᵍ
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) where
  toRingHom :=
    (SymmetricAlgebra.equivMvPolynomial b).symm.toRingEquiv.toRingHom
  map_mem := by
    intro i x hx
    rw [← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff
      (b := b)]
    simpa using hx

set_option synthInstance.maxHeartbeats 200000 in
/-- Quasi-coherent sheaves on `Proj k[T₀,…,Tₙ]` have no cohomology in degrees above `n`. -/
theorem projMvPolynomial_subsingleton_cohomology
    (F : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Modules)
    [F.IsQuasicoherent] (j : ℕ) (hj : n < j) :
    Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F j) := by
  let b := Pi.basisFun k (Fin (n + 1))
  let e := basisProjComparison.{u, 0} k (Fin (n + 1) → k) (Fin (n + 1)) b
  exact e.hom.subsingleton_cohomology_of_card_le_of_isAffineHom_to_projSymmetricAlgebra
    b b.span_eq F j
    (by simpa using hj)


/-- The identification `Proj Sym(k^{n+1}) ≅ Proj k[T₀,…,Tₙ]` lies over `Spec k`. -/
theorem projMvPolynomialIsoProjSym_inv_isOver :
    letI := (show (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Over (Spec (.of k)) from ⟨(relativeProjOverComplex (R := k) (A := MvPolynomial (Fin (n + 1)) k) (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).hom⟩)
    (basisProjComparison.{u, 0} k (Fin (n + 1) → k) (Fin (n + 1))
      (Pi.basisFun k (Fin (n + 1)))).inv.IsOver (Spec (.of k)) := by
  let := (show (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Over (Spec (.of k)) from ⟨(relativeProjOverComplex (R := k) (A := MvPolynomial (Fin (n + 1)) k) (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).hom⟩)
  constructor
  dsimp [relativeProjOverComplex]
  rw [Proj.toSpecCoeff_def]
  change (basisProjComparison.{u, 0} k (Fin (n + 1) → k) (Fin (n + 1))
      (Pi.basisFun k (Fin (n + 1)))).inv ≫
      (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap k ((MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) 0)))) =
    TauCeti.SymmetricAlgebra.projToSpec k (Fin (n + 1) → k)
  unfold basisProjComparison
  erw [Proj.mapIso_inv, TauCeti.SymmetricAlgebra.projToSpec_def,
    AlgebraicGeometry.Proj.map_toSpecZero_assoc, ← Spec.map_comp]
  congr 2
  ext r
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  change (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin (n + 1)))).symm
      (algebraMap k (MvPolynomial (Fin (n + 1)) k) r) = algebraMap k _ r
  exact AlgEquiv.commutes _ r

set_option maxHeartbeats 800000 in
/-- The twisting sheaf `O(m)` on `Proj k[T₀,…,Tₙ]` is the direct image of the twisting sheaf
`O(m)` on `Proj Sym(k^{n+1})` along the identification of the two projective spectra. -/
theorem twistingSheaf_iso_pushforward_projSym (m : ℤ) :
    Nonempty (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) m ≅
      (Scheme.Modules.pushforward (basisProjComparison.{u, 0} k (Fin (n + 1) → k) (Fin (n + 1))
        (Pi.basisFun k (Fin (n + 1)))).inv).obj
        (Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 1) → k)) m)) := by
  let e := basisProjComparison.{u, 0} k (Fin (n + 1) → k) (Fin (n + 1)) (Pi.basisFun k (Fin (n + 1)))
  let N := Proj.twistingSheaf
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 1) → k)) m
  let M := (Scheme.Modules.pushforward e.inv).obj N
  have hcov := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k _ _
        (Pi.basisFun k (Fin (n + 1))).span_eq
  have hmem : ∀ i, _root_.SymmetricAlgebra.ι k _ (Pi.basisFun k (Fin (n + 1)) i) ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 1) → k) 1 :=
    fun i => TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k _ _
  have e0 := Proj.pullbackTwistingSheafIso
    (symToMvPolynomialGraded k (Fin (n + 1) → k)
      (Pi.basisFun k (Fin (n + 1))))
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin (n + 1)))).surjective) _ hmem hcov m
  let e1 : (Scheme.Modules.pullback e.hom).obj N ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) m :=
    (Scheme.Modules.pullbackCongr (Proj.mapIso_hom _ _ _ _)).app N ≪≫ e0
  let e2 : (Scheme.Modules.restrictFunctor e.hom).obj N ≅
      (Scheme.Modules.pullback e.hom).obj N :=
    (Scheme.Modules.restrictFunctorIsoPullback e.hom).app N
  let e3 : (Scheme.Modules.restrictFunctor e.hom).obj
      ((Scheme.Modules.restrictFunctor e.inv).obj M) ≅
      (Scheme.Modules.restrictFunctor e.hom).obj N :=
    (Scheme.Modules.restrictFunctor e.hom).mapIso
      ((Scheme.Modules.restrictFunctorAdjCounitIso e.inv).app N)
  let e4 : (Scheme.Modules.restrictFunctor (e.hom ≫ e.inv)).obj M ≅
      (Scheme.Modules.restrictFunctor e.hom).obj
        ((Scheme.Modules.restrictFunctor e.inv).obj M) :=
    (Scheme.Modules.restrictFunctorComp e.hom e.inv).app M
  let e5 : (Scheme.Modules.restrictFunctor (e.hom ≫ e.inv)).obj M ≅
      (Scheme.Modules.restrictFunctor (𝟙 _)).obj M :=
    (Scheme.Modules.restrictFunctorCongr e.hom_inv_id).app M
  let e6 : (Scheme.Modules.restrictFunctor (𝟙 _)).obj M ≅ M :=
    Scheme.Modules.restrictFunctorId.app M
  exact ⟨e1.symm ≪≫ e2.symm ≪≫ e3.symm ≪≫ e4.symm ≪≫ e5 ≪≫ e6⟩

/-- Finite-dimensionality of the cohomology of `O(m)` passes from `Proj Sym(k^{n+1})` to
`Proj k[T₀,…,Tₙ]`. -/
theorem projMvPolynomial_finite_cohomology_twistingSheaf (m : ℤ) (j : ℕ)
    (h : Module.Finite k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 1) → k)) m) j)) :
    letI := (show (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Over (Spec (.of k)) from ⟨(relativeProjOverComplex (R := k) (A := MvPolynomial (Fin (n + 1)) k) (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).hom⟩)
    Module.Finite k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) m) j) := by
  let := (show (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Over (Spec (.of k)) from ⟨(relativeProjOverComplex (R := k) (A := MvPolynomial (Fin (n + 1)) k) (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).hom⟩)
  let comparison := basisProjComparison.{u, 0} k (Fin (n + 1) → k) (Fin (n + 1))
    (Pi.basisFun k (Fin (n + 1)))
  have : comparison.inv.IsOver (Spec (.of k)) := projMvPolynomialIsoProjSym_inv_isOver k n
  obtain ⟨e⟩ := twistingSheaf_iso_pushforward_projSym k n m
  have h2 := (comparison.inv.moduleFinite_cohomology_pushforward_iff k _ j).mpr h
  exact Module.Finite.equiv (Scheme.Modules.cohomologyBaseLinearEquivOfIso k e j).symm

/-- On `Proj Sym(k¹)` (a point), every twisting sheaf has finite-dimensional zeroth cohomology:
`Proj Sym(k¹)` is a closed subscheme of the projective line over `k`. -/
theorem projSymOne_finite_cohomology_zero_twistingSheaf (m : ℤ) :
    Module.Finite k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 1 → k)) m) 0) := by
  let l : (Fin 2 → k) →ₗ[k] (Fin 1 → k) := LinearMap.funLeft k k (fun _ : Fin 1 => (0 : Fin 2))
  have hl : Function.Surjective l :=
    LinearMap.funLeft_surjective_of_injective k k _ (fun a b _ => Subsingleton.elim a b)
  let φ := SymmetricAlgebra.gradedMap k l
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨x, hx⟩ := SymmetricAlgebra.map_surjective k l hl y
    exact ⟨x, by rw [SymmetricAlgebra.gradedMap_apply]; exact hx⟩
  let c := Proj.map φ (HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφ)
  have : IsClosedImmersion c := AlgebraicGeometry.Proj.isClosedImmersion_map φ _ hφ
  have : c.IsOver (Spec (.of k)) := by
    constructor
    change c ≫ TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k) =
      TauCeti.SymmetricAlgebra.projToSpec k (Fin 1 → k)
    rw [TauCeti.SymmetricAlgebra.projToSpec_def, TauCeti.SymmetricAlgebra.projToSpec_def,
      AlgebraicGeometry.Proj.map_toSpecZero_assoc, ← Spec.map_comp]
    congr 2
    ext r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    change SymmetricAlgebra.gradedMap k l (algebraMap k _ r) = algebraMap k _ r
    rw [SymmetricAlgebra.gradedMap_apply]
    exact AlgHom.commutes _ r
  let O := Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 1 → k)) m
  have : TauCeti.SheafOfModules.IsInvertible
      (R := (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 1 → k))).ringCatSheaf) O :=
    inferInstance
  let F : _root_.SheafOfModules
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 1 → k))).ringCatSheaf := O
  have : O.IsFiniteType := inferInstanceAs F.IsFiniteType
  exact Scheme.Modules.finite_cohomology_of_isFinite_to_projectiveLine k c O 0

end bridge

/-- Serre's projective-space cohomology input: twists have finite-dimensional cohomology,
and coherent sheaves have no cohomology above the projective dimension. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.twists"]
theorem projective_space_twists_and_cohomological_dimension
    (k : Type u) [Field k] (n : ℕ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
    let X := Proj A
    let f : X ⟶ Spec (.of k) :=
      Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A 0)))
    letI : X.Over (Spec (.of k)) := (show (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Over (Spec (.of k)) from ⟨(relativeProjOverComplex (R := k) (A := MvPolynomial (Fin (n + 1)) k) (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).hom⟩)
    (∀ (m : ℤ) (j : ℕ),
        FiniteDimensional k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (Proj.twistingSheaf A m) j) ∧
        (n < j → Subsingleton (Sheaf.H
          ((SheafOfModules.toSheaf X.ringCatSheaf).obj
            (Proj.twistingSheaf A m)) j))) ∧
      (∀ (G : X.Modules), (SheafOfModules.IsCoherent G) → ∀ (j : ℕ), n < j →
        Subsingleton (Sheaf.H
          ((SheafOfModules.toSheaf X.ringCatSheaf).obj G) j)) := by
  intro A X f
  let := (show (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Over (Spec (.of k)) from ⟨(relativeProjOverComplex (R := k) (A := MvPolynomial (Fin (n + 1)) k) (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).hom⟩)
  refine ⟨fun m j => ⟨?_, fun hj => projMvPolynomial_subsingleton_cohomology k n _ j hj⟩,
    fun G hG j hj => ?_⟩
  · rcases Nat.lt_or_ge n j with hj | hj
    · have := projMvPolynomial_subsingleton_cohomology k n (Proj.twistingSheaf A m) j hj
      infer_instance
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain rfl : j = 0 := by omega
        haveI : Module.Finite k
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) k) m) 0) :=
          projMvPolynomial_finite_cohomology_twistingSheaf k 0 m 0
            (projSymOne_finite_cohomology_zero_twistingSheaf k m)
        exact (inferInstance :
          FiniteDimensional k
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (Proj.twistingSheaf A m) 0))
      · have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
        haveI : Module.Finite k
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) m) j) :=
          projMvPolynomial_finite_cohomology_twistingSheaf k n m j
            ((Pi.basisFun k (Fin (n + 1))).finite_cohomology_twistingSheaf m j)
        exact (inferInstance :
          FiniteDimensional k
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (Proj.twistingSheaf A m) j))
  · have : SheafOfModules.IsCoherent G := hG
    have : G.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent G
    exact projMvPolynomial_subsingleton_cohomology k n G j hj

end HodgeAtoms
