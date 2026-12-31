module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData
import HodgeConjecture.Mathlib.AlgebraicTopology.StdSimplex
public import Mathlib.CategoryTheory.Extensive
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.Sheaves.Presheaf
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.RingTheory.TensorProduct.IsDomain
import TauCeti.Topology.Algebra.ConstMulAction
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_harmonic_representative_aux
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.conjugation_symmetry.conj_closed_form
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_real_representative_harmonic_conj
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.harmonic_zero

import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.tower
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.conjugation_symmetry.de_rham_class_conj

public section

open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option cleanup.letToHave false in
/-- A real singular cohomology class whose complexification has type `(1,1)` admits a
real-valued harmonic closed `(1,1)` representative. -/
@[blueprint "HodgeAtoms.hodgeRiemannPrimitive11_real_harmonic_representative"]
theorem hodgeRiemannPrimitive11_real_harmonic_representative
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℂ, E) ω M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) M)
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hfinite : ∀ n : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of M)).homology n))
    (v : (TopCat.of M).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2)
    (hType : (HodgeAtoms.singularCohomologyULiftEquiv ℂ (TopCat.of M) 2)
        ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) (TopCat.of M)).1.2 2
          ((HodgeAtoms.singularCohomologyULiftEquiv ℝ (TopCat.of M) 2).symm v)) ∈
      (HodgeAtoms.deRhamClass (E := E) M).2 1 1) :
    ∃ α' : (HodgeAtoms.closedForms E M).1 (1 + 1),
      HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (1 + 1) α'.1 ∈
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) 1 1 ∧
      (∀ (y : M) (u : Fin (1 + 1) → TangentSpace 𝓘(ℝ, E) y),
        (α'.1.1 y u).im = 0) ∧
      α'.1 ∈ (HodgeAtoms.smoothHermitianHodgeData hσ.compatible.metric
        (fun x v w => by
          convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
            exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply
              (E := E) x _).symm)).2.2.1 (1 + 1) ∧
      (HodgeAtoms.deRhamClass (E := E) M).1 (1 + 1) α' =
        (HodgeAtoms.singularCohomologyULiftEquiv ℂ (TopCat.of M) 2)
          ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) (TopCat.of M)).1.2 2
            ((HodgeAtoms.singularCohomologyULiftEquiv ℝ (TopCat.of M) 2).symm v)) := by
  let cv := (singularCohomologyULiftEquiv ℂ (TopCat.of M) 2)
    ((singularCoefficientChange (algebraMap ℝ ℂ) (TopCat.of M)).1.2 2
      ((singularCohomologyULiftEquiv ℝ (TopCat.of M) 2).symm v))
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M
  have hherm : isHermitianMetric (Module.finrank ℂ E) rfl M hσ.compatible.metric :=
    fun x v w => by
      convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
        exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x _).symm
  have hrep : ∃ α : (closedForms E M).1 (1 + 1),
      smoothKFormsToSmoothFormEquiv (E := E) M (1 + 1) α.1 ∈ J.typeForms (F := ℂ) 1 1 ∧
      α.1 ∈ (smoothHermitianHodgeData hσ.compatible.metric hherm).2.2.1 (1 + 1) ∧
      (deRhamClass (E := E) M).1 (1 + 1) α = cv :=
    kahlerHodgeClassHarmonicRepresentative (E := E) (X := M) σ hσ
      (1 : ℤ) (1 : ℤ) (by norm_num) (by norm_num) ⟨cv, hType⟩
  obtain ⟨α, hαT, hαH, hαcl⟩ := hrep
  obtain ⟨ψ, hψconj, _⟩ :=
    conj_closedForm_isOfType (E := E) M (1 + 1) 1 1 α ((J.mem_typeForms 1 1 _).mp hαT)
  have hψH := primitive_form_real_representative_harmonic_conj
    (E := E) (Y := M) (g := hσ.compatible.metric) (hg := hherm)
    (k := 1 + 1) (φ := α.1) (ψ := ψ.1) hψconj hαH
  let X := TopCat.of M
  let cc : X.singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) 2 →+
      X.singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) 2 :=
    ((singularCoefficientChange (starRingEnd ℂ) X).1.2 2).hom.toAddMonoidHom
  have fixes {K : Type} [CommRing K] (f : K →+* ℂ)
      (hf : ∀ a, starRingEnd ℂ (f a) = f a)
      (y : X.singularCohomology (ModuleCat.of K (ULift.{0} K)) K
        (ModuleCat.of K (ULift.{0} K)) 2) :
      cc (((singularCoefficientChange f X).1.2 2).hom y) =
        ((singularCoefficientChange f X).1.2 2).hom y := by
    have he : (starRingEnd ℂ).comp f = f := RingHom.ext hf
    exact (singularCoefficientChange_tower X 2 f (starRingEnd ℂ) y).trans
      (congrArg (fun g : K →+* ℂ => ((singularCoefficientChange g X).1.2 2).hom y) he)
  have heq : ⇑cc = ⇑(complexConjugation M hfinite 2).1 := by
    refine (complexConjugation M hfinite 2).2.2.2.2.2.1 cc ?_ ?_
    · intro y
      change cc (((rationalToComplexBettiCoefficients X).1.2.1 2).hom y) =
        ((rationalToComplexBettiCoefficients X).1.2.1 2).hom y
      rw [(rationalToComplexBettiCoefficients X).2.2.1 2]
      exact fixes (algebraMap ℚ ℂ) (fun q => by
        rw [eq_ratCast]; exact map_ratCast (starRingEnd ℂ) q) y
    · intro z w
      exact ((singularCoefficientChange (starRingEnd ℂ) X).1.2 2).hom.map_smul z w
  let eC := singularCohomologyULiftEquiv ℂ X 2
  have hconj : (complexConjugation M hfinite 2).1
      (eC.symm ((deRhamClass (E := E) M).1 2 α)) =
        eC.symm ((deRhamClass (E := E) M).1 2 ψ) := by
    dsimp only [eC]
    rw [deRhamClass_fst_eq_deRhamClassMap, singularCohomologyULiftEquiv.eq_def]
    exact deRhamClassMap_conj (E := E) M hfinite 2 α ψ hψconj
  have hψcl : (deRhamClass (E := E) M).1 (1 + 1) ψ = cv := by
    apply eC.symm.injective
    refine hconj.symm.trans ?_
    rw [hαcl, ← heq]
    have hv : eC.symm cv =
        ((singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 2).hom
          ((singularCohomologyULiftEquiv ℝ X 2).symm v) :=
      eC.symm_apply_apply _
    rw [hv]
    exact fixes (algebraMap ℝ ℂ) (fun r => Complex.conj_ofReal r) _
  have hreal : ψ = α := by
    let A : Submodule ℂ (∀ y : M, TangentSpace 𝓘(ℝ, E) y [⋀^Fin (1 + 1)]→L[ℝ] ℂ) :=
      (smoothKForms (E := E) M).1 (1 + 1)
    let instAddA : AddCommGroup A := Submodule.addCommGroup A
    let instModA : Module ℂ A := Submodule.module A
    let Z : Submodule ℂ A := (closedForms E M).1 (1 + 1)
    let instAddZ : AddCommGroup Z := Submodule.addCommGroup Z
    let instModZ : Module ℂ Z := Submodule.module Z
    let a : Z := α
    let b : Z := ψ
    let D : Z →ₗ[ℂ] X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      (deRhamClass (E := E) M).1 (1 + 1)
    have hd : D (b - a) = 0 :=
      (map_sub D b a).trans (sub_eq_zero.mpr (hψcl.trans hαcl.symm))
    have hh : (b - a : Z).val ∈
        (smoothHermitianHodgeData hσ.compatible.metric hherm).2.2.1 (1 + 1) :=
      Submodule.sub_mem _ hψH hαH
    have hz : b - a = 0 := primitiveHodgeRiemann_primitive_form_wedge_vanishes_harmonic_zero
      σ hσ (1 + 1) (b - a) hh hd
    have hba : b = a := sub_eq_zero.mp hz
    exact hba
  refine ⟨α, hαT, ?_, hαH, hαcl⟩
  intro y u
  have hc := hψconj y u
  rw [hreal] at hc
  have hi := congrArg Complex.im hc
  rw [Complex.conj_im] at hi
  linarith

end HodgeAtoms
