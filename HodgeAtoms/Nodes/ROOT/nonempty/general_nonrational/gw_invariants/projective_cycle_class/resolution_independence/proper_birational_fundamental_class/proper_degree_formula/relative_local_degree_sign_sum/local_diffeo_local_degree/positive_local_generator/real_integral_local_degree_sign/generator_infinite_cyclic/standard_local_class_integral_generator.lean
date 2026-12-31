module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.local_field_orientation_generator.integral_local_homology_vanishes_below.euclidean_integral_local_homology_vanishes_below

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.punctured_real_relative_homology_integral_cyclic.one_dimensional_case.punctured_line_h0_kernel_cyclic.punctured_line_h0_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.standard_local_class_is_primitive.identity_simplex_integral_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.standard_local_class_is_primitive.affine_simplex_local_comparison
public import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.FundamentalClass
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativePairExcisionUniverse
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Order.Ring.Idempotent
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Extensive
public import Mathlib.CategoryTheory.Limits.Sifted
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.ContinuousMap.Star
import TauCeti.Algebra.Homology.CyclesComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.Analysis.Normed.Group.BallSphere
public import TauCeti.Topology.Algebra.ProperAction.Basic

public section

open AlgebraicTopology.Singular CategoryTheory

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.punctured_real_relative_homology_integral_cyclic.punctured_pair_sphere_comparison"]
public theorem puncturedPairSphereRelativeComparison
    (d : ℕ) (hd : 2 ≤ d)
    (x : ↥(Metric.sphere (0 : Fin d → ℝ) 1)) :
    (hSpherePunctured : Nonempty
      (Homology ℤ (TopCat.of (Metric.sphere (0 : Fin d → ℝ) 1)) (d - 1) ≅
        Homology ℤ (puncturedPair ℝ d).snd (d - 1))) →
    Nonempty
      (RelativeHomology ℤ (puncturedPair ℝ d) d ≃+
        RelativeHomology ℤ
        (TopPair.ofSubset (X := TopCat.of ↥(Metric.sphere (0 : Fin d → ℝ) 1))
            ({x} : Set (TopCat.of ↥(Metric.sphere (0 : Fin d → ℝ) 1)))) (d - 1)) := by
  intro hSpherePunctured
  let P := puncturedPair ℝ d
  let hEuclid := relativeChainShortComplex_shortExact ℤ P
  let hRel : (ComplexShape.down ℕ).Rel d (d - 1) :=
    ComplexShape.down_mk d (d - 1) (by omega)
  have hAmbientZero (k : ℕ) (hk : k ≠ 0) :
      CategoryTheory.Limits.IsZero (Homology ℤ (TopCat.of (Fin d → ℝ)) k) := by
    let e := (ContractibleSpace.hequiv_unit (Fin d → ℝ)).some
    let F : CategoryTheory.Functor (ModuleCat ℤ)
        (CategoryTheory.Functor TopCat (ModuleCat ℤ)) := by
      let : CategoryTheory.Limits.HasCoproducts.{0} AddCommGrpCat.{0} :=
        ⟨fun _ => AddCommGrpCat.hasColimitsOfShape⟩
      let : CategoryTheory.Limits.HasCoproducts.{0} (ModuleCat.{0} ℤ) :=
        ⟨fun I => ModuleCat.hasColimitsOfShape ℤ (CategoryTheory.Discrete I)⟩
      exact AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) k
    let F := F.obj (ModuleCat.of ℤ ℤ)
    let f : TopCat.of (Fin d → ℝ) ⟶ TopCat.of Unit := TopCat.ofHom e.toFun
    let g : TopCat.of Unit ⟶ TopCat.of (Fin d → ℝ) := TopCat.ofHom e.invFun
    let φ : F.obj (TopCat.of (Fin d → ℝ)) ≅ F.obj (TopCat.of Unit) :=
      CategoryTheory.Iso.mk (F.map f) (F.map g) (by
        rw [← F.map_comp, ← F.map_id]
        exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
          e.left_inv.some (ModuleCat.of ℤ ℤ) k) (by
        rw [← F.map_comp, ← F.map_id]
        exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
          e.right_inv.some (ModuleCat.of ℤ ℤ) k)
    exact (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat (R := ℤ)) k (ModuleCat.of ℤ ℤ) (TopCat.of Unit) hk).of_iso φ
  let eEuclid := hEuclid.δIso d (d - 1) hRel
    (hAmbientZero d (by omega)) (hAmbientZero (d - 1) (by omega))
  let ePunctured : RelativeHomology ℤ P d ≃+ Homology ℤ P.snd (d - 1) :=
    eEuclid.toLinearEquiv.toAddEquiv
  let eSpherePunctured : Homology ℤ P.snd (d - 1) ≃+ 
      Homology ℤ (TopCat.of (Metric.sphere (0 : Fin d → ℝ) 1)) (d - 1) :=
    hSpherePunctured.some.symm.toLinearEquiv.toAddEquiv
  let Q := TopPair.ofSubset
    (X := TopCat.of ↥(Metric.sphere (0 : Fin d → ℝ) 1))
    ({x} : Set (TopCat.of ↥(Metric.sphere (0 : Fin d → ℝ) 1)))
  let hSphere := relativeChainShortComplex_shortExact ℤ Q
  let hSphereMap := HomologicalComplex.homologyMap
    (relativeChainShortComplex ℤ Q).g (d - 1)
  have hSphereMapIsIso : IsIso hSphereMap := by
    let hPoint (k : ℕ) := HomologicalComplex.homologyMap
      ((chainPairFunctor ℤ).obj Q).hom k
    have hPointPositive (k : ℕ) (hk : k ≠ 0) :
        CategoryTheory.Limits.IsZero (Homology ℤ Q.snd k) := by
      have : Subsingleton Q.snd := by
        change Subsingleton ↥({x} : Set (TopCat.of ↥(Metric.sphere (0 : Fin d → ℝ) 1)))
        infer_instance
      let : TotallyDisconnectedSpace Q.snd :=
        (totallyDisconnectedSpace_iff_connectedComponent_subsingleton).2
          (fun _ _ _ _ _ => Subsingleton.elim _ _)
      exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat (R := ℤ)) k (ModuleCat.of ℤ ℤ) Q.snd hk
    have hPointMapZero : (hPoint (d - 1)).hom = 0 := by
      have hzero := ModuleCat.subsingleton_of_isZero (hPointPositive (d - 1) (by omega))
      ext z
      have hz : z = 0 := hzero.elim z 0
      simp [hz]
    have hPointMapMono : CategoryTheory.Mono (hPoint (d - 2)) := by
      by_cases hd3 : 3 ≤ d
      · have hzero := ModuleCat.subsingleton_of_isZero
          (hPointPositive (d - 2) (by omega))
        apply (ModuleCat.mono_iff_injective (hPoint (d - 2))).2
        intro a b _
        exact hzero.elim a b
      · have hdEq : d = 2 := by omega
        subst d
        have : Subsingleton Q.snd := by
          change Subsingleton ↥({x} : Set (TopCat.of ↥(Metric.sphere (0 : Fin 2 → ℝ) 1)))
          infer_instance
        have : Subsingleton ↑((𝟭 TopCat).obj Q.left) := by
          change Subsingleton Q.snd
          infer_instance
        let : PathConnectedSpace ↑((𝟭 TopCat).obj Q.left) :=
          ⟨⟨Classical.choice (show Nonempty Q.snd from ⟨⟨x, by simp⟩⟩)⟩,
            fun a b => by
              have hab : a = b := Subsingleton.elim a b
              rw [hab]⟩
        let : PathConnectedSpace ↑((𝟭 TopCat).obj Q.right) :=
          (isPathConnected_iff_pathConnectedSpace.mp
            (isPathConnected_sphere (by norm_num : 1 < Module.rank ℝ (Fin 2 → ℝ))
              (0 : Fin 2 → ℝ) (by norm_num : (0 : ℝ) ≤ 1)))
        let : CategoryTheory.Limits.HasCoproducts.{0} AddCommGrpCat.{0} :=
          ⟨fun _ => AddCommGrpCat.hasColimitsOfShape⟩
        let : CategoryTheory.Limits.HasCoproducts.{0} (ModuleCat.{0} ℤ) :=
          ⟨fun I => ModuleCat.hasColimitsOfShape ℤ (CategoryTheory.Discrete I)⟩
        have hIso : IsIso (hPoint 0) := by
          change IsIso (((AlgebraicTopology.singularHomologyFunctor
            (ModuleCat ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map Q.hom)
          exact TopCat.singularHomologyMap_zero_isIso Q.hom (ModuleCat.of ℤ ℤ)
        let : IsIso (hPoint 0) := hIso
        exact inferInstance
    let hRange : CategoryTheory.ShortComplex (ModuleCat ℤ) :=
      CategoryTheory.ShortComplex.mk (hSphere.δ (d - 1) (d - 2)
        (ComplexShape.down_mk (d - 1) (d - 2) (by omega)))
        (hPoint (d - 2)) (hSphere.δ_comp (d - 1) (d - 2)
          (ComplexShape.down_mk (d - 1) (d - 2) (by omega)))
    have hDeltaZero : hRange.f = 0 := by
      ext z
      apply (ModuleCat.mono_iff_injective (hPoint (d - 2))).mp hPointMapMono
      have hcomp : (hPoint (d - 2)).hom ((hSphere.δ (d - 1) (d - 2)
          (ComplexShape.down_mk (d - 1) (d - 2) (by omega))).hom z) = 0 := by
        have hh := ConcreteCategory.congr_hom (hSphere.δ_comp (d - 1) (d - 2)
          (ComplexShape.down_mk (d - 1) (d - 2) (by omega))) z
        simp only [ModuleCat.hom_zero, LinearMap.zero_apply] at hh
        rw [CategoryTheory.comp_apply] at hh
        change (hPoint (d - 2)).hom ((hSphere.δ (d - 1) (d - 2)
          (ComplexShape.down_mk (d - 1) (d - 2) (by omega))).hom z) = 0 at hh
        exact hh
      change (hPoint (d - 2)).hom (hRange.f.hom z) =
        (hPoint (d - 2)).hom 0
      rw [hcomp]
      simp
    let hSurj : CategoryTheory.ShortComplex (ModuleCat ℤ) :=
      CategoryTheory.ShortComplex.mk hSphereMap
        (hSphere.δ (d - 1) (d - 2)
          (ComplexShape.down_mk (d - 1) (d - 2) (by omega)))
        (hSphere.comp_δ (d - 1) (d - 2)
          (ComplexShape.down_mk (d - 1) (d - 2) (by omega)))
    have hSurjExact := hSphere.homology_exact₃ (d - 1) (d - 2)
      (ComplexShape.down_mk (d - 1) (d - 2) (by omega))
    have hEpi : CategoryTheory.Epi hSphereMap := hSurjExact.epi_f hDeltaZero
    have hMono : CategoryTheory.Mono hSphereMap := by
      have hAbsExact := hSphere.homology_exact₂ (d - 1)
      have hPointMapZero' : hPoint (d - 1) = 0 := by
        apply ModuleCat.hom_ext
        exact hPointMapZero
      exact hAbsExact.mono_g hPointMapZero'
    exact (isIso_iff_mono_and_epi hSphereMap).2 ⟨hMono, hEpi⟩
  have hSphereMapEquiv : Homology ℤ Q.fst (d - 1) ≃+ RelativeHomology ℤ Q (d - 1) :=
    (asIso hSphereMap).toLinearEquiv.toAddEquiv
  exact ⟨ePunctured.trans (eSpherePunctured.trans hSphereMapEquiv)⟩

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.punctured_real_relative_homology_integral_cyclic.sphere_relative_homology_integral_cyclic"]
public theorem sphereRelativeHomologyIntegralCyclic
    (d : ℕ) (hd : 2 ≤ d)
    (x : ↥(Metric.sphere (0 : Fin d → ℝ) 1))
    (hCube : Nonempty (Metric.sphere (0 : Fin d → ℝ) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hEuclidean : Nonempty
      (Homology ℤ (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (d - 1) ≅ ↧ℤ)) :
    Nonempty
      (RelativeHomology ℤ
        (TopPair.ofSubset (X := TopCat.of ↥(Metric.sphere (0 : Fin d → ℝ) 1))
          ({x} : Set (TopCat.of ↥(Metric.sphere (0 : Fin d → ℝ) 1)))) (d - 1) ≃+ ℤ) := by
  let : CategoryTheory.Limits.HasCoproducts.{0} AddCommGrpCat.{0} :=
    ⟨fun _ => AddCommGrpCat.hasColimitsOfShape⟩
  let : CategoryTheory.Limits.HasCoproducts.{0} (ModuleCat.{0} ℤ) :=
    ⟨fun I => ModuleCat.hasColimitsOfShape ℤ (CategoryTheory.Discrete I)⟩
  let Q := TopPair.ofSubset
    (X := TopCat.of ↥(Metric.sphere (0 : Fin d → ℝ) 1))
    ({x} : Set (TopCat.of ↥(Metric.sphere (0 : Fin d → ℝ) 1)))
  let hSphere := relativeChainShortComplex_shortExact ℤ Q
  let hSphereMap := HomologicalComplex.homologyMap
    (relativeChainShortComplex ℤ Q).g (d - 1)
  have hSphereMapIsIso : IsIso hSphereMap := by
    let hPoint (k : ℕ) := HomologicalComplex.homologyMap
      ((chainPairFunctor ℤ).obj Q).hom k
    have hPointPositive (k : ℕ) (hk : k ≠ 0) :
        CategoryTheory.Limits.IsZero (Homology ℤ Q.snd k) := by
      have : Subsingleton Q.snd := by
        change Subsingleton ↥({x} : Set (TopCat.of ↥(Metric.sphere (0 : Fin d → ℝ) 1)))
        infer_instance
      let : TotallyDisconnectedSpace Q.snd :=
        (totallyDisconnectedSpace_iff_connectedComponent_subsingleton).2
          (fun _ _ _ _ _ => Subsingleton.elim _ _)
      exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat (R := ℤ)) k (ModuleCat.of ℤ ℤ) Q.snd hk
    have hPointMapZero : (hPoint (d - 1)).hom = 0 := by
      have hzero := ModuleCat.subsingleton_of_isZero (hPointPositive (d - 1) (by omega))
      ext z
      have hz : z = 0 := hzero.elim z 0
      simp [hz]
    have hPointMapMono : CategoryTheory.Mono (hPoint (d - 2)) := by
      by_cases hd3 : 3 ≤ d
      · have hzero := ModuleCat.subsingleton_of_isZero
          (hPointPositive (d - 2) (by omega))
        apply (ModuleCat.mono_iff_injective (hPoint (d - 2))).2
        intro a b _
        exact hzero.elim a b
      · have hdEq : d = 2 := by omega
        subst d
        have : Subsingleton Q.snd := by
          change Subsingleton ↥({x} : Set (TopCat.of ↥(Metric.sphere (0 : Fin 2 → ℝ) 1)))
          infer_instance
        have : Subsingleton ↑((𝟭 TopCat).obj Q.left) := by
          change Subsingleton Q.snd
          infer_instance
        let : PathConnectedSpace ↑((𝟭 TopCat).obj Q.left) :=
          ⟨⟨Classical.choice (show Nonempty Q.snd from ⟨⟨x, by simp⟩⟩)⟩,
            fun a b => by
              have hab : a = b := Subsingleton.elim a b
              rw [hab]⟩
        let : PathConnectedSpace ↑((𝟭 TopCat).obj Q.right) :=
          (isPathConnected_iff_pathConnectedSpace.mp
            (isPathConnected_sphere (by norm_num : 1 < Module.rank ℝ (Fin 2 → ℝ))
              (0 : Fin 2 → ℝ) (by norm_num : (0 : ℝ) ≤ 1)))
        have hIso : IsIso (hPoint 0) := by
          change IsIso (((AlgebraicTopology.singularHomologyFunctor
            (ModuleCat ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map Q.hom)
          exact TopCat.singularHomologyMap_zero_isIso Q.hom (ModuleCat.of ℤ ℤ)
        let : IsIso (hPoint 0) := hIso
        exact inferInstance
    let hRange : CategoryTheory.ShortComplex (ModuleCat ℤ) :=
      CategoryTheory.ShortComplex.mk (hSphere.δ (d - 1) (d - 2)
        (ComplexShape.down_mk (d - 1) (d - 2) (by omega)))
        (hPoint (d - 2)) (hSphere.δ_comp (d - 1) (d - 2)
          (ComplexShape.down_mk (d - 1) (d - 2) (by omega)))
    have hDeltaZero : hRange.f = 0 := by
      ext z
      apply (ModuleCat.mono_iff_injective (hPoint (d - 2))).mp hPointMapMono
      have hcomp : (hPoint (d - 2)).hom ((hSphere.δ (d - 1) (d - 2)
          (ComplexShape.down_mk (d - 1) (d - 2) (by omega))).hom z) = 0 := by
        have hh := ConcreteCategory.congr_hom (hSphere.δ_comp (d - 1) (d - 2)
          (ComplexShape.down_mk (d - 1) (d - 2) (by omega))) z
        simp only [ModuleCat.hom_zero, LinearMap.zero_apply] at hh
        rw [CategoryTheory.comp_apply] at hh
        change (hPoint (d - 2)).hom ((hSphere.δ (d - 1) (d - 2)
          (ComplexShape.down_mk (d - 1) (d - 2) (by omega))).hom z) = 0 at hh
        exact hh
      change (hPoint (d - 2)).hom (hRange.f.hom z) =
        (hPoint (d - 2)).hom 0
      rw [hcomp]
      simp
    let hSurj : CategoryTheory.ShortComplex (ModuleCat ℤ) :=
      CategoryTheory.ShortComplex.mk hSphereMap
        (hSphere.δ (d - 1) (d - 2)
          (ComplexShape.down_mk (d - 1) (d - 2) (by omega)))
        (hSphere.comp_δ (d - 1) (d - 2)
          (ComplexShape.down_mk (d - 1) (d - 2) (by omega)))
    have hSurjExact := hSphere.homology_exact₃ (d - 1) (d - 2)
      (ComplexShape.down_mk (d - 1) (d - 2) (by omega))
    have hEpi : CategoryTheory.Epi hSphereMap := hSurjExact.epi_f hDeltaZero
    have hMono : CategoryTheory.Mono hSphereMap := by
      have hAbsExact := hSphere.homology_exact₂ (d - 1)
      have hPointMapZero' : hPoint (d - 1) = 0 := by
        apply ModuleCat.hom_ext
        exact hPointMapZero
      exact hAbsExact.mono_g hPointMapZero'
    exact (isIso_iff_mono_and_epi hSphereMap).2 ⟨hMono, hEpi⟩
  let hRelative : Homology ℤ Q.fst (d - 1) ≃+ RelativeHomology ℤ Q (d - 1) :=
    (asIso hSphereMap).toLinearEquiv.toAddEquiv
  let hAbsolute : Homology ℤ Q.fst (d - 1) ≃+ ℤ := by
    let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) (d - 1)).obj
      (ModuleCat.of ℤ ℤ)
    have hspace : Homology ℤ Q.fst (d - 1) ≅
        Homology ℤ (TopCat.of (Metric.sphere
          (0 : EuclideanSpace ℝ (Fin d)) 1)) (d - 1) :=
      F.mapIso (TopCat.isoOfHomeo hCube.some)
    exact (hspace.trans hEuclidean.some).toLinearEquiv.toAddEquiv
  exact ⟨hRelative.symm.trans hAbsolute⟩

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.punctured_real_relative_homology_integral_cyclic.one_dimensional_case.relative_boundary_kernel_iso"]
public theorem puncturedRealRelativeHomologyIntegralOneDimensionalBoundaryKernelIso :
    ∃ e : ((relativeChainShortComplex ℤ
        (TopPair.ofSubset (X := TopCat.of ℝ) ({0}ᶜ : Set ℝ))).X₃).homology 1 ≃+
        LinearMap.ker ((HomologicalComplex.homologyMap
          ((chainPairFunctor ℤ).obj
            (TopPair.ofSubset (X := TopCat.of ℝ) ({0}ᶜ : Set ℝ))).hom 0).hom),
      ∀ x, (LinearMap.ker ((HomologicalComplex.homologyMap
          ((chainPairFunctor ℤ).obj
            (TopPair.ofSubset (X := TopCat.of ℝ) ({0}ᶜ : Set ℝ))).hom 0).hom)).subtype
          (e x) =
        ((relativeChainShortComplex_shortExact ℤ
          (TopPair.ofSubset (X := TopCat.of ℝ) ({0}ᶜ : Set ℝ))).δ 1 0
            (ComplexShape.down_mk 1 0 (by omega))).hom x := by
  let P : TopPair := TopPair.ofSubset (X := TopCat.of ℝ) ({0}ᶜ : Set ℝ)
  let hS := relativeChainShortComplex_shortExact ℤ P
  let hRel : (ComplexShape.down ℕ).Rel 1 0 :=
    ComplexShape.down_mk 1 0 (by omega)
  let δ := hS.δ 1 0 hRel
  let hIncl := HomologicalComplex.homologyMap ((chainPairFunctor ℤ).obj P).hom 0
  let hAbs := HomologicalComplex.homologyMap (relativeChainShortComplex ℤ P).g 1
  have hAmbient : CategoryTheory.Limits.IsZero (Homology ℤ (TopCat.of ℝ) 1) := by
    let e := (ContractibleSpace.hequiv_unit ℝ).some
    let F : CategoryTheory.Functor (ModuleCat ℤ)
        (CategoryTheory.Functor TopCat (ModuleCat ℤ)) := by
      letI : CategoryTheory.Limits.HasCoproducts.{0} AddCommGrpCat.{0} :=
        ⟨fun _ => AddCommGrpCat.hasColimitsOfShape⟩
      letI : CategoryTheory.Limits.HasCoproducts.{0} (ModuleCat.{0} ℤ) :=
        ⟨fun I => ModuleCat.hasColimitsOfShape ℤ (CategoryTheory.Discrete I)⟩
      exact AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1
    let F := F.obj (ModuleCat.of ℤ ℤ)
    let f : TopCat.of ℝ ⟶ TopCat.of Unit := TopCat.ofHom e.toFun
    let g : TopCat.of Unit ⟶ TopCat.of ℝ := TopCat.ofHom e.invFun
    let φ : F.obj (TopCat.of ℝ) ≅ F.obj (TopCat.of Unit) :=
      CategoryTheory.Iso.mk (F.map f) (F.map g) (by
        rw [← F.map_comp, ← F.map_id]
        exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
          e.left_inv.some (ModuleCat.of ℤ ℤ) 1) (by
        rw [← F.map_comp, ← F.map_id]
        exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
          e.right_inv.some (ModuleCat.of ℤ ℤ) 1)
    exact (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat (R := ℤ)) 1 (ModuleCat.of ℤ ℤ) (TopCat.of Unit) (by decide)).of_iso φ
  let Srange : CategoryTheory.ShortComplex (ModuleCat ℤ) :=
    CategoryTheory.ShortComplex.mk δ hIncl (by
      exact hS.δ_comp 1 0 hRel)
  have hRangeExact : Srange.Exact := hS.homology_exact₁ 1 0 hRel
  have hRangeElem :=
    (CategoryTheory.ShortComplex.exact_iff_of_hasForget (S := Srange)).mp hRangeExact
  let Sker : CategoryTheory.ShortComplex (ModuleCat ℤ) :=
    CategoryTheory.ShortComplex.mk hAbs δ (by
      exact hS.comp_δ 1 0 hRel)
  have hKerExact : Sker.Exact := hS.homology_exact₃ 1 0 hRel
  have hKerElem :=
    (CategoryTheory.ShortComplex.exact_iff_of_hasForget (S := Sker)).mp hKerExact
  have hSub : Subsingleton (Homology ℤ (TopCat.of ℝ) 1) :=
    ModuleCat.subsingleton_of_isZero hAmbient
  have hδInj : Function.Injective δ.hom := by
    intro x y hxy
    have hzero : δ.hom (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨a, ha⟩ := hKerElem (x - y) hzero
    have ha0 : a = 0 := hSub.elim a 0
    rw [ha0, map_zero] at ha
    exact sub_eq_zero.mp ha.symm
  let eHom : ((relativeChainShortComplex ℤ P).X₃).homology 1 →+
      LinearMap.ker hIncl.hom := {
    toFun := fun x => ⟨δ.hom x, by
      apply LinearMap.mem_ker.mpr
      change hIncl.hom (δ.hom x) = 0
      exact Srange.zero_apply x⟩
    map_zero' := by
      apply Subtype.ext
      exact map_zero δ.hom
    map_add' := by
      intro x y
      apply Subtype.ext
      exact map_add δ.hom x y
  }
  have eHomInj : Function.Injective eHom := by
    intro x y hxy
    apply hδInj
    exact congrArg Subtype.val hxy
  have eHomSurj : Function.Surjective eHom := by
    intro y
    have hy := y.2
    obtain ⟨x, hx⟩ := hRangeElem y.1 hy
    refine ⟨x, ?_⟩
    apply Subtype.ext
    exact hx
  let e := AddEquiv.ofBijective eHom ⟨eHomInj, eHomSurj⟩
  refine ⟨e, ?_⟩
  intro x
  rfl

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.punctured_real_relative_homology_integral_cyclic.one_dimensional_case.punctured_line_h0_kernel_cyclic.line_h0_inclusion_sum_formula"]
public theorem puncturedLineH0InclusionSumFormula :
    let P := puncturedPair ℝ 1
    let A := HomologicalComplex.homology ((chainPairFunctor ℤ).obj P).left 0
    let B := HomologicalComplex.homology ((chainPairFunctor ℤ).obj P).right 0
    let f : A →ₗ[ℤ] B :=
      (HomologicalComplex.homologyMap ((chainPairFunctor ℤ).obj P).hom 0).hom
    ∀ (eComp : ZerothHomotopy P.snd ≃ Fin 2),
      ∃ eP : A ≃+ (ℤ × ℤ), ∃ eR : B ≃+ ℤ,
        ∀ x : A, eR (f x) = (eP x).1 + (eP x).2 := by
  intro P A B f eComp
  let S := TopCat.toSSet.obj P.snd
  let T := TopCat.toSSet.obj P.fst
  let R := ModuleCat.of ℤ ℤ
  let eπ : S.π₀ ≃ Fin 2 := (TopCat.zerothHomotopyEquiv (X := P.snd)).symm.trans eComp
  -- Identify `∐ (fun _ : S.π₀ => ℤ)` with `ℤ × ℤ` via `eπ`.
  let φComp : S.π₀ → (R ⟶ ModuleCat.of ℤ (ℤ × ℤ)) := fun c =>
    ModuleCat.ofHom
      { toFun := fun z : ℤ => if eπ c = 0 then (z, 0) else (0, z)
        map_add' := fun a b => by split_ifs <;> simp
        map_smul' := fun r a => by split_ifs <;> simp }
  let φ : (Limits.sigmaObj (fun (_ : S.π₀) => R)) ⟶ ModuleCat.of ℤ (ℤ × ℤ) :=
    Limits.Sigma.desc φComp
  let ψ : ModuleCat.of ℤ (ℤ × ℤ) ⟶ Limits.sigmaObj (fun (_ : S.π₀) => R) :=
    ModuleCat.ofHom
      { toFun := fun p =>
          (Limits.Sigma.ι (fun (_ : S.π₀) => R) (eπ.symm 0)).hom p.1 +
          (Limits.Sigma.ι (fun (_ : S.π₀) => R) (eπ.symm 1)).hom p.2
        map_add' := fun p q => by
          change (Limits.Sigma.ι (fun (_ : S.π₀) => R) (eπ.symm 0)).hom (p.1 + q.1) +
            (Limits.Sigma.ι (fun (_ : S.π₀) => R) (eπ.symm 1)).hom (p.2 + q.2) = _
          rw [map_add, map_add, add_add_add_comm]
        map_smul' := fun r p => by
          change (Limits.Sigma.ι (fun (_ : S.π₀) => R) (eπ.symm 0)).hom (r • p.1) +
            (Limits.Sigma.ι (fun (_ : S.π₀) => R) (eπ.symm 1)).hom (r • p.2) = _
          rw [LinearMap.map_smul, LinearMap.map_smul, ← smul_add]
          rfl }
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply Limits.Sigma.hom_ext
    intro c
    rw [Limits.Sigma.ι_comp_desc_assoc, Category.comp_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.coe_mk,
      AddHom.coe_mk, φComp, ψ]
    have h01 : eπ c = 0 ∨ eπ c = 1 := by omega
    rcases h01 with hi | hi
    · have hc : eπ.symm 0 = c := by rw [← hi, Equiv.symm_apply_apply]
      simp [hi, hc]
    · have hc : eπ.symm 1 = c := by rw [← hi, Equiv.symm_apply_apply]
      simp [hi, hc]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    have h0 : φ.hom ((Limits.Sigma.ι (fun (_ : S.π₀) => R) (eπ.symm 0)).hom p.1) = (p.1, 0) := by
      simp [φ, φComp]
    have h1 : φ.hom ((Limits.Sigma.ι (fun (_ : S.π₀) => R) (eπ.symm 1)).hom p.2) = (0, p.2) := by
      simp [φ, φComp]
    change φ.hom ((Limits.Sigma.ι (fun (_ : S.π₀) => R) (eπ.symm 0)).hom p.1 +
      (Limits.Sigma.ι (fun (_ : S.π₀) => R) (eπ.symm 1)).hom p.2) = p
    rw [map_add, h0, h1]
    ext <;> simp
  let eProdIso : (Limits.sigmaObj (fun (_ : S.π₀) => R)) ≅ ModuleCat.of ℤ (ℤ × ℤ) :=
    ⟨φ, ψ, hφψ, hψφ⟩
  let ePIso : A ≅ ModuleCat.of ℤ (ℤ × ℤ) := S.homology₀Iso R ≪≫ eProdIso
  have hPconn : PathConnectedSpace P.fst := by
    change PathConnectedSpace (Fin 1 → ℝ)
    infer_instance
  have hTconn : T.IsConnected := by
    have : PathConnectedSpace P.fst := hPconn
    change (TopCat.toSSet.obj P.fst).IsConnected
    infer_instance
  have hIsoε : IsIso (T.homology₀ε R) := by
    dsimp [SSet.homology₀ε]
    rw [isIso_comp_left_iff]
    let c₀ : T.π₀ := Classical.arbitrary _
    refine ⟨Limits.Sigma.ι (fun _ : T.π₀ => R) c₀, ?_, by simp⟩
    apply Limits.Sigma.hom_ext
    intro y
    obtain rfl : c₀ = y := Subsingleton.elim _ _
    simp
  let eRIso : B ≅ R := @asIso _ _ _ _ (T.homology₀ε R) hIsoε
  refine ⟨ePIso.toLinearEquiv.toAddEquiv, eRIso.toLinearEquiv.toAddEquiv, ?_⟩
  -- Prove the morphism-level identity `f ≫ T.homology₀ε R = ePIso.hom ≫ sumMap`.
  let sumMap : ModuleCat.of ℤ (ℤ × ℤ) ⟶ R :=
    ModuleCat.ofHom
      { toFun := fun p => p.1 + p.2
        map_add' := fun p q => by dsimp; ring
        map_smul' := fun r p => by dsimp; ring }
  have hnat : SSet.homologyMap (TopCat.toSSet.map P.hom) R 0 ≫ T.homology₀ε R =
      S.homology₀ε R := by
    rw [← cancel_epi (S.homology₀Iso R).inv]
    apply Limits.Sigma.hom_ext
    intro c
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    rw [← SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have hLHS : (S.chainComplex R).liftCycles (S.ιChainComplex x) 0 (by simp) (by simp) ≫
        (S.chainComplex R).homologyπ 0 ≫
          SSet.homologyMap (TopCat.toSSet.map P.hom) R 0 ≫ T.homology₀ε R = 𝟙 R := by
      rw [SSet.homologyMap, HomologicalComplex.homologyπ_naturality_assoc]
      have hmap : (S.chainComplex R).liftCycles (S.ιChainComplex x) 0 (by simp) (by simp) ≫
          HomologicalComplex.cyclesMap (SSet.chainComplexMap (TopCat.toSSet.map P.hom) R) 0 =
          (T.chainComplex R).liftCycles (T.ιChainComplex ((TopCat.toSSet.map P.hom).app _ x))
            0 (by simp) (by simp) := by
        rw [← cancel_mono ((T.chainComplex R).iCycles 0)]
        simp [SSet.ι_chainComplexMap_f]
        exact (T.chainComplex R).liftCycles_i _ 0 _ _
      rw [← Category.assoc, hmap]
      exact SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε T R _
    rw [hLHS, SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]
  have hsum : φ ≫ sumMap = Limits.Sigma.desc (fun _ : S.π₀ => 𝟙 R) := by
    apply Limits.Sigma.hom_ext
    intro c
    rw [Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_comp_desc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.coe_mk,
      AddHom.coe_mk, ModuleCat.hom_id, LinearMap.id_coe, id_eq, φComp, sumMap]
    split_ifs <;> simp
  have hmor : HomologicalComplex.homologyMap ((chainPairFunctor ℤ).obj P).hom 0 ≫ eRIso.hom =
      ePIso.hom ≫ sumMap := by
    change SSet.homologyMap (TopCat.toSSet.map P.hom) R 0 ≫ T.homology₀ε R =
      ((S.homology₀Iso R).hom ≫ φ) ≫ sumMap
    rw [Category.assoc, hsum]
    exact hnat
  intro x
  exact ConcreteCategory.congr_hom hmor x

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.punctured_real_relative_homology_integral_cyclic.one_dimensional_case.punctured_line_h0_kernel_cyclic"]
public theorem puncturedRealH0InclusionKernelIntegralCyclic :
    Nonempty (LinearMap.ker ((HomologicalComplex.homologyMap
      ((chainPairFunctor ℤ).obj (puncturedPair ℝ 1)).hom 0).hom) ≃+ ℤ) := by
  let P := puncturedPair ℝ 1
  let A := HomologicalComplex.homology ((chainPairFunctor ℤ).obj P).left 0
  let B := HomologicalComplex.homology ((chainPairFunctor ℤ).obj P).right 0
  let f : A →ₗ[ℤ] B :=
    (HomologicalComplex.homologyMap ((chainPairFunctor ℤ).obj P).hom 0).hom
  obtain ⟨eComp⟩ := puncturedLineH0Components
  obtain ⟨eP, eR, hFormula⟩ := puncturedLineH0InclusionSumFormula eComp
  refine ⟨{
    toFun := fun x => (eP x.1).1
    invFun := fun z => ⟨eP.symm (z, -z), ?_⟩
    left_inv := ?_
    right_inv := fun z => congrArg Prod.fst (eP.apply_symm_apply (z, -z))
    map_add' := ?_
  }⟩
  · apply LinearMap.mem_ker.mpr
    apply eR.injective
    simpa using hFormula (eP.symm (z, -z))
  · intro x
    apply Subtype.ext
    apply eP.injective
    have hsum : (eP x.1).1 + (eP x.1).2 = 0 := by
      have h := hFormula x.1
      rw [LinearMap.mem_ker.mp x.2] at h
      simpa using h.symm
    have hpair : ((eP x.1).1, -(eP x.1).1) = eP x.1 := by
      apply Prod.ext
      · rfl
      · omega
    simpa only [eP.apply_symm_apply] using hpair
  · intro x y
    exact congrArg Prod.fst (eP.map_add x.1 y.1)

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.punctured_real_relative_homology_integral_cyclic.one_dimensional_case"]
public theorem puncturedRealRelativeHomologyIntegralCyclicOneDimensional
    (d : ℕ) (hd : d = 1) :
    Nonempty (RelativeHomology ℤ (puncturedPair ℝ d) d ≃+ ℤ) := by
  subst d
  let P := puncturedPair ℝ 1
  let hS := relativeChainShortComplex_shortExact ℤ P
  let hRel : (ComplexShape.down ℕ).Rel 1 0 :=
    ComplexShape.down_mk 1 0 (by omega)
  let δ := hS.δ 1 0 hRel
  let hIncl := HomologicalComplex.homologyMap ((chainPairFunctor ℤ).obj P).hom 0
  let hAbs := HomologicalComplex.homologyMap (relativeChainShortComplex ℤ P).g 1
  have hAmbient : CategoryTheory.Limits.IsZero
      (Homology ℤ (TopCat.of (Fin 1 → ℝ)) 1) := by
    let q := (ContractibleSpace.hequiv_unit (Fin 1 → ℝ)).some
    let F : CategoryTheory.Functor (ModuleCat ℤ)
        (CategoryTheory.Functor TopCat (ModuleCat ℤ)) := by
      letI : CategoryTheory.Limits.HasCoproducts.{0} AddCommGrpCat.{0} :=
        ⟨fun _ => AddCommGrpCat.hasColimitsOfShape⟩
      letI : CategoryTheory.Limits.HasCoproducts.{0} (ModuleCat.{0} ℤ) :=
        ⟨fun I => ModuleCat.hasColimitsOfShape ℤ (CategoryTheory.Discrete I)⟩
      exact AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1
    let F := F.obj (ModuleCat.of ℤ ℤ)
    let f : TopCat.of (Fin 1 → ℝ) ⟶ TopCat.of Unit := TopCat.ofHom q.toFun
    let g : TopCat.of Unit ⟶ TopCat.of (Fin 1 → ℝ) := TopCat.ofHom q.invFun
    let φ : F.obj (TopCat.of (Fin 1 → ℝ)) ≅ F.obj (TopCat.of Unit) :=
      CategoryTheory.Iso.mk (F.map f) (F.map g) (by
        rw [← F.map_comp, ← F.map_id]
        exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
          q.left_inv.some (ModuleCat.of ℤ ℤ) 1) (by
        rw [← F.map_comp, ← F.map_id]
        exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
          q.right_inv.some (ModuleCat.of ℤ ℤ) 1)
    exact (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat (R := ℤ)) 1 (ModuleCat.of ℤ ℤ) (TopCat.of Unit) (by decide)).of_iso φ
  let Srange : CategoryTheory.ShortComplex (ModuleCat ℤ) :=
    CategoryTheory.ShortComplex.mk δ hIncl (by exact hS.δ_comp 1 0 hRel)
  have hRangeExact : Srange.Exact := hS.homology_exact₁ 1 0 hRel
  have hRangeElem :=
    (CategoryTheory.ShortComplex.exact_iff_of_hasForget (S := Srange)).mp hRangeExact
  let Sker : CategoryTheory.ShortComplex (ModuleCat ℤ) :=
    CategoryTheory.ShortComplex.mk hAbs δ (by exact hS.comp_δ 1 0 hRel)
  have hKerExact : Sker.Exact := hS.homology_exact₃ 1 0 hRel
  have hKerElem :=
    (CategoryTheory.ShortComplex.exact_iff_of_hasForget (S := Sker)).mp hKerExact
  have hSub : Subsingleton (Homology ℤ (TopCat.of (Fin 1 → ℝ)) 1) :=
    ModuleCat.subsingleton_of_isZero hAmbient
  have hδInj : Function.Injective δ.hom := by
    intro x y hxy
    have hzero : δ.hom (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨a, ha⟩ := hKerElem (x - y) hzero
    have ha0 : a = 0 := hSub.elim a 0
    rw [ha0, map_zero] at ha
    exact sub_eq_zero.mp ha.symm
  let eHom : ((relativeChainShortComplex ℤ P).X₃).homology 1 →+
      LinearMap.ker hIncl.hom := {
    toFun := fun x => ⟨δ.hom x, by
      apply LinearMap.mem_ker.mpr
      change hIncl.hom (δ.hom x) = 0
      exact Srange.zero_apply x⟩
    map_zero' := by apply Subtype.ext; exact map_zero δ.hom
    map_add' := by
      intro x y
      apply Subtype.ext
      exact map_add δ.hom x y
  }
  have eHomInj : Function.Injective eHom := by
    intro x y hxy
    apply hδInj
    exact congrArg Subtype.val hxy
  have eHomSurj : Function.Surjective eHom := by
    intro y
    obtain ⟨x, hx⟩ := hRangeElem y.1 y.2
    refine ⟨x, ?_⟩
    apply Subtype.ext
    exact hx
  let e₁ := AddEquiv.ofBijective eHom ⟨eHomInj, eHomSurj⟩
  obtain ⟨e₂⟩ := puncturedRealH0InclusionKernelIntegralCyclic
  exact ⟨e₁.trans e₂⟩

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.punctured_real_relative_homology_integral_cyclic"]
public theorem puncturedRealRelativeHomologyIntegralCyclic
    (d : ℕ) (hd : 1 ≤ d) :
    Nonempty (RelativeHomology ℤ (puncturedPair ℝ d) d ≃+ ℤ) := by
  by_cases hd₂ : 2 ≤ d
  · let i : Fin d := ⟨0, by omega⟩
    let x : ↥(Metric.sphere (0 : Fin d → ℝ) 1) := ⟨Pi.single i 1, by
      have hi : dist (Pi.single i (1 : ℝ)) (0 : Fin d → ℝ) = 1 := by
        rw [dist_pi_eq_iff (by norm_num : 0 < (1 : ℝ))]
        constructor
        · exact ⟨i, by norm_num [Pi.single_apply, Real.dist_eq]⟩
        · intro j
          by_cases hij : j = i
          · subst j
            norm_num [Pi.single_apply, Real.dist_eq]
          · norm_num [Pi.single_apply, Real.dist_eq, hij]
      change dist (Pi.single i (1 : ℝ)) (0 : Fin d → ℝ) = 1
      exact hi
    ⟩
    have hSpherePunctured : Nonempty
        (Homology ℤ (TopCat.of (Metric.sphere (0 : Fin d → ℝ) 1)) (d - 1) ≅
          Homology ℤ (puncturedPair ℝ d).snd (d - 1)) :=
      HodgeAtoms.integralPuncturedHomology_iso_unitSphere d (d - 1) (by omega)
    obtain ⟨e₁⟩ := puncturedPairSphereRelativeComparison d hd₂ x hSpherePunctured
    obtain ⟨hCube⟩ := HodgeAtoms.cubeBoundaryHomeomorphicToEuclideanUnitSphere d
    have hEuclidean : Nonempty
        (Homology ℤ (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (d - 1) ≅ ↧ℤ) := by
      simpa [show d - 1 + 1 = d by omega] using
        (HodgeAtoms.euclideanUnitSphereHomology_isomorphic d (d - 1) hd₂)
    obtain ⟨e₂⟩ := sphereRelativeHomologyIntegralCyclic d hd₂ x ⟨hCube⟩ hEuclidean
    exact ⟨e₁.trans e₂⟩
  · have hd₁ : d = 1 := by omega
    exact puncturedRealRelativeHomologyIntegralCyclicOneDimensional d hd₁

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.standard_local_class_is_primitive"]
public theorem standardLocalClassIsPrimitive
    (d : ℕ) (hd : 1 ≤ d)
    (e : RelativeHomology ℤ (puncturedPair ℝ d) d ≃+ ℤ) :
    e (standardLocalClass ℤ d) = 1 ∨ e (standardLocalClass ℤ d) = -1 := by
  let B : Set (Convexity.StdSimplex ℝ (Fin (d + 1))) := {t | ∃ i : Fin (d + 1), t i = 0}
  let P : TopPair := TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1)))) B
  let σ : (TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1))))).obj
      (Opposite.op (SimplexCategory.mk d)) :=
    ((TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1)))).toSSetObjEquiv
      (Opposite.op (SimplexCategory.mk d))).symm (ContinuousMap.id _)
  obtain ⟨c, hc, hbij_c⟩ := HodgeAtoms.identitySimplexIntegralGenerator d hd B rfl
  let f : P ⟶ puncturedPair ℝ d :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨standardAffineSimplex d, continuous_standardAffineSimplex d⟩)
      (fun t ⟨i, hi⟩ => by
        simpa using standardAffineSimplex_ne_zero_of_coord_zero d t i hi)
  have hσ : (TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1)))).toSSetObjEquiv
      (Opposite.op (SimplexCategory.mk d)) σ = ContinuousMap.id _ :=
    Equiv.apply_symm_apply _ _
  obtain ⟨hbij_f, hf_val⟩ :=
    HodgeAtoms.affineSimplexLocalComparison d hd B rfl σ hσ c hc f (fun _ => rfl)
  let g : ℤ → ℤ := fun k =>
    e (relativeHomologyMap ℤ d f ((c ≫ ((relativeChainFunctor ℤ).obj P).homologyπ d).hom k))
  have hg_bij : Function.Bijective g := e.bijective.comp (hbij_f.comp hbij_c)
  obtain ⟨k, hk⟩ := hg_bij.2 1
  have hmul : e (standardLocalClass ℤ d) * k = 1 := by
    have hk' : k • e (standardLocalClass ℤ d) = 1 := by
      calc
        k • e (standardLocalClass ℤ d)
            = e (k • standardLocalClass ℤ d) := (map_zsmul e k _).symm
        _ = e (k • relativeHomologyMap ℤ d f
              ((c ≫ ((relativeChainFunctor ℤ).obj P).homologyπ d).hom 1)) := by
            rw [hf_val]
        _ = e (relativeHomologyMap ℤ d f
              (k • ((c ≫ ((relativeChainFunctor ℤ).obj P).homologyπ d).hom 1))) :=
            congrArg e (map_zsmul (relativeHomologyMap ℤ d f) k _).symm
        _ = e (relativeHomologyMap ℤ d f
              ((c ≫ ((relativeChainFunctor ℤ).obj P).homologyπ d).hom (k • (1 : ℤ)))) :=
            congrArg (fun x => e (relativeHomologyMap ℤ d f x))
              (map_zsmul (c ≫ ((relativeChainFunctor ℤ).obj P).homologyπ d).hom k 1).symm
        _ = g k := by simp [g]
        _ = 1 := hk
    rw [zsmul_eq_mul, mul_comm] at hk'
    exact hk'
  exact Int.eq_one_or_neg_one_of_mul_eq_one hmul

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence"]
public theorem standard_local_class_integral_generator_normalized_equiv
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ e : ℤ ≃+ RelativeHomology ℤ (puncturedPair ℝ d) d,
      e 1 = standardLocalClass ℤ d := by
  obtain ⟨e⟩ := puncturedRealRelativeHomologyIntegralCyclic d hd
  rcases standardLocalClassIsPrimitive d hd e with he | he
  · refine ⟨e.symm, ?_⟩
    apply e.injective
    simpa using he.symm
  · have hclass : standardLocalClass ℤ d = e.symm (-1) := by
      apply e.injective
      simpa using he
    let e' : ℤ ≃+ RelativeHomology ℤ (puncturedPair ℝ d) d := {
      toFun := fun z => e.symm (-z)
      invFun := fun x => -(e x)
      left_inv := by intro z; simp
      right_inv := by intro x; simp
      map_add' := by
        intro a b
        rw [neg_add, map_add]
    }
    refine ⟨e', ?_⟩
    simpa [e'] using hclass.symm

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator"]
public theorem standard_local_class_integral_generator (d : ℕ) (hd : 1 ≤ d) :
    Function.Bijective (fun k : ℤ =>
      k • (standardLocalClass ℤ d : RelativeHomology ℤ (puncturedPair ℝ d) d)) := by
  obtain ⟨e, he⟩ := standard_local_class_integral_generator_normalized_equiv d hd
  have hfun :
      (fun k : ℤ =>
        k • (standardLocalClass ℤ d : RelativeHomology ℤ (puncturedPair ℝ d) d)) = e := by
    funext k
    calc
      k • (standardLocalClass ℤ d : RelativeHomology ℤ (puncturedPair ℝ d) d) = k • e 1 := by
        rw [he]
      _ = e (k • (1 : ℤ)) := (map_zsmul e k 1).symm
      _ = e k := by simp
  exact hfun ▸ e.bijective
