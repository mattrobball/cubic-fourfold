module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.chain_sum_homology_bijective
public import TauCeti.AlgebraicTopology.Cohomology.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison.kronecker_comparison.rational_chain_model.boundary_transport
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.complex_points_partition_public.projectiveComplexPoints
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.complex_points_partition_public.projectiveComplexPoints.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open HodgeAtoms.Nodes
open scoped DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace HodgeAtoms.ComponentSplitting




/-- For a smooth closed subscheme of `ℙⁿ_ℂ` and a specified enumeration of its
connected components, the components are smooth connected projective varieties
of finite complex dimension, their complex points form a clopen partition, and
the canonical inclusion maps induce the stated homology and cohomology
isomorphisms in every integer degree. Negative-degree groups are zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting"]
theorem component_splitting (n : ℕ) (X : Scheme.{0})
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))
    [IsClosedImmersion i]
    [Smooth (i ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0))))] :
    letI : TopologicalSpace (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
      TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
    ∀ (r : ℕ) (C : Fin r → Set X) (hC : ∀ a, IsClopen (C a)),
      Function.Injective C →
      (∀ a, ∃ x : X, C a = connectedComponent x) →
      (∀ x : X, ∃ a, C a = connectedComponent x) →
      (∀ a, (C a).Nonempty) ∧
      Pairwise (fun a b => Disjoint (C a) (C b)) ∧
      (⋃ a, C a) = univ ∧
      (r = 0 ↔ IsEmpty X) ∧
      (∀ a,
        IsClosedImmersion (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i) ∧
        Smooth (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i ≫
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)))) ∧
        IsIntegral (Scheme.Opens.toScheme (⟨C a, (hC a).isOpen⟩ : X.Opens)) ∧
        _root_.IsConnected (C a) ∧
        ∃ m : ℕ,
          topologicalKrullDim (Scheme.Opens.toScheme (⟨C a, (hC a).isOpen⟩ : X.Opens)) =
            (m : WithBot ℕ∞)) ∧
      Pairwise (fun a b => Disjoint
        (projectiveComplexPoints n (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i))
        (projectiveComplexPoints n (Scheme.Opens.ι ⟨C b, (hC b).isOpen⟩ ≫ i))) ∧
      (⋃ a, projectiveComplexPoints n (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i)) =
        projectiveComplexPoints n i ∧
      (∀ a, IsClopen ((Subtype.val : ↑(projectiveComplexPoints n i) → _) ⁻¹'
        (projectiveComplexPoints n (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i)))) ∧
      (∀ a, ∃ h :
        projectiveComplexPoints n (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i) ⊆
          projectiveComplexPoints n i,
        Topology.IsEmbedding (inclusion h)) ∧
      (∀ j : ℤ, match j with
      | .ofNat k =>
        let XC := projectiveComplexPoints n i
        let Xa (a : Fin r) :=
          projectiveComplexPoints n (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i)
        ∀ hsub : ∀ a, Xa a ⊆ XC,
        Function.Bijective
          (DirectSum.toModule ℚ (Fin r)
            (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) k).obj
              (ModuleCat.of ℚ (ULift ℚ))).obj (TopCat.of (↥XC)))
            (fun a => (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) k).obj
              (ModuleCat.of ℚ (ULift ℚ))).map (TopCat.ofHom
                (⟨fun p => ⟨p.val, hsub a p.property⟩,
                  Continuous.subtype_mk continuous_subtype_val _⟩ :
                  C(↥(Xa a), ↥XC)))).hom))
      | .negSucc _ =>
        Function.Bijective
          (DirectSum.toModule ℚ (Fin r) ↥(⊥ : Submodule ℚ ℚ)
            (fun _ => (0 : ↥(⊥ : Submodule ℚ ℚ) →ₗ[ℚ] ↥(⊥ : Submodule ℚ ℚ))))) ∧
      (∀ j : ℤ, match j with
      | .ofNat q =>
        let XC := projectiveComplexPoints n i
        let Xa (a : Fin r) :=
          projectiveComplexPoints n (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i)
        ∀ hsub : ∀ a, Xa a ⊆ XC,
        Function.Bijective
          (LinearMap.pi fun a =>
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
              (ModuleCat.of ℚ ℚ) q).map (TopCat.ofHom
                (⟨fun p => ⟨p.val, hsub a p.property⟩,
                  Continuous.subtype_mk continuous_subtype_val _⟩ :
                  C(↥(Xa a), ↥XC))).op).hom)
      | .negSucc _ =>
        Function.Bijective
          (LinearMap.pi (ι := Fin r) fun _ =>
            (0 : ↥(⊥ : Submodule ℚ ℚ) →ₗ[ℚ] ↥(⊥ : Submodule ℚ ℚ)))) := by
  classical
  classical
  intro r C hC hinj hcomp hsurj
  let _euclidean : TopologicalSpace (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
  have hne : ∀ a, (C a).Nonempty := by
    intro a
    obtain ⟨x, hx⟩ := hcomp a
    rw [hx]
    exact connectedComponent_nonempty
  have hdisj : Pairwise (fun a b => Disjoint (C a) (C b)) := by
    intro a b hab
    obtain ⟨x, hx⟩ := hcomp a
    obtain ⟨y, hy⟩ := hcomp b
    have hneq : connectedComponent x ≠ connectedComponent y := by
      intro hxy
      apply hab
      apply hinj
      calc
        C a = connectedComponent x := hx
        _ = connectedComponent y := hxy
        _ = C b := hy.symm
    rw [hx, hy]
    exact connectedComponent_disjoint hneq
  have hcover : (⋃ a, C a) = univ := by
    ext x
    constructor
    · intro _
      exact mem_univ _
    · intro _
      obtain ⟨a, ha⟩ := hsurj x
      exact Set.mem_iUnion.2 ⟨a, by rw [ha]; exact mem_connectedComponent⟩
  have hempty : (r = 0 ↔ IsEmpty X) := by
    constructor
    · intro hr
      refine ⟨fun x => ?_⟩
      obtain ⟨a, ha⟩ := hsurj x
      exact Fin.elim0 (hr ▸ a)
    · intro hX
      by_contra hr
      have hpos : 0 < r := Nat.pos_of_ne_zero hr
      obtain ⟨x, hx⟩ := hne ⟨0, hpos⟩
      exact hX.false x
  have hii : ∀ a,
      IsClosedImmersion (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i) ∧
      Smooth (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i ≫
        Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)))) ∧
      IsIntegral (Scheme.Opens.toScheme (⟨C a, (hC a).isOpen⟩ : X.Opens)) ∧
      ∃ m : ℕ,
        topologicalKrullDim (Scheme.Opens.toScheme (⟨C a, (hC a).isOpen⟩ : X.Opens)) =
          (m : WithBot ℕ∞) := by
    intro a
    have hUc : _root_.IsConnected (C a) := by
      obtain ⟨x, hx⟩ := hcomp a
      rw [hx]
      exact isConnected_connectedComponent
    have hV : ((⟨C a, (hC a).isOpen⟩ : X.Opens) : Set X) = C a := rfl
    exact component_smooth_integral n X i (C a) (hC a) hUc ⟨C a, (hC a).isOpen⟩ hV
  obtain ⟨hClosedPts, hPartition⟩ := complex_points_partition n
  have hpart := hPartition X i r C hC hdisj hcover
  have hZdisj := hpart.1
  have hZcover := hpart.2
  have hZa_closed : ∀ a, IsClosed
      (projectiveComplexPoints n (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i)) := by
    intro a
    exact @hClosedPts (Scheme.Opens.toScheme (⟨C a, (hC a).isOpen⟩ : X.Opens))
      (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i) (hii a).1
  have hZclopen : ∀ a, IsClopen ((Subtype.val : ↑(projectiveComplexPoints n i) → _) ⁻¹'
      projectiveComplexPoints n (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i)) := by
    intro a
    refine ⟨(hZa_closed a).preimage continuous_subtype_val, ?_⟩
    rw [← isClosed_compl_iff]
    have hcompl :
        ((Subtype.val : ↑(projectiveComplexPoints n i) → _) ⁻¹'
          projectiveComplexPoints n (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i))ᶜ =
        ⋃ b : {b : Fin r // b ≠ a},
          (Subtype.val : ↑(projectiveComplexPoints n i) → _) ⁻¹'
            projectiveComplexPoints n (Scheme.Opens.ι ⟨C b.1, (hC b.1).isOpen⟩ ≫ i) := by
      ext x
      constructor
      · intro hx
        rw [Set.mem_compl_iff] at hx
        have hxZ : (x : Projectivization ℂ (Fin (n + 1) → ℂ)) ∈ projectiveComplexPoints n i := x.2
        obtain ⟨b, hb⟩ := Set.mem_iUnion.1 ((Set.ext_iff.mp hpart.2 (x : _)).2 hxZ)
        have hba : b ≠ a := by
          intro hba
          apply hx
          subst hba
          exact hb
        exact Set.mem_iUnion.2 ⟨⟨b, hba⟩, hb⟩
      · intro hx
        rw [Set.mem_compl_iff]
        intro ha
        obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hx
        exact Set.disjoint_left.mp (hpart.1 (Ne.symm b.2)) ha hb
    rw [hcompl]
    exact isClosed_iUnion_of_finite fun b =>
      (hZa_closed b.1).preimage continuous_subtype_val
  have hZemb : ∀ a, ∃ h :
      projectiveComplexPoints n (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i) ⊆
        projectiveComplexPoints n i,
      Topology.IsEmbedding (inclusion h) := by
    intro a
    have hsub :
        projectiveComplexPoints n (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i) ⊆
          projectiveComplexPoints n i := by
      intro p hp
      exact (Set.ext_iff.mp hpart.2 p).1 (Set.mem_iUnion_of_mem a hp)
    exact ⟨hsub, Topology.IsEmbedding.inclusion hsub⟩
  let XC := projectiveComplexPoints n i
  let Xa (a : Fin r) :=
    projectiveComplexPoints n (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i)
  have hsplit : ∀ hsub : ∀ a, Xa a ⊆ XC,
    ∃ J : ∀ m : ℕ,
        (∀ a : Fin r, C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥(Xa a)) →₀ ℚ) ≃ₗ[ℚ]
          (C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥XC) →₀ ℚ),
    (∀ m a c, J m (Pi.single a c) =
      Finsupp.lmapDomain ℚ ℚ (fun σ =>
        (⟨fun p => ⟨p.val, hsub a p.property⟩,
          Continuous.subtype_mk continuous_subtype_val _⟩ : C(↥(Xa a), ↥XC)).comp σ) c) ∧
    (∀ m (x : ∀ a : Fin r, (C(Convexity.StdSimplex ℝ (Fin (m + 1 + 1)), ↥(Xa a)) →₀ ℚ)),
      degreewiseFinsupp (TopCat.of ↥XC) m
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ (ULift ℚ))).obj (TopCat.of ↥XC)).d (m + 1) m
          ((degreewiseFinsupp (TopCat.of ↥XC) (m + 1)).symm (J (m + 1) x))) =
      J m (fun a => degreewiseFinsupp (TopCat.of ↥(Xa a)) m
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ (ULift ℚ))).obj (TopCat.of ↥(Xa a))).d (m + 1) m
          ((degreewiseFinsupp (TopCat.of ↥(Xa a)) (m + 1)).symm (x a))))) := by
    intro hsub
    let U (a : Fin r) : Set (↥XC) := (Subtype.val : ↥XC → _) ⁻¹' Xa a
    have hU : ∀ a, IsClopen (U a) := hZclopen
    have hUdisj : Pairwise fun a b => Disjoint (U a) (U b) := by
      intro a b hab
      exact (hZdisj hab).preimage (Subtype.val : ↥XC → _)
    have hUcover : ⋃ a, U a = univ := by
      ext x
      constructor
      · intro; exact mem_univ _
      · intro
        have hx : x.val ∈ projectiveComplexPoints n i := x.property
        rw [← hZcover] at hx
        obtain ⟨a, ha⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨a, ha⟩
    have uniquePiece (m : ℕ) (σ : C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥XC)) :
        ∃! a : Fin r, range (σ : Convexity.StdSimplex ℝ (Fin (m + 1)) → ↥XC) ⊆ U a := by
      have him : IsConnected (range (σ : Convexity.StdSimplex ℝ (Fin (m + 1)) → ↥XC)) :=
        isConnected_range σ.continuous
      obtain ⟨x0, hx0⟩ := him.nonempty
      obtain ⟨a, ha⟩ := mem_iUnion.1 (by rw [hUcover]; exact mem_univ x0)
      have hsub' := him.isPreconnected.subset_isClopen (hU a) ⟨x0, hx0, ha⟩
      refine ⟨a, hsub', fun b hb => ?_⟩
      by_contra hba
      exact Set.disjoint_left.mp (hUdisj (Ne.symm hba)) (hsub' hx0) (hb hx0)
    let incl (a : Fin r) : C(↥(Xa a), ↥XC) :=
      ⟨fun p => ⟨p.val, hsub a p.property⟩, Continuous.subtype_mk continuous_subtype_val _⟩
    let restrictSimplex (m : ℕ) (σ : C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥XC)) (a : Fin r)
        (h : range (σ : Convexity.StdSimplex ℝ (Fin (m + 1)) → ↥XC) ⊆ U a) :
        C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥(Xa a)) :=
      ⟨fun t => ⟨(σ t).val, h (mem_range_self t)⟩,
        Continuous.subtype_mk (continuous_subtype_val.comp σ.continuous) _⟩
    let e (m : ℕ) : ((a : Fin r) × C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥(Xa a))) ≃ C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥XC) :=
      { toFun := fun p => (incl p.1).comp p.2
        invFun := fun σ =>
          let h := uniquePiece m σ
          ⟨h.exists.choose, restrictSimplex m σ h.exists.choose h.exists.choose_spec⟩
        left_inv := by
          rintro ⟨a, σ⟩
          have hrange : range (((incl a).comp σ : Convexity.StdSimplex ℝ (Fin (m + 1)) → ↥XC)) ⊆ U a := by
            rintro x ⟨t, rfl⟩
            exact (σ t).property
          have hu := uniquePiece m ((incl a).comp σ)
          have ha : hu.exists.choose = a := ExistsUnique.unique hu hu.exists.choose_spec hrange
          have hσ : restrictSimplex m ((incl a).comp σ) a hrange = σ :=
            ContinuousMap.ext fun t => Subtype.ext rfl
          refine Sigma.ext ha ?_
          exact Eq.rec (motive := fun (b : Fin r) (h : a = b) =>
              HEq (restrictSimplex m ((incl a).comp σ) b (h ▸ hrange)) σ)
            (heq_of_eq hσ) ha.symm
        right_inv := fun σ => ContinuousMap.ext fun t => Subtype.ext rfl }
    let J (m : ℕ) :=
      (DirectSum.linearEquivFunOnFintype ℚ (Fin r)
          (fun a => (C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥(Xa a)) →₀ ℚ))).symm ≪≫ₗ
        (sigmaFinsuppLequivDFinsupp (R := ℚ) (N := ℚ)
          (η := fun a : Fin r => C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥(Xa a)))).symm ≪≫ₗ
        Finsupp.mapDomain.linearEquiv ℚ ℚ (e m)
    have single (m : ℕ) (a : Fin r) (σ : C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥(Xa a))) (q : ℚ) :
        J m (Pi.single a (Finsupp.single σ q)) = Finsupp.single ((incl a).comp σ) q := by
      unfold J
      simp only [LinearEquiv.trans_apply]
      rw [DirectSum.linearEquivFunOnFintype_symm_single]
      have hs :
          (sigmaFinsuppLequivDFinsupp (R := ℚ) (N := ℚ)
            (η := fun b : Fin r => C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥(Xa b)))).symm
            (DirectSum.lof ℚ (Fin r) (fun b => (C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥(Xa b)) →₀ ℚ)) a
              (Finsupp.single σ q)) =
          Finsupp.single (⟨a, σ⟩ : (b : Fin r) × C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥(Xa b))) q := by
        apply (sigmaFinsuppLequivDFinsupp (R := ℚ) (N := ℚ)
          (η := fun b : Fin r => C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥(Xa b)))).injective
        rw [LinearEquiv.apply_symm_apply]
        exact (sigmaFinsuppEquivDFinsupp_single (N := ℚ)
          (⟨a, σ⟩ : (b : Fin r) × C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥(Xa b))) q).symm
      rw [hs]
      simp [Finsupp.mapDomain.coe_linearEquiv, Finsupp.mapDomain_single, e]
    have Jsingle (m : ℕ) (a : Fin r) (c : (C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥(Xa a)) →₀ ℚ)) :
        J m (Pi.single a c) = Finsupp.lmapDomain ℚ ℚ (fun σ => (incl a).comp σ) c := by
      refine Finsupp.induction c ?zero ?step
      · simp
      · intro σ q d _ _ ih
        rw [Pi.single_add, map_add, single, ih, map_add]
        simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    have Japply (m : ℕ) (x : ∀ a : Fin r, (C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥(Xa a)) →₀ ℚ)) :
        J m x = ∑ a : Fin r, Finsupp.lmapDomain ℚ ℚ (fun σ => (incl a).comp σ) (x a) := by
      rw [← LinearMap.sum_single_apply
        (φ := fun a : Fin r => (C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥(Xa a)) →₀ ℚ)) x]
      simp only [map_sum, Jsingle]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [congrFun (LinearMap.sum_single_apply
        (φ := fun b : Fin r => (C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥(Xa b)) →₀ ℚ)) x) a]
    refine ⟨J, Jsingle, ?_⟩
    intro m x
    rw [Japply, map_sum, map_sum, map_sum, Japply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(degreewiseFinsupp_boundary (↥XC) m).2, (degreewiseFinsupp_boundary (↥(Xa a)) m).2]
    induction x a using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd =>
      simp only [map_add, Finsupp.lmapDomain_apply] at *
      simp_all [Finset.sum_add_distrib, mul_add, Finsupp.sum_add_index', Finsupp.mapDomain_add]
    | single σ q =>
      simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.sum_single_index,
        ContinuousMap.comp_assoc]
  refine ⟨hne, hdisj, hcover, hempty, ?_, hpart.1, hpart.2, hZclopen, hZemb, ?_, ?_⟩
  · intro a
    have hconn : _root_.IsConnected (C a) := by
      obtain ⟨x, hx⟩ := hcomp a
      rw [hx]
      exact isConnected_connectedComponent
    exact ⟨(hii a).1, (hii a).2.1, (hii a).2.2.1, hconn, (hii a).2.2.2⟩
  · intro j
    cases j with
    | ofNat k =>
      intro hsub
      obtain ⟨J, hs, hd⟩ := hsplit hsub
      exact chain_sum_homology_bijective n X i r C hC hinj hcomp hsurj hsub J hs hd k
    | negSucc k =>
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
  · intro j
    cases j with
    | ofNat q =>
      intro hsub
      obtain ⟨J, hs, hd⟩ := hsplit hsub
      exact betti_restriction_product n X i r C hC hinj hcomp hsurj hsub q
        (cohomology_iso_of_chain_sum_equiv n X i r C hC hinj hcomp hsurj hsub J hs hd q)
    | negSucc k =>
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, Subsingleton.elim _ _⟩⟩

end HodgeAtoms.ComponentSplitting
