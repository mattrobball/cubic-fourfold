module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.ample_pullback_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings.ample_restriction_positive_euler_degree.torsion_class_not_ample
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import HodgeConjecture.Mathlib.Topology.KrullDimension
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Basic.Complex.Basic

@[expose] public section

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.positive_degree.curve_degree"]
theorem positiveDegreeCurveDegree :
    (∀ (C : Scheme.{0}) (L : C.Modules)
        (hC : IsIntegral C)
        (hcurve : Order.krullDim (C : Type) = (1 : WithBot ℕ∞))
        (n : ℕ)
        (j : C ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))
        (f : C ⟶ Spec (.of ℂ)),
      letI : C.Over (Spec (.of ℂ)) := ⟨f⟩
      IsClosedImmersion j →
      f = j ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0))) →
      Nonempty (L ≅ (Scheme.Modules.pullback j).obj
        (Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) 1)) →
      TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf) L →
      (1 : ℤ) ≤
        ((Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology L 0) : ℤ) -
          (Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology L 1) : ℤ)) -
        ((letI := Scheme.Modules.cohomologyBaseModule ℂ C
            (SheafOfModules.unit C.ringCatSheaf) 0
          Module.finrank ℂ
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (SheafOfModules.unit C.ringCatSheaf) 0) : ℤ) -
          (letI := Scheme.Modules.cohomologyBaseModule ℂ C
            (SheafOfModules.unit C.ringCatSheaf) 1
          Module.finrank ℂ
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (SheafOfModules.unit C.ringCatSheaf) 1) : ℤ))) := by
  intro C L hC hcurve n j f
  letI : C.Over (Spec (.of ℂ)) := ⟨f⟩
  intro hj hf hne hInv
  have hcover : ⨆ i : Fin (n + 1), Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i) = ⊤ := by
    apply Proj.iSup_basicOpen_eq_top
    intro p hp
    have h0 : GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) 0 p = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff _ _).mp hp
    have hc : p.coeff 0 = 0 := by
      have hcc := congrArg (fun q : MvPolynomial _ _ => q.coeff 0) h0
      rw [GradedRing.proj_apply] at hcc
      erw [MvPolynomial.decomposition.decompose'_apply,
        MvPolynomial.coeff_homogeneousComponent] at hcc
      simpa using hcc
    rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (MvPolynomial.mem_support_iff.mp hm) hc
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
    exact ⟨i, Set.mem_univ _, hi⟩
  have h1mem : ∀ i : Fin (n + 1), MvPolynomial.X i ∈
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 1 :=
    fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
      (MvPolynomial.isHomogeneous_X ℂ i)
  haveI : CompactSpace (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)) := by
    apply isCompact_univ_iff.mp
    have hunion : (Set.univ : Set (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)))
        = ⋃ i, ((Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
            (MvPolynomial.X i) : (Proj _).Opens) : Set _) := by
      ext x
      constructor
      · intro _
        have hx : x ∈ (⊤ : (Proj _).Opens) := TopologicalSpace.Opens.mem_top x
        rw [← hcover] at hx
        obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
        exact Set.mem_iUnion.mpr ⟨i, hi⟩
      · intro _
        exact Set.mem_univ x
    rw [hunion]
    exact isCompact_iUnion (fun i =>
      (Proj.isAffineOpen_basicOpen _ _ (h1mem i) one_pos).isCompact)
  let OP1 : TauCeti.AlgebraicGeometry.InvertibleSheaf
      (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)) :=
    ⟨Proj.twistingSheaf _ 1,
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top (fun i => MvPolynomial.X i) h1mem hcover 1⟩
  have hAmpl : HodgeAtoms.IsAmple _ OP1 :=
    Proj.isAmple_twistingSheaf (fun i => MvPolynomial.X i) h1mem hcover (by norm_num)
  haveI : IsClosedImmersion j := hj
  have hAmplC : HodgeAtoms.IsAmple C
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj OP1) :=
    HodgeAtoms.amplePullbackClosedImmersion j OP1 hAmpl
  haveI := hC
  have hcurveTop : topologicalKrullDim C = 1 := by
    rw [topologicalKrullDim_eq_krullDim]
    exact hcurve
  haveI : Algebra.IsIntegral ℂ
      ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0) :=
    Algebra.IsIntegral.of_finite ℂ _
  have hProperC : IsProper (C ↘ Spec (.of ℂ)) := by
    have hclosed : IsProper j := (Iff.mp (IsClosedImmersion.iff_isProper_and_mono j) hj).1
    have hproj : IsProper (Proj.toSpecCoeff
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)) := inferInstance
    haveI := hclosed
    haveI := hproj
    have hcomp : IsProper (j ≫ Proj.toSpecCoeff
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)) := inferInstance
    rw [Proj.toSpecCoeff_def] at hcomp
    show IsProper f
    rw [hf]
    exact hcomp
  haveI : C.IsCurveOver ℂ := { toIsIntegral := hC, toIsProper := hProperC, topologicalKrullDim_eq_one := hcurveTop }
  haveI := AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_trivial_of_isCurveOver
    (X := C) (k := ℂ) 0
  haveI := AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_trivial_of_isCurveOver
    (X := C) (k := ℂ) 1
  set M := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj OP1 with hMdef
  have hDegPos : 0 < M.eulerDegree ℂ := by
    obtain ⟨x⟩ : Nonempty C := inferInstance
    obtain ⟨n, hn, J, hJ, t, htx, -⟩ := hAmplC.exists_isAffineOpen_nonvanishingLocus x
    have ht : t ≠ 0 := by
      intro h
      rw [h, Scheme.Modules.nonvanishingLocus_zero] at htx
      simp at htx
    haveI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (C ↘ Spec (.of ℂ)) :=
      ⟨fun y ↦ by
        have h := (Scheme.Hom.fiberHomeo (C ↘ Spec (.of ℂ)) y).isHomeomorph.topologicalKrullDim_eq
        rw [h]
        exact le_trans (Topology.IsInducing.topologicalKrullDim_le Topology.IsInducing.subtypeVal)
          (AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) ℂ).le⟩
    have hnonneg : 0 ≤ J.eulerDegree ℂ :=
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_nonneg_of_ne_zero ℂ J t ht
    have hz : ∀ m : ℕ, TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.LineBundleClass.mk M) ^ m)
        = (m : ℤ) * TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk M) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mul_of_isIntegral, ih]
        push_cast
        ring
    have hJdeg : J.eulerDegree ℂ = (n : ℤ) * M.eulerDegree ℂ := by
      calc J.eulerDegree ℂ
          = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk J) :=
            (TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk ℂ J).symm
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
              ((TauCeti.AlgebraicGeometry.LineBundleClass.mk M) ^ n) := by rw [hJ]
        _ = (n : ℤ) * TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk M) := hz n
        _ = (n : ℤ) * M.eulerDegree ℂ :=
            congrArg ((n : ℤ) * ·)
              (TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk ℂ M)
    have hge : 0 ≤ M.eulerDegree ℂ := by
      have hn' : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
      rw [hJdeg] at hnonneg
      nlinarith [hnonneg, hn']
    by_contra hM0
    have hMeq : M.eulerDegree ℂ = 0 := le_antisymm (le_of_not_gt hM0) hge
    have hJ0 : J.eulerDegree ℂ = 0 := by rw [hJdeg, hMeq, mul_zero]
    have htriv : TauCeti.AlgebraicGeometry.LineBundleClass.mk J = 1 :=
      (J.eulerDegree_eq_zero_iff_of_ne_zero ℂ t ht).mp hJ0
    have hpow1 : (TauCeti.AlgebraicGeometry.LineBundleClass.mk M) ^ n = 1 := by
      rw [← hJ, htriv]
    exact not_isAmple_of_pow_eq_one C (TauCeti.AlgebraicGeometry.LineBundleClass.mk M) n hn
      hAmplC hpow1
  let LL : TauCeti.AlgebraicGeometry.InvertibleSheaf C := ⟨L, hInv⟩
  have hEq : LL.eulerDegree ℂ = M.eulerDegree ℂ :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_congr ℂ hne.some
  have hFin := TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_sub_unit ℂ LL
  simp only [Scheme.Modules.eulerCharBelow_two] at hFin
  rw [hEq] at hFin
  have hone : (1 : ℤ) ≤ M.eulerDegree ℂ := by omega
  letI := Scheme.Modules.cohomologyBaseModule ℂ C (SheafOfModules.unit C.ringCatSheaf) 0
  letI := Scheme.Modules.cohomologyBaseModule ℂ C (SheafOfModules.unit C.ringCatSheaf) 1
  rw [hFin] at hone
  have hunit : Scheme.Modules.eulerCharBelow ℂ C (SheafOfModules.unit C.ringCatSheaf) 2 =
      ((Module.finrank ℂ
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            (SheafOfModules.unit C.ringCatSheaf) 0) : ℤ) -
        (Module.finrank ℂ
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            (SheafOfModules.unit C.ringCatSheaf) 1) : ℤ)) :=
    Scheme.Modules.eulerCharBelow_two ℂ _
  rw [hunit] at hone
  exact hone

end HodgeAtoms
