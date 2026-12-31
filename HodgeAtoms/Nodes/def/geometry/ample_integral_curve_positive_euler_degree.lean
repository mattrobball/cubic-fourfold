module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.ample_pullback_closed_immersion
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings.ample_restriction_positive_euler_degree.torsion_class_not_ample
public import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree


@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- The restriction of an ample invertible sheaf on a smooth projective complex variety to an
embedded curve (`AlgebraicGeometry.Scheme.IsCurveOver`: integral, proper, of dimension one)
has strictly positive Euler-characteristic degree. The curve,
embedding, variety, and line bundle are the native project objects used by the one-cycle pairing. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_rings.ample_restriction_positive_euler_degree"]
theorem eulerDegree_pos_of_isAmple_restrict_integralProjectiveCurve
    (V : SmoothProjectiveComplexVariety)
    (C : AlgebraicGeometry.Scheme.{0}) [C.Over (AlgebraicGeometry.Spec (.of ℂ))] [C.IsCurveOver ℂ]
    (i : C ⟶ V.scheme)
    (hi : IsClosedImmersion i)
    (hbase : i ≫ V.structureMap = (C ↘ AlgebraicGeometry.Spec (.of ℂ)))
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme)
    (hL : IsAmple V.scheme L) :
    0 < ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L).eulerDegree ℂ := by
  have hample : IsAmple C ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L) :=
    amplePullbackClosedImmersion i L hL
  set M := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L with hMdef
  obtain ⟨x⟩ : Nonempty C := inferInstance
  obtain ⟨n, hn, J, hJ, t, htx, -⟩ := hample.exists_isAffineOpen_nonvanishingLocus x
  have ht : t ≠ 0 := by
    intro h
    rw [h, Scheme.Modules.nonvanishingLocus_zero] at htx
    simp at htx
  have hnonneg : 0 ≤ J.eulerDegree ℂ := by
    have hs : (J.obj.sectionsEquivTop.symm t).val (Opposite.op ⊤) ≠ 0 := by
      have h1 := Scheme.Modules.sectionsEquivTop_apply (M := J.obj) (J.obj.sectionsEquivTop.symm t)
      rw [Equiv.apply_symm_apply] at h1
      rw [← h1]
      exact ht
    have h := «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg»
      C (AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) ℂ)
      J.obj (J.obj.sectionsEquivTop.symm t) hs 2 le_rfl
    rwa [TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_sub_unit]
  haveI := AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_trivial_of_isCurveOver
    (X := C) (k := ℂ) 0
  haveI := AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_trivial_of_isCurveOver
    (X := C) (k := ℂ) 1
  haveI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (C ↘ Spec (.of ℂ)) :=
    ⟨fun y ↦ by
      have h := (Scheme.Hom.fiberHomeo (C ↘ Spec (.of ℂ)) y).isHomeomorph.topologicalKrullDim_eq
      rw [h]
      exact le_trans (Topology.IsInducing.topologicalKrullDim_le Topology.IsInducing.subtypeVal)
        (AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) ℂ).le⟩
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
  exact not_isAmple_of_pow_eq_one C (TauCeti.AlgebraicGeometry.LineBundleClass.mk M) n hn hample hpow1

end HodgeAtoms
