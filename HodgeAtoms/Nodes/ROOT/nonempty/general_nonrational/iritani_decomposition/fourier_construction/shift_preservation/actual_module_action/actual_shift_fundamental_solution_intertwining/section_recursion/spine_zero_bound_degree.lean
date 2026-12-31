module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.relative_quotient

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Opposite

namespace HodgeAtoms

/-- A nonzero section of a line bundle on a proper integral complex curve that
vanishes at a point has positive Euler degree: the zero scheme is nonempty. -/
theorem twoMarkedSpine_degree_pos_of_vanishes {X : Scheme} [X.Over (Spec (.of ℂ))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of ℂ))]
    [RelativeDimensionLE 1 (X ↘ Spec (.of ℂ))]
    [FiniteDimensional ℂ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0)]
    [FiniteDimensional ℂ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) (ξ : X)
    (hξ : ξ ∉ L.obj.nonvanishingLocus s) : 1 ≤ L.eulerDegree ℂ := by
  have hI := L.isEffectiveCartier_zeroIdealSheaf hs
  have hclass := L.mk_toInvertibleSheaf_zeroIdealSheaf hs
  have hfin := hI.isFinite_subschemeι_comp (f := X ↘ Spec (.of ℂ))
  have hdegree := hI.eulerDegree_inv_mk_toInvertibleSheaf ℂ (L.zeroIdealSheaf s) default
  rw [hclass, inv_inv, LineBundleClass.eulerDegree_mk] at hdegree
  have hξmem : ξ ∈ Set.range (L.zeroIdealSheaf s).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    by_contra h
    exact hξ ((L.notMem_support_zeroIdealSheaf_iff s ξ).mp h)
  have hpos : 0 < ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ)).finrank default := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have hnot := (Scheme.Hom.finrank_eq_zero_iff_notMem_range
      ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ)) default).mp h0
    obtain ⟨η, hη⟩ := hξmem
    exact hnot ⟨η, by rw [Scheme.Hom.comp_base]; exact Subsingleton.elim _ _⟩
  rw [hdegree]
  exact_mod_cast hpos

/-- A nonzero section of a line bundle on a proper integral complex curve that
vanishes at two distinct points has Euler degree at least two: its zero scheme
has length at least two. -/
theorem twoMarkedSpine_degree_two_of_vanishes {X : Scheme} [X.Over (Spec (.of ℂ))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of ℂ))]
    [RelativeDimensionLE 1 (X ↘ Spec (.of ℂ))]
    [FiniteDimensional ℂ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0)]
    [FiniteDimensional ℂ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) {ξ0 ξ1 : X}
    (h01 : ξ0 ≠ ξ1) (h0 : ξ0 ∉ L.obj.nonvanishingLocus s)
    (h1 : ξ1 ∉ L.obj.nonvanishingLocus s) : 2 ≤ L.eulerDegree ℂ := by
  have hI := L.isEffectiveCartier_zeroIdealSheaf hs
  have hclass := L.mk_toInvertibleSheaf_zeroIdealSheaf hs
  have hfin := hI.isFinite_subschemeι_comp (f := X ↘ Spec (.of ℂ))
  have hdegree := hI.eulerDegree_inv_mk_toInvertibleSheaf ℂ (L.zeroIdealSheaf s) default
  rw [hclass, inv_inv, LineBundleClass.eulerDegree_mk] at hdegree
  have hmem : ∀ ξ : X, ξ ∉ L.obj.nonvanishingLocus s →
      ξ ∈ Set.range (L.zeroIdealSheaf s).subschemeι := by
    intro ξ hξ
    rw [Scheme.IdealSheafData.range_subschemeι]
    by_contra h
    exact hξ ((L.notMem_support_zeroIdealSheaf_iff s ξ).mp h)
  obtain ⟨η0, hη0⟩ := hmem ξ0 h0
  obtain ⟨η1, hη1⟩ := hmem ξ1 h1
  have hne0 : ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ)).finrank default ≠ 0 := by
    intro h0fin
    have hnot := (Scheme.Hom.finrank_eq_zero_iff_notMem_range
      ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ)) default).mp h0fin
    exact hnot ⟨η0, by rw [Scheme.Hom.comp_base]; exact Subsingleton.elim _ _⟩
  have hne1 : ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ)).finrank default ≠ 1 := by
    intro h1fin
    haveI : IsAffine (L.zeroIdealSheaf s).subscheme := isAffine_of_isAffineHom
      ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ))
    letI : Algebra ℂ Γ((L.zeroIdealSheaf s).subscheme, ⊤) := RingHom.toAlgebra
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
        ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ)).appTop).hom
    have hfr := Scheme.Hom.finrank_eq_finrank_of_field
      ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ)) rfl default
    rw [h1fin] at hfr
    haveI : Nontrivial Γ((L.zeroIdealSheaf s).subscheme, ⊤) := Module.nontrivial_of_finrank_pos (hfr.symm ▸ one_pos)
    haveI : FiniteDimensional ℂ Γ((L.zeroIdealSheaf s).subscheme, ⊤) :=
      ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ)).moduleFinite_appTop rfl
    have hbij : Function.Bijective (algebraMap ℂ Γ((L.zeroIdealSheaf s).subscheme, ⊤)) := by
      have hinj : Function.Injective (algebraMap ℂ Γ((L.zeroIdealSheaf s).subscheme, ⊤)) :=
        RingHom.injective _
      have hle : Module.finrank ℂ (LinearMap.range (Algebra.linearMap ℂ Γ((L.zeroIdealSheaf s).subscheme, ⊤))) = 1 := by
        rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self]
      have htop : LinearMap.range (Algebra.linearMap ℂ Γ((L.zeroIdealSheaf s).subscheme, ⊤)) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [hle, hfr]
      refine ⟨hinj, fun y => ?_⟩
      have hy : y ∈ LinearMap.range (Algebra.linearMap ℂ Γ((L.zeroIdealSheaf s).subscheme, ⊤)) :=
        htop.symm ▸ Submodule.mem_top
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, hx⟩
    have happ : Function.Bijective
        (((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ)).appTop) := by
      have hcomp : Function.Bijective
          ((((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ)).appTop).hom ∘
            ((Scheme.ΓSpecIso (.of ℂ)).inv).hom) := hbij
      exact (Function.Bijective.of_comp_iff _
        (ConcreteCategory.bijective_of_isIso _)).mp hcomp
    have hiso : IsIso ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ)) :=
      HodgeAtoms.isIso_of_bijective_appTop _ happ
    have hsub : ∀ a b : (L.zeroIdealSheaf s).subscheme, a = b := by
      intro a b
      have h : ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ)).base a =
          ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ)).base b :=
        Subsingleton.elim _ _
      have hinj : Function.Injective
          ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ)).base := by
        apply Function.LeftInverse.injective
          (g := (inv ((L.zeroIdealSheaf s).subschemeι ≫ X ↘
            Spec (.of ℂ))).base)
        intro x
        have hcomp : (((inv ((L.zeroIdealSheaf s).subschemeι ≫ X ↘
              Spec (.of ℂ))).base ∘
            ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ)).base) x) = x := by
          change (((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ)) ≫
            inv ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ))).base x = x
          rw [IsIso.hom_inv_id]
          rfl
        exact hcomp
      exact hinj h
    exact h01 (by rw [← hη0, ← hη1, hsub η0 η1])
  rw [hdegree]
  exact_mod_cast (by omega :
    2 ≤ ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of ℂ)).finrank default)

end HodgeAtoms
