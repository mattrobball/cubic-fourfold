module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme.ideal_bound.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_kleiman_smooth_exists_frame.fiber_eq_zero_scheme.coordinate_points

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For a scheme `Y`, an ideal sheaf `J` on `Y` and a morphism `φ : P^a × P^b ⟶ Y`, if every
test point of `P^a × P^b` (given by unimodular coordinates `(u, v)` in a complex algebra `A`)
factors through `J.subscheme` exactly when the four coefficients `cₖ(Mu, Nv)` vanish, then
`J.comap ψ = incidenceZeroIdeal a b F hhom M N`. -/
@[blueprint "incidence_zero_ideal_of_test_points"]
theorem incidence_zero_ideal_of_test_points
    (a b : ℕ)
    (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ)
    (N : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    {Y : Scheme.{0}} (J : Y.IdealSheafData) (ψ : pullback (standardProjectiveO1 a).1.hom
      (standardProjectiveO1 b).1.hom ⟶ Y)
    (hY : ∀ (A : Type) [CommRing A] [Algebra ℂ A]
      (u : Fin (a + 1) → A) (v : Fin (b + 1) → A)
      (hu : Ideal.span (Set.range u) = ⊤) (hv : Ideal.span (Set.range v) = ⊤)
      (w : (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv) ≫
          (standardProjectiveO1 a).1.hom =
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) ≫
          (standardProjectiveO1 b).1.hom),
      let p : Spec (CommRingCat.of A) ⟶
          pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom :=
        pullback.lift
          (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
          (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w
      ((∃ h : Spec (CommRingCat.of A) ⟶ J.subscheme, h ≫ J.subschemeι = p ≫ ψ) ↔
        ∀ k : Fin 4,
          (aeval (fun j : Fin 6 =>
              Polynomial.C (∑ i, algebraMap ℂ A (M i j) * u i) +
                Polynomial.C (∑ i, algebraMap ℂ A (N i j) * v i) * Polynomial.X) F :
            Polynomial A).coeff k = 0)) :
    J.comap ψ = incidenceZeroIdeal a b F hhom M N := by
  apply le_antisymm
  · rw [le_incidenceZeroIdeal_iff]
    intro A _ _ u v hu hv w hk
    set p : Spec (CommRingCat.of A) ⟶ pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom :=
      pullback.lift
        (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w
    -- `p ≫ φ` factors through `J.subscheme`, so `J.ker ≤ (p ≫ φ).ker`.
    obtain ⟨h, hh⟩ := (hY A u v hu hv w).2 hk
    -- `p` factors through `(J.comap ψ).subscheme` via the pullback `(p, h)`.
    have hh' : (pullback.lift (f := ψ) (g := J.subschemeι) p h hh.symm ≫
        (J.comapIso ψ).inv) ≫ (J.comap ψ).subschemeι = p := by
      rw [Category.assoc, Scheme.IdealSheafData.comapIso_inv_subschemeι, pullback.lift_fst]
    have hker : (J.comap ψ).subschemeι.ker ≤ p.ker := by
      rw [← hh']
      exact Scheme.Hom.le_ker_comp _ (J.comap ψ).subschemeι
    rw [Scheme.IdealSheafData.ker_subschemeι] at hker
    exact hker
  · rw [← (J.comap ψ).ker_subschemeι]
    apply idealSheafData_le_ker_of_affine_nhds
    intro z
    obtain ⟨s, hs⟩ := exists_mem_projectiveSpace_chart a
      ((J.comap ψ).subschemeι ≫ pullback.fst _ _ ≫ (standardProjectiveComparison a).hom) z
    obtain ⟨t, ht⟩ := exists_mem_projectiveSpace_chart b
      ((J.comap ψ).subschemeι ≫ pullback.snd _ _ ≫ (standardProjectiveComparison b).hom) z
    obtain ⟨U, hU, hzU, hUst⟩ := exists_isAffineOpen_mem_and_subset
      (TopologicalSpace.Opens.mem_inf.mpr ⟨hs, ht⟩)
    refine ⟨U, hU, hzU, ?_⟩
    have hcomp : (hU.fromSpec ≫ (J.comapIso ψ).hom ≫ pullback.snd _ _) ≫ J.subschemeι =
        (hU.fromSpec ≫ (J.comap ψ).subschemeι) ≫ ψ := by
      rw [Category.assoc, Category.assoc, Category.assoc, ← pullback.condition,
        Scheme.IdealSheafData.comapIso_hom_fst_assoc]
    have main (g : Spec (CommRingCat.of Γ((J.comap ψ).subscheme, U)) ⟶
        pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom)
        (hge : g = hU.fromSpec ≫ (J.comap ψ).subschemeι)
        (hs' : ((g ≫ pullback.fst _ _ ≫ (standardProjectiveComparison a).hom) ≫
            pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
              (terminal.from (Proj (homogeneousSubmodule (Fin (a + 1)) (ULift.{0} ℤ))))) ⁻¹ᵁ
          Proj.basicOpen (homogeneousSubmodule (Fin (a + 1)) (ULift.{0} ℤ)) (X s) = ⊤)
        (ht' : ((g ≫ pullback.snd _ _ ≫ (standardProjectiveComparison b).hom) ≫
            pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
              (terminal.from (Proj (homogeneousSubmodule (Fin (b + 1)) (ULift.{0} ℤ))))) ⁻¹ᵁ
          Proj.basicOpen (homogeneousSubmodule (Fin (b + 1)) (ULift.{0} ℤ)) (X t) = ⊤) :
        incidenceZeroIdeal a b F hhom M N ≤ g.ker := by
      obtain ⟨alg, u, v, hu, hv, w, hg⟩ := exists_coordinates_of_mem_charts a b _ g s t hs' ht'
      rw [hg]
      refine (le_incidenceZeroIdeal_iff a b F hhom M N _).1 le_rfl _ u v hu hv w fun k => ?_
      set p : Spec (CommRingCat.of Γ((J.comap ψ).subscheme, U)) ⟶
        pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom :=
        pullback.lift
          (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
          (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w
      have hfac : ∃ h : Spec (CommRingCat.of Γ((J.comap ψ).subscheme, U)) ⟶ J.subscheme,
          h ≫ J.subschemeι = p ≫ ψ :=
        ⟨hU.fromSpec ≫ (J.comapIso ψ).hom ≫ pullback.snd _ _,
          hcomp.trans (congrArg (· ≫ ψ) (hge.symm.trans hg))⟩
      -- Rewrite the algebra structure to the one obtained from the chart coordinates.
      let _ : Algebra ℂ Γ((J.comap ψ).subscheme, U) := alg
      exact (hY _ u v hu hv w).1 hfac k
    exact main _ rfl
      (fromSpec_preimage_eq_top_of_subset hU _ _ _ _ fun _ hq => (hUst hq).1)
      (fromSpec_preimage_eq_top_of_subset hU _ _ _ _ fun _ hq => (hUst hq).2)

end HodgeAtoms
