module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.incidence_coeff_condition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.local_line_family_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.cubic_line_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_line_map

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On every normalized incidence patch, the joining line of the two points lifts to a line
in `V` with the base-change and point formula properties. -/
noncomputable def localLineFamilyData
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (I : Inc.IdealSheafData) (hI : IncidenceCoeffCondition F I)
    (P : IncidencePatchData I) :
    @LocalLineFamilyData
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left
      (cubicHypersurfaceInclusion F hF hhom ≫ (standardProjectiveComparison 5).hom)
      P.A P.commRing P.algebraC P.x P.y P.i P.j P.d := by
  classical
  letI : CommRing P.A := P.commRing
  letI : Algebra ℂ P.A := P.algebraC
  let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := fun k =>
    (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
      (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
        Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X)
      F).coeff k
  let g : Spec (CommRingCat.of P.A) ⟶ Inc := P.cov ≫ I.subschemeι
  have hg_fst : g ≫ openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
      projectiveCoordinatePoint (R := ℂ) P.x P.hx := by
    exact (Category.assoc P.cov I.subschemeι _).trans P.hfst
  have hg_snd : g ≫ openImmP5 ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
      projectiveCoordinatePoint (R := ℂ) P.y P.hy := by
    exact (Category.assoc P.cov I.subschemeι _).trans P.hsnd
  have hh := hI P.A P.x P.y P.hx P.hy g hg_fst hg_snd
  have hcoeff : ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim P.x P.y) (coeff k) = 0 :=
    hh.mp ⟨P.cov, rfl⟩
  let b : Fin 6 → P.A := fun k => ((P.d⁻¹ : P.Aˣ) : P.A) * (P.y k - P.y P.i * P.x k)
  let a : Fin 6 → P.A := fun k => P.x k - P.x P.j * b k
  have hab := HodgeAtoms.incidence_coeff_vanish_imp_ab_vanish F hhom P.x P.y P.i P.j P.hxi
    P.d P.hd hcoeff
  have hab' : (a P.i = 1 ∧ a P.j = 0 ∧ b P.i = 0 ∧ b P.j = 1) ∧
      (∀ k, P.x k = a k + P.x P.j * b k ∧
        P.y k = P.y P.i * a k + P.y P.j * b k) ∧
      MvPolynomial.aeval (fun k => Polynomial.C (a k) +
        Polynomial.X * Polynomial.C (b k)) F = 0 ∧
      MvPolynomial.aeval (fun k => Polynomial.C (b k) +
        Polynomial.X * Polynomial.C (a k)) F = 0 := hab
  obtain ⟨⟨hai, haj, hbi, hbj⟩, hxy, hF0, hF1⟩ := hab'
  have hx_rel : ∀ k, P.x k = a k + P.x P.j * b k := fun k => (hxy k).1
  have hy_rel : ∀ k, P.y k = P.y P.i * a k + P.y P.j * b k := fun k => (hxy k).2
  have hlex : ∃ l : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of P.A)) ⟶ incidenceP5,
      ∀ (C : Type) [CommRing C] [Algebra P.A C] [Algebra ℂ C]
        [IsScalarTower ℂ P.A C]
        (v : Fin 2 → C) (hv : Ideal.span (Set.range v) = ⊤)
        (hw : Ideal.span (Set.range fun k =>
          v 0 * algebraMap P.A C (a k) + v 1 * algebraMap P.A C (b k)) = ⊤),
        projectiveCoordinatePoint (R := P.A) v hv ≫ l =
          projectiveCoordinatePoint (R := ℂ)
            (fun k => v 0 * algebraMap P.A C (a k) +
              v 1 * algebraMap P.A C (b k)) hw :=
    HodgeAtoms.line_exists a b P.i P.j hai haj hbi hbj
  let l := Classical.choose hlex
  have hl := Classical.choose_spec hlex
  have hfac := HodgeAtoms.line_factors_cubic F hF hhom a b P.i P.j hai haj hbi hbj
    l hl hF0 hF1
  let lV := Classical.choose hfac
  have hlV_eq : lV ≫ cubicHypersurfaceInclusion F hF hhom ≫
      (standardProjectiveComparison 5).hom = l := Classical.choose_spec hfac
  have hlV_iP5 : lV ≫
      (cubicHypersurfaceInclusion F hF hhom ≫ (standardProjectiveComparison 5).hom) = l :=
    hlV_eq
  have hlV_base : lV ≫
      ((cubicHypersurfaceInclusion F hF hhom ≫ (standardProjectiveComparison 5).hom) ≫
        incidenceToBaseP5) =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of P.A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ P.A)) := by
    have hline := HodgeAtoms.line_toBase a b P.i P.j hai haj hbi hbj l hl
    calc
      lV ≫ ((cubicHypersurfaceInclusion F hF hhom ≫
            (standardProjectiveComparison 5).hom) ≫ incidenceToBaseP5)
          = (lV ≫ (cubicHypersurfaceInclusion F hF hhom ≫
              (standardProjectiveComparison 5).hom)) ≫ incidenceToBaseP5 := by
              rw [Category.assoc]
      _ = l ≫ incidenceToBaseP5 := by rw [hlV_iP5]
      _ = ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of P.A)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ P.A)) := hline
  exact
    { hx := P.hx, hy := P.hy, hxi := P.hxi, hd := P.hd,
      a := a, b := b, hai := hai, haj := haj, hbi := hbi, hbj := hbj,
      x_rel := hx_rel, y_rel := hy_rel, l := l, hl := hl, lV := lV,
      hlV_base := hlV_base, hlV_iP5 := hlV_iP5 }

end HodgeAtoms
