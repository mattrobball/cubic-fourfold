module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.relative_line_geometrically_connected
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_eq

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The relative projective line over `Spec ℂ` with two distinct complex points as markings is a
two-pointed prestable family. Its total space is `ProjectiveSpace (Fin 2) S`, its two markings are
the two complex points, and the smooth proper geometrically connected structure map comes from
`projective_space_smooth_relative_dimension`, `ProjectiveSpace.toBaseProper` and
`relativeLineGeometricallyConnected`. -/
noncomputable def seidelNeckFamily (q₀ q₁ : ComplexPoint Pline) (hne : q₀ ≠ q₁) :
    PointedPrestableFamily S 2 := by
  haveI : IsProper (ProjectiveSpace.toBase (Fin 2) S) :=
    ProjectiveSpace.toBaseProper (Fin 2) S
  haveI : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) S) :=
    projective_space_smooth_relative_dimension 1
  haveI : GeometricallyConnected (ProjectiveSpace.toBase (Fin 2) S) :=
    relativeLineGeometricallyConnected (σ := Fin 2) S
  haveI : LocallyOfFiniteType (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom := by
    dsimp
    infer_instance
  haveI : Subsingleton ↥(Over.mk (𝟙 S)).left := by
    refine ⟨fun p q => ?_⟩
    change PrimeSpectrum (CommRingCat.of ℂ) at p q
    exact PrimeSpectrum.ext (by
      rw [Ideal.eq_bot_of_prime (I := p.asIdeal) (h := p.isPrime),
        Ideal.eq_bot_of_prime (I := q.asIdeal) (h := q.isPrime)])
  have hdisj01 : Disjoint (Set.range q₀.left) (Set.range q₁.left) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx0 hx1
    obtain ⟨a, ha⟩ := hx0
    obtain ⟨b, hb⟩ := hx1
    have hab : a = b := Subsingleton.elim a b
    subst hab
    have hpt : a = IsLocalRing.closedPoint ℂ := Subsingleton.elim a _
    have hEq : q₀.left a = q₁.left a := ha.trans hb.symm
    rw [hpt] at hEq
    have h0 : q₀.underlying = q₀.left (IsLocalRing.closedPoint ℂ) :=
      SpecToEquivOfLocalRing_apply_fst
        (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left (CommRingCat.of ℂ) q₀.left
    have h1 : q₁.underlying = q₁.left (IsLocalRing.closedPoint ℂ) :=
      SpecToEquivOfLocalRing_apply_fst
        (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left (CommRingCat.of ℂ) q₁.left
    exact hne (complexPoint_eq_of_underlying_eq (by rw [h0, h1, hEq]))
  let s : Fin 2 → (S ⟶ ProjectiveSpace (Fin 2) S) :=
    fun i => if i = 0 then q₀.left else q₁.left
  refine PointedPrestableFamily.ofSmooth (ProjectiveSpace.toBase (Fin 2) S) s ?_ ?_
  · intro i
    fin_cases i
    · show q₀.left ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 S
      simpa using q₀.w
    · show q₁.left ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 S
      simpa using q₁.w
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [s] using hdisj01
    · simpa [s] using hdisj01.symm
    · exact absurd rfl hij

/-- The total space of the Seidel neck family is the relative projective line. -/
theorem seidelNeckFamily_total (q₀ q₁ : ComplexPoint Pline) (hne : q₀ ≠ q₁) :
    (seidelNeckFamily q₀ q₁ hne).total = ProjectiveSpace (Fin 2) S := by
  unfold seidelNeckFamily
  rfl

/-- The structure morphism of the Seidel neck family is the projection to the base. -/
theorem seidelNeckFamily_toBase (q₀ q₁ : ComplexPoint Pline) (hne : q₀ ≠ q₁) :
    (seidelNeckFamily q₀ q₁ hne).toBase =
      eqToHom (seidelNeckFamily_total q₀ q₁ hne) ≫
        ProjectiveSpace.toBase (Fin 2) S := by
  unfold seidelNeckFamily
  change ProjectiveSpace.toBase (Fin 2) S =
    eqToHom (seidelNeckFamily_total q₀ q₁ hne) ≫
      ProjectiveSpace.toBase (Fin 2) S
  exact ((Category.id_comp (ProjectiveSpace.toBase (Fin 2) S)).symm.trans
    (congrArg (fun f => f ≫ ProjectiveSpace.toBase (Fin 2) S)
      (eqToHom_refl (ProjectiveSpace (Fin 2) S)
        (seidelNeckFamily_total q₀ q₁ hne)).symm))

/-- The zero-th marking of the Seidel neck family is the first complex point. -/
theorem seidelNeckFamily_marking_zero (q₀ q₁ : ComplexPoint Pline) (hne : q₀ ≠ q₁) :
    (seidelNeckFamily q₀ q₁ hne).marking 0 =
      q₀.left ≫ eqToHom (seidelNeckFamily_total q₀ q₁ hne).symm := by
  unfold seidelNeckFamily
  change q₀.left =
    q₀.left ≫ eqToHom (seidelNeckFamily_total q₀ q₁ hne).symm
  exact ((congrArg (fun f => q₀.left ≫ f)
      (eqToHom_refl (ProjectiveSpace (Fin 2) S)
        (seidelNeckFamily_total q₀ q₁ hne).symm)).trans
    (Category.comp_id q₀.left)).symm

/-- The last marking of the Seidel neck family is the second complex point. -/
theorem seidelNeckFamily_marking_last (q₀ q₁ : ComplexPoint Pline) (hne : q₀ ≠ q₁) :
    (seidelNeckFamily q₀ q₁ hne).marking (Fin.last 1) =
      q₁.left ≫ eqToHom (seidelNeckFamily_total q₀ q₁ hne).symm := by
  unfold seidelNeckFamily
  change q₁.left =
    q₁.left ≫ eqToHom (seidelNeckFamily_total q₀ q₁ hne).symm
  exact ((congrArg (fun f => q₁.left ≫ f)
      (eqToHom_refl (ProjectiveSpace (Fin 2) S)
        (seidelNeckFamily_total q₀ q₁ hne).symm)).trans
    (Category.comp_id q₁.left)).symm

end HodgeAtoms
