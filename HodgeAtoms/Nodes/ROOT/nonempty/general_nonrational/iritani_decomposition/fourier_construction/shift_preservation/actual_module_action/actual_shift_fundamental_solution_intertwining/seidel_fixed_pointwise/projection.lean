module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_quotient
import TauCeti.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projection_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.descent

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicGeometry.ComplexProjectiveSpace
open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry

namespace HodgeAtoms

open SeidelVarietyHelpers

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The projection determined by the homogeneous coordinates of a Seidel
space is algebraic for every realization of its quotient. -/
theorem seidelAlgebraicProjection {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y) :
    ∃ d : E.variety.over ⟶ P₁, ∀ z : ComplexPoint E.variety.over,
      Point.map d z = projectivizationToComplexPoint (n := 1)
        (seidelProjection k (ComplexPoint Y.over) (E.points.symm z)) := by
  let Q : Over S := puncturedPlane ⊗ Y.over
  let U : Fin 2 → Q.left.Opens := fun i => Q.left.basicOpen (chartFun Y i)
  let inc : ∀ i, openScheme Q (U i) ⟶ Q := fun i => openInclusion _ _
  have hinc : ∀ i, IsOpenImmersion (inc i).left := fun i =>
    inferInstanceAs (IsOpenImmersion (U i).ι)
  haveI := hinc 0
  haveI := hinc 1
  haveI : Smooth E.variety.over.hom := E.variety.smooth
  haveI : Smooth E.quotient.left := E.smooth
  haveI : Surjective E.quotient.left := E.surjective
  haveI : Smooth Q.hom := by
    change Smooth (puncturedPlane ⊗ Y.over).hom
    rw [← Over.w E.quotient]
    infer_instance
  haveI : IsProper (P₁).hom := ProjectiveSpace.toBaseProper _ _
  have hcover : Set.range (inc 0).left ∪ Set.range (inc 1).left = Set.univ := by
    change Set.range (U 0).ι ∪ Set.range (U 1).ι = Set.univ
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact congrArg (fun V : Q.left.Opens => (V : Set Q.left)) (basicOpen_chartFun_sup Y)
  let π := fun z => projectivizationToComplexPoint (n := 1)
        (seidelProjection k (ComplexPoint Y.over) (E.points.symm z))
  obtain ⟨r, hr⟩ := seidelProjectionChart E 0
  obtain ⟨s, hs⟩ := seidelProjectionChart E 1
  obtain ⟨g, hg, hg'⟩ := exists_hom_of_immersions (inc 0) (inc 1) hcover r s (by
    intro a b hab
    exact (hr a).trans ((congrArg (fun x => π (x ≫ E.quotient)) hab).trans (hs b).symm))
  have h : ∀ x : ComplexPoint Q, Point.map g x = π (Point.map E.quotient x) := by
    intro x
    let z : S := ⟨⊥, inferInstance⟩
    have hx : x.left z ∈ Set.range (inc 0).left ∪ Set.range (inc 1).left := by
      rw [hcover]; trivial
    rcases hx with hx | hx
    · obtain ⟨a, ha⟩ := exists_factor_point (inc 0) x z hx
      change x ≫ g = π (x ≫ E.quotient)
      rw [← ha, Category.assoc a (inc 0) g, hg]
      exact hr a
    · obtain ⟨b, hb⟩ := exists_factor_point (inc 1) x z hx
      change x ≫ g = π (x ≫ E.quotient)
      rw [← hb, Category.assoc b (inc 1) g, hg']
      exact hs b
  haveI : IsNoetherian (𝔸(ULift.{0} (Fin 2); S)) :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (𝔸(ULift.{0} (Fin 2); S) ↘ S)
  have : IsNoetherian puncturedPlaneOpen :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_isOpenImmersion puncturedPlaneOpen.ι
  haveI : QuasiCompact puncturedPlaneOpen.ι :=
    quasiCompact_of_noetherianSpace_source _
  haveI : QuasiCompact puncturedPlane.hom :=
    inferInstanceAs (QuasiCompact (puncturedPlaneOpen.ι ≫ (𝔸(ULift.{0} (Fin 2); S) ↘ S)))
  haveI : IsProjective Y.structureMap := Y.projective
  haveI : IsProper Y.over.hom := inferInstanceAs (IsProper Y.structureMap)
  haveI : QuasiCompact Q.hom := by
    change QuasiCompact (Limits.pullback.fst puncturedPlane.hom Y.over.hom ≫ puncturedPlane.hom)
    infer_instance
  haveI : IsNoetherian Q.left := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType Q.hom
  haveI : QuasiCompact E.quotient.left := quasiCompact_of_noetherianSpace_source _
  obtain ⟨d, -, hd⟩ := exists_descent_of_smooth_complexPoints E.quotient g π h
  exact ⟨d, hd⟩

end HodgeAtoms
