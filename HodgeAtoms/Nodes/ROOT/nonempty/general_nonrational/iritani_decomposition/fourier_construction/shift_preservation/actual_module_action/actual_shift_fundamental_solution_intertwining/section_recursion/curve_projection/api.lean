module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_quotient
import TauCeti.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projection_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.descent

import all HodgeAtoms.Nodes.«def».iritani.seidel_space.space
public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicGeometry.ComplexProjectiveSpace
open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry

namespace HodgeAtoms

open SeidelVarietyHelpers

local notation "S" => Spec (CommRingCat.of ℂ)

/-- An invariant morphism on the fibre descends through the twisting quotient. -/
theorem SeidelVariety.descendInvariant {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    {X : Over S} [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (p : Y.over ⟶ X) (hp : ∀ (t : ℂˣ) y, Point.map p (t • y) = Point.map p y) :
    ∃ d : E.variety.over ⟶ X, ∀ v y,
      Point.map d (E.points (seidelMk k v y)) = Point.map p y := by
  let Q : Over S := puncturedPlane ⊗ Y.over
  haveI : Smooth E.variety.over.hom := E.variety.smooth
  haveI : Smooth E.quotient.left := E.smooth
  haveI : Surjective E.quotient.left := E.surjective
  haveI : Smooth Q.hom := by
    change Smooth (puncturedPlane ⊗ Y.over).hom
    rw [← Over.w E.quotient]
    infer_instance
  let a : SeidelSpace k (ComplexPoint Y.over) → ComplexPoint X :=
    Quotient.lift (fun z : SeidelVector × ComplexPoint Y.over => Point.map p z.2) (by
      rintro ⟨u,x⟩ ⟨v,y⟩ ⟨s,he⟩
      obtain rfl : (s ^ k : ℂˣ) • y = x := congrArg Prod.snd he
      exact hp _ _)
  let g : Q ⟶ X := snd _ _ ≫ p
  let π := fun z => a (E.points.symm z)
  have h : ∀ z : ComplexPoint Q, Point.map g z = π (Point.map E.quotient z) := by
    intro z
    let u : ComplexPoint puncturedPlane := z ≫ fst _ _
    let y : ComplexPoint Y.over := z ≫ snd _ _
    obtain ⟨_, _, _, _, ex⟩ := exists_puncturePt
    obtain ⟨v, hv⟩ := ex u
    have hq : z ≫ E.quotient = E.points (seidelMk k v y) := by
      have h : lift u y = z := by
        dsimp only [u, y]
        simp
      exact (congrArg (· ≫ E.quotient) h.symm).trans
        (E.quotient_points u y v (fun j => (hv j).symm.trans (ptEval_coordP u j).symm))
    change z ≫ snd _ _ ≫ p = a (E.points.symm (z ≫ E.quotient))
    rw [hq, Homeomorph.symm_apply_apply, ← Category.assoc]
    rfl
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
  refine ⟨d, fun v y => ?_⟩
  rw [hd]
  unfold π
  rw [Homeomorph.symm_apply_apply]
  rfl

end HodgeAtoms
