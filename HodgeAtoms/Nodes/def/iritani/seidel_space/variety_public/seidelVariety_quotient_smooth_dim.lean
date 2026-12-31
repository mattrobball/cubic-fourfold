module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_dim_eq.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.puncturedPlane
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.Limits
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "S" => Spec (CommRingCat.of ℂ)

/-- The quotient morphism of a Seidel variety is smooth of relative dimension one. -/
theorem SeidelVariety.quotient_smoothOfRelativeDimension_one
    {k : ℤ} {Y : SmoothProjectiveComplexVariety} [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) :
    SmoothOfRelativeDimension 1 E.quotient.left := by
  classical
  let d : ℕ := TopologicalSpace.dim Y.over.left
  haveI hYsm : SmoothOfRelativeDimension d Y.over.hom := inferInstance
  haveI hEsm : SmoothOfRelativeDimension (d + 1) E.variety.structureMap := by
    have h := E.dim_eq (k := k) (Y := Y)
    change SmoothOfRelativeDimension (d + 1) E.variety.over.hom
    rw [← h]
    infer_instance
  have hAsm : SmoothOfRelativeDimension 2 puncturedPlane.hom := by
    haveI hA : SmoothOfRelativeDimension 2
        (𝔸(ULift.{0} (Fin 2); S) ↘ S) := by
      have h := (inferInstance : SmoothOfRelativeDimension
        (Nat.card (ULift.{0} (Fin 2))) (𝔸(ULift.{0} (Fin 2); S) ↘ S))
      have hcard : Nat.card (ULift.{0} (Fin 2)) = 2 := by simp
      simpa [hcard] using h
    haveI hO : SmoothOfRelativeDimension 0 puncturedPlaneOpen.ι := inferInstance
    have hcomp : SmoothOfRelativeDimension (0 + 2)
        (puncturedPlaneOpen.ι ≫ (𝔸(ULift.{0} (Fin 2); S) ↘ S)) :=
      AlgebraicGeometry.smoothOfRelativeDimension_comp 0 2 puncturedPlaneOpen.ι
        (𝔸(ULift.{0} (Fin 2); S) ↘ S)
    change SmoothOfRelativeDimension 2
      (puncturedPlaneOpen.ι ≫ (𝔸(ULift.{0} (Fin 2); S) ↘ S))
    simpa using hcomp
  haveI hProd : SmoothOfRelativeDimension (d + 2) (puncturedPlane ⊗ Y.over).hom := by
    change SmoothOfRelativeDimension (d + 2)
      (pullback.fst puncturedPlane.hom Y.over.hom ≫ puncturedPlane.hom)
    haveI hFst : SmoothOfRelativeDimension d
        (pullback.fst puncturedPlane.hom Y.over.hom) := inferInstance
    have hcomp : SmoothOfRelativeDimension (d + 2)
        (pullback.fst puncturedPlane.hom Y.over.hom ≫ puncturedPlane.hom) :=
      AlgebraicGeometry.smoothOfRelativeDimension_comp d 2
        (pullback.fst puncturedPlane.hom Y.over.hom) puncturedPlane.hom
    exact hcomp
  haveI hQsm : Smooth E.quotient.left := E.smooth
  haveI hlocal : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) := inferInstance
  refine AlgebraicGeometry.IsZariskiLocalAtSource.of_forall_exists_ι_comp
    (P := @SmoothOfRelativeDimension.{0} 1) ?_
  intro x
  obtain ⟨V, m, hx, hm⟩ :=
    AlgebraicGeometry.Scheme.Hom.exists_smoothOfRelativeDimension_ι_comp_of_smooth
      E.quotient.left x
  haveI : Nonempty V := ⟨⟨x, hx⟩⟩
  haveI hV0 : SmoothOfRelativeDimension 0 V.ι := inferInstance
  have hcomp1 : SmoothOfRelativeDimension (d + 2)
      (V.ι ≫ (puncturedPlane ⊗ Y.over).hom) := by
    have h := AlgebraicGeometry.smoothOfRelativeDimension_comp 0 (d + 2) V.ι
      (puncturedPlane ⊗ Y.over).hom
    simpa using h
  have hEqHom : V.ι ≫ (puncturedPlane ⊗ Y.over).hom =
      V.ι ≫ (E.quotient.left ≫ E.variety.structureMap) := by
    simpa using congrArg (fun h => V.ι ≫ h) (Over.w E.quotient).symm
  have hcomp2 : SmoothOfRelativeDimension (m + (d + 1))
      (V.ι ≫ (E.quotient.left ≫ E.variety.structureMap)) := by
    haveI := hm
    haveI := hEsm
    exact AlgebraicGeometry.smoothOfRelativeDimension_comp m (d + 1)
      (V.ι ≫ E.quotient.left) E.variety.structureMap
  rw [← hEqHom] at hcomp2
  haveI := hcomp2
  haveI := hcomp1
  have hm_eq : m + (d + 1) = d + 2 :=
    Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.eq_of_smoothOfRelativeDimension
      (n := m + (d + 1)) (m := d + 2)
      (V.ι ≫ (puncturedPlane ⊗ Y.over).hom) ⟨x, hx⟩
  have hm1 : m = 1 := by omega
  rw [hm1] at hm
  exact ⟨V, hx, hm⟩

end HodgeAtoms
