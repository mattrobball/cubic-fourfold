module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.local_line_family_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_pointed_stable_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.local_line_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_local
import Mathlib.Data.Fin.VecNotation

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The joining line over an incidence patch is stable as a two-marked map to `V`. -/
theorem localLineFamilyData_isStable
    (V : SmoothProjectiveComplexVariety)
    (iP5 : V.scheme ⟶ incidenceP5)
    (hiP5 : iP5 ≫ incidenceToBaseP5 = V.structureMap)
    (I : Inc.IdealSheafData)
    (P : IncidencePatchData I)
    (D : @LocalLineFamilyData V.scheme iP5 P.A P.commRing P.algebraC
      P.x P.y P.i P.j P.d) :
    letI : CommRing P.A := P.commRing
    letI : Algebra ℂ P.A := P.algebraC
    (HodgeAtoms.Stack.stableMapObjectProperty V.structureMap 2).prop
      (LocallyDiscrete.mk (Opposite.op (Over.mk
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ P.A))))))
      (@p1LineMarkedMap V P.A P.commRing P.algebraC D.lV
        (by rw [← hiP5]; exact D.hlV_base)
        (P.x P.j) (P.y P.i) (P.y P.j) P.d P.hd) := by
  classical
  letI : CommRing P.A := P.commRing
  letI : Algebra ℂ P.A := P.algebraC
  have hbase : D.lV ≫ V.structureMap =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of P.A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ P.A)) := by
    rw [← hiP5]
    exact D.hlV_base
  apply p1LineMarkedMap_isStable V iP5 hiP5 P.x P.y P.hx P.hy
    P.i P.j P.hxi P.d P.hd D.lV hbase
  · have he : (fun k => (![1, P.x P.j] : Fin 2 → P.A) 0 * algebraMap P.A P.A (D.a k) +
        (![1, P.x P.j] : Fin 2 → P.A) 1 * algebraMap P.A P.A (D.b k)) = P.x := by
      funext k
      change 1 * D.a k + P.x P.j * D.b k = P.x k
      rw [one_mul]
      exact (D.x_rel k).symm
    have hw := Eq.mpr (congrArg (fun z : Fin 6 → P.A => Ideal.span (Set.range z) = ⊤) he) P.hx
    have aux (hv : Ideal.span (Set.range (![1, P.x P.j] : Fin 2 → P.A)) = ⊤) :=
      (D.hlV_pt P.A ![1, P.x P.j] hv hw).trans
        (projectiveCoordinatePoint_congr (R := ℂ) _ _ hw P.hx he)
    exact aux _
  · have he : (fun k => (![P.y P.i, P.y P.j] : Fin 2 → P.A) 0 *
        algebraMap P.A P.A (D.a k) + (![P.y P.i, P.y P.j] : Fin 2 → P.A) 1 *
        algebraMap P.A P.A (D.b k)) = P.y := by
      funext k
      exact (D.y_rel k).symm
    have hw := Eq.mpr (congrArg (fun z : Fin 6 → P.A => Ideal.span (Set.range z) = ⊤) he) P.hy
    have aux (hv : Ideal.span (Set.range (![P.y P.i, P.y P.j] : Fin 2 → P.A)) = ⊤) :=
      (D.hlV_pt P.A ![P.y P.i, P.y P.j] hv hw).trans
        (projectiveCoordinatePoint_congr (R := ℂ) _ _ hw P.hy he)
    exact aux _

end HodgeAtoms
