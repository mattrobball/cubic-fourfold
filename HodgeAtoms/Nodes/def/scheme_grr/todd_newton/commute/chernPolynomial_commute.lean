module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

variable (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]
  (E F : X.Modules)
  [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]
  [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F]

/-- The Chern variables of two finite locally free modules commute pairwise: the rank of either
module is central, and two Chern classes of the two modules commute. -/
theorem commute_chernVariable_two (o o' : Option ℕ+) :
    Commute (chernVariable C sX E o) (chernVariable C sX F o') := by
  rcases o with _ | i
  · exact commute_rankFunctionClass C sX E _ _
  · rcases o' with _ | j
    · exact (commute_rankFunctionClass C sX F _ _).symm
    · exact commute_homComponent_totalChernClassOfModule C sX E F i j

/-- A Chern variable of one module commutes with every Chern polynomial class of another. -/
theorem commute_chernVariable_chernPolynomialClass_two (o : Option ℕ+)
    (Q : AlgebraicGeometry.ChernPolynomial) :
    Commute (chernVariable C sX E o) (chernPolynomialClass C sX F Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [show (MvPolynomial.C a : AlgebraicGeometry.ChernPolynomial) =
        ((a : ℤ) : AlgebraicGeometry.ChernPolynomial) by simp, map_intCast]
    exact Commute.intCast_right
  | add P Q hP hQ =>
    rw [map_add]
    exact Commute.add_right hP hQ
  | mul_X Q o' hQ =>
    have hX : chernPolynomialClass C sX F (MvPolynomial.X o') = chernVariable C sX F o' :=
      commEval_X _ o'
    rw [map_mul, hX]
    exact Commute.mul_right hQ (commute_chernVariable_two C sX E F o o')

/-- Chern polynomial classes of two finite locally free modules commute. -/
theorem commute_chernPolynomialClass_two (P Q : AlgebraicGeometry.ChernPolynomial) :
    Commute (chernPolynomialClass C sX E P) (chernPolynomialClass C sX F Q) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [show (MvPolynomial.C a : AlgebraicGeometry.ChernPolynomial) =
        ((a : ℤ) : AlgebraicGeometry.ChernPolynomial) by simp, map_intCast]
    exact Commute.intCast_left
  | add P Q hP hQ =>
    rw [map_add]
    exact Commute.add_left hP hQ
  | mul_X P o hP =>
    have hX : chernPolynomialClass C sX E (MvPolynomial.X o) = chernVariable C sX E o :=
      commEval_X _ o
    rw [map_mul, hX]
    exact Commute.mul_left hP (commute_chernVariable_chernPolynomialClass_two C sX E F o Q)

end HodgeAtoms.SchemeGRR
