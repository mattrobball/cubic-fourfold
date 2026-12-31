module

public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import all HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import Mathlib.Algebra.DirectSum.Module

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

theorem rationalChowReindex_rfl {X : StackInGroupoids.{u}} {m : ℤ}
    (x : rationalChowGroup X m) :
    rationalChowReindex (X := X) (rfl : m = m) x = x := by
  simp [rationalChowReindex]

theorem rationalChowReindex_trans {X : StackInGroupoids.{u}} {m n p : ℤ}
    (h₁ : m = n) (h₂ : n = p) (x : rationalChowGroup X m) :
    rationalChowReindex (X := X) h₂ (rationalChowReindex (X := X) h₁ x) =
      rationalChowReindex (X := X) (h₁.trans h₂) x := by
  subst h₁; subst h₂
  simp [rationalChowReindex]

theorem directSum_of_rationalChowReindex {X : StackInGroupoids.{u}} {m n : ℤ}
    (h : m = n) (x : rationalChowGroup X m) :
    DirectSum.of (fun d => rationalChowGroup X d) n (rationalChowReindex (X := X) h x) =
      DirectSum.of (fun d => rationalChowGroup X d) m x := by
  subst h
  simp [rationalChowReindex]

theorem rationalChowReindex_apply {X : StackInGroupoids.{u}} {m n : ℤ}
    (h : m = n) (x : rationalChowGroup X m) :
    rationalChowReindex (X := X) h x = cast (congrArg (rationalChowGroup X) h) x := by
  subst h
  simp [rationalChowReindex]

theorem rationalChowReindex_eq_rec {X : StackInGroupoids.{u}} {m n : ℤ}
    (h : m = n) (x : rationalChowGroup X m) :
    rationalChowReindex (X := X) h x = h ▸ x := by
  subst h
  simp [rationalChowReindex]

end HodgeAtoms.Stack
