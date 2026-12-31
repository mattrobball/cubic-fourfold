module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import Mathlib.LinearAlgebra.DFinsupp

public section

open CategoryTheory
open scoped Bicategory DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "P" => (equivariantChowPoint (k := k) r)

/-- A homogeneous operation on the point is detected on a class if, after a flat
pullback injective in the output degree, every input is a linear combination of
proper images of flat pullbacks of that class. -/
theorem equivariantOperationalClass_eq_zero_of_flat_generation
    (z : EquivariantChowGroup P 0) (p : ℤ)
    (hgen : ∀ (Z : AffineEquivariantDMStack k r), Nonempty (GeometricPoint Z.toStackOver.X) →
      ∀ (i : ℤ) (x : EquivariantChowGroup Z i),
      ∃ (U : AffineEquivariantDMStack k r) (f : U.action.action ⟶ Z.action.action)
        (hf : IsFlatMorphismDMStacks
          (coherentActionUnderlyingMap Tgrp U.stack U.action Z.stack Z.action f).left)
        (d : ℕ) (hd : IsPureRelativeDimensionDMStacks
          (coherentActionUnderlyingMap Tgrp U.stack U.action Z.stack Z.action f).left d),
        Function.Injective (equivariantChowFlatPullback U Z f hf d hd (i - p)) ∧
        equivariantChowTotalFlat U Z f hf d hd (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Z j) i x) ∈ Submodule.span ℚ
          {y | ∃ (V : AffineEquivariantDMStack k r) (j : V.action.action ⟶ U.action.action)
            (hj : IsProperMorphismDMStacks V.isDM U.isDM
              (coherentActionUnderlyingMap Tgrp V.stack V.action U.stack U.action j))
            (q : V.action.action ⟶ (P).action.action)
            (hq : IsFlatMorphismDMStacks
              (coherentActionUnderlyingMap Tgrp V.stack V.action (P).stack (P).action q).left)
            (e : ℕ) (he : IsPureRelativeDimensionDMStacks
              (coherentActionUnderlyingMap Tgrp V.stack V.action (P).stack (P).action q).left e),
            y = equivariantChowTotalMap V U id (equivariantChowPushforward V U j hj)
              (equivariantChowTotalFlat V P q hq e he (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup P j) 0 z))})
    (c : EquivariantOperationalChowClass P p)
    (hc : equivariantChowOperatorAt c.val P (𝟙 _) (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup P j) 0 z) = 0) : c = 0 := by
  have hn : EquivariantChowTestMap P c.val :=
    (Classical.choose_spec (equivariantNaturalChowOperators_exists P) c.val).mp
      (Submodule.mem_inf.mp c.property).1
  obtain ⟨hiso, hproper, hflat, -⟩ := hn
  apply Subtype.ext
  funext t
  obtain ⟨Z, g⟩ := t
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  change equivariantChowOperatorAt c.val Z g (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Z j) i x) = 0
  by_cases hZ : Nonempty (GeometricPoint Z.toStackOver.X)
  · obtain ⟨U, f, hf, d, hd, hinj, hx⟩ := hgen Z hZ i x
    have hz : equivariantChowOperatorAt c.val U (f ≫ g)
        (equivariantChowTotalFlat U Z f hf d hd (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Z j) i x)) = 0 := by
      apply LinearMap.mem_ker.mp
      refine (Submodule.span_le.mpr ?_) hx
      rintro _ ⟨V, j, hj, q, hq, e, he, rfl⟩
      apply LinearMap.mem_ker.mpr
      obtain ⟨a, ha⟩ := (Classical.choose_spec (equivariantChowPoint_exists (k := k) r)).2.2 V
      have hi : equivariantChowOperatorAt c.val V (j ≫ (f ≫ g)) =
          equivariantChowOperatorAt c.val V (q ≫ 𝟙 _) :=
        hiso V _ _ ⟨(ha _).some.symm ≪≫ (ha _).some⟩
      refine (hproper V U j hj (f ≫ g) _).trans ?_
      dsimp only
      rw [hi]
      have hqz : equivariantChowOperatorAt c.val V (q ≫ 𝟙 _)
          (equivariantChowTotalFlat V P q hq e he (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup P j) 0 z)) = 0 :=
        (hflat V P q hq e he (𝟙 _) _).trans
          ((congrArg (equivariantChowTotalFlat V P q hq e he) hc).trans
            (map_zero (equivariantChowTotalFlat V P q hq e he)))
      let push := equivariantChowTotalMap V U id (equivariantChowPushforward V U j hj)
      exact (congrArg push hqz).trans (map_zero push)
    have hm := Submodule.mem_pi.mp (Submodule.mem_inf.mp c.property).2
      (EquivariantChowTest.mk Z g) (Set.mem_univ _)
    have hy : equivariantChowOperatorAt c.val Z g (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Z j) i x) ∈
        LinearMap.range (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Z j) (i + -p)) :=
      (LinearMap.mem_homogeneousSubmodule.mp hm).map_mem
        (show DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Z j) i x ∈ LinearMap.range (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Z j) i) from ⟨x, rfl⟩)
    rw [← sub_eq_add_neg] at hy
    obtain ⟨y, hy⟩ := hy
    have hfy : equivariantChowTotalFlat U Z f hf d hd
        (equivariantChowOperatorAt c.val Z g (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Z j) i x)) = 0 :=
      (hflat U Z f hf d hd g _).symm.trans hz
    rw [← hy, equivariantChowTotalFlat_lof] at hfy
    have hcomp := congrArg (DirectSum.component ℚ ℤ
      (fun j => EquivariantChowGroup U j) (i - p + d)) hfy
    rw [DirectSum.component.of, dite_eq_left rfl] at hcomp
    have hzero : equivariantChowFlatPullback U Z f hf d hd (i - p) y = 0 :=
      hcomp.trans (map_zero (DirectSum.component ℚ ℤ
        (fun j => EquivariantChowGroup U j) (i - p + d)))
    have hy0 : y = 0 := hinj (hzero.trans (map_zero (equivariantChowFlatPullback U Z f hf d hd (i - p))).symm)
    rw [← hy, hy0]
    exact map_zero (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Z j) (i - p))
  · have hx0 : x = 0 := (equivariantChowGroup_subsingleton Z i hZ).elim _ _
    rw [hx0, map_zero]
    exact map_zero (equivariantChowOperatorAt c.val Z g)

end HodgeAtoms.Stack
