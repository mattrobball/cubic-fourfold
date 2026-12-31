module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.flat_chern_cap

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Chow HodgeAtoms.Chow.StacksHomotopyBridge
open Topology TopologicalSpace
open scoped TensorProduct Classical

namespace HodgeAtoms.Stack

universe u

set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

/-- Iterated flat pullback commutes with the iterated first Chern cap operator. -/
theorem flatPullback_chernCapPow
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [Flat f] [LocallyOfFiniteType f] (r : ℕ)
    [TauCeti.AlgebraicGeometry.PureRelativeDimension r f]
    (M : Y.Modules) [SheafOfModules.isInvertible Y M]
    (d : ℕ) (n : ℤ) (a : ChowGroup Y (n + (d : ℤ))) :
    HodgeAtoms.ChernOperators.chernCapPow k ((Scheme.Modules.pullback f).obj M) d
        (n + (r : ℤ))
        (Eq.mp (congrArg (ChowGroup X)
            (by omega : n + (d : ℤ) + (r : ℤ) = n + (r : ℤ) + (d : ℤ)))
          (HodgeAtoms.Chow.ChowGroup.flatPullback k f r a)) =
      HodgeAtoms.Chow.ChowGroup.flatPullback k f r
        (HodgeAtoms.ChernOperators.chernCapPow k M d n a) := by
  haveI : SheafOfModules.isInvertible X ((Scheme.Modules.pullback f).obj M) := inferInstance
  have eq_mp_congr : ∀ {A B : Type u} (h1 h2 : A = B) (x : A), Eq.mp h1 x = Eq.mp h2 x := by
    intro A B h1 h2 x
    rw [Subsingleton.elim h1 h2]
  have cast_trans : ∀ {A : ℤ → Type u} {a b c : ℤ} (h1 : a = b) (h2 : b = c)
      (x : A a), Eq.mp (congrArg A h2) (Eq.mp (congrArg A h1) x) =
        Eq.mp (congrArg A (h1.trans h2)) x := by
    intro A a b c h1 h2 x
    cases h1
    cases h2
    rfl
  have hcast_fp : ∀ {a b : ℤ} (h : a = b) (h' : a + (r : ℤ) = b + (r : ℤ))
      (x : ChowGroup Y a),
      Eq.mp (congrArg (ChowGroup X) h') (HodgeAtoms.Chow.ChowGroup.flatPullback k f r x) =
        HodgeAtoms.Chow.ChowGroup.flatPullback k f r
          (Eq.mp (congrArg (ChowGroup Y) h) x) := by
    intro a b h h' x
    have hh' : h' = congrArg (fun t : ℤ => t + (r : ℤ)) h := Subsingleton.elim _ _
    rw [hh']
    cases h
    rfl
  have hcast_chern : ∀ {a b : ℤ} (h : a = b) (h' : a + 1 = b + 1)
      (x : ChowGroup X (a + 1)),
      Eq.mp (congrArg (ChowGroup X) h)
          (HodgeAtoms.Chow.ChowGroup.chernCap k ((Scheme.Modules.pullback f).obj M) (n := a) x) =
        HodgeAtoms.Chow.ChowGroup.chernCap k ((Scheme.Modules.pullback f).obj M) (n := b)
          (Eq.mp (congrArg (ChowGroup X) h') x) := by
    intro a b h h' x
    have hh' : h' = congrArg (fun t : ℤ => t + 1) h := Subsingleton.elim _ _
    rw [hh']
    cases h
    rfl
  induction d generalizing n with
  | zero =>
    have hdeg0 : n + ((0 : ℕ) : ℤ) + (r : ℤ) = n + (r : ℤ) + ((0 : ℕ) : ℤ) := by omega
    have hC : n + ((0 : ℕ) : ℤ) + (r : ℤ) = n + (r : ℤ) := by omega
    calc
      HodgeAtoms.ChernOperators.chernCapPow k ((Scheme.Modules.pullback f).obj M) 0
          (n + (r : ℤ))
          (Eq.mp (congrArg (ChowGroup X) hdeg0)
            (HodgeAtoms.Chow.ChowGroup.flatPullback k f r a))
          = Eq.mp (congrArg (ChowGroup X) (add_zero (n + (r : ℤ))))
              (Eq.mp (congrArg (ChowGroup X) hdeg0)
                (HodgeAtoms.Chow.ChowGroup.flatPullback k f r a)) := by
            rw [HodgeAtoms.ChernOperators.chernCapPow_zero_apply]
      _ = Eq.mp (congrArg (ChowGroup X)
            (hdeg0.trans (add_zero (n + (r : ℤ)))))
            (HodgeAtoms.Chow.ChowGroup.flatPullback k f r a) :=
            cast_trans hdeg0 (add_zero (n + (r : ℤ))) _
      _ = Eq.mp (congrArg (ChowGroup X) hC)
            (HodgeAtoms.Chow.ChowGroup.flatPullback k f r a) :=
            eq_mp_congr _ _ _
      _ = HodgeAtoms.Chow.ChowGroup.flatPullback k f r
            (HodgeAtoms.ChernOperators.chernCapPow k M 0 n a) := by
            rw [HodgeAtoms.ChernOperators.chernCapPow_zero_apply]
            rw [← hcast_fp (a := n + ((0 : ℕ) : ℤ)) (b := n)
              (h := add_zero n) (h' := hC) a]
  | succ d ih =>
    have hlift : n + (r : ℤ) + (((d + 1 : ℕ) : ℤ)) =
        n + (r : ℤ) + (d : ℤ) + 1 := by push_cast; ring
    have hdeg_succ : n + (((d + 1 : ℕ) : ℤ)) + (r : ℤ) =
        n + (r : ℤ) + (((d + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [HodgeAtoms.ChernOperators.chernCapPow_succ_apply
      (F := k) (X := X) (L := ((Scheme.Modules.pullback f).obj M))
      (d := d) (k := n + (r : ℤ))
      (β := Eq.mp (congrArg (ChowGroup X) hdeg_succ)
        (HodgeAtoms.Chow.ChowGroup.flatPullback k f r a))]
    have hcomb : n + (((d + 1 : ℕ) : ℤ)) + (r : ℤ) =
        n + (r : ℤ) + (d : ℤ) + 1 := hdeg_succ.trans hlift
    rw [cast_trans hdeg_succ hlift]
    have h_a : n + (((d + 1 : ℕ) : ℤ)) = n + (d : ℤ) + 1 := by push_cast; ring
    let aY : ChowGroup Y (n + (d : ℤ) + 1) :=
      Eq.mp (congrArg (ChowGroup Y) h_a) a
    have hA : n + (((d + 1 : ℕ) : ℤ)) + (r : ℤ) =
        (n + (d : ℤ) + 1) + (r : ℤ) := by rw [h_a]
    have hAfp : Eq.mp (congrArg (ChowGroup X) hA)
        (HodgeAtoms.Chow.ChowGroup.flatPullback k f r a) =
        HodgeAtoms.Chow.ChowGroup.flatPullback k f r aY :=
      hcast_fp (a := n + (((d + 1 : ℕ) : ℤ))) (b := n + (d : ℤ) + 1)
        h_a hA a
    have hC : (n + (d : ℤ) + 1) + (r : ℤ) =
        (n + (r : ℤ) + (d : ℤ)) + 1 := by omega
    have hx : Eq.mp (congrArg (ChowGroup X) hcomb)
        (HodgeAtoms.Chow.ChowGroup.flatPullback k f r a) =
        Eq.mp (congrArg (ChowGroup X) hC)
          (HodgeAtoms.Chow.ChowGroup.flatPullback k f r aY) := by
      calc
        Eq.mp (congrArg (ChowGroup X) hcomb)
            (HodgeAtoms.Chow.ChowGroup.flatPullback k f r a)
            = Eq.mp (congrArg (ChowGroup X) (hA.trans hC))
                (HodgeAtoms.Chow.ChowGroup.flatPullback k f r a) :=
              eq_mp_congr _ _ _
        _ = Eq.mp (congrArg (ChowGroup X) hC)
              (Eq.mp (congrArg (ChowGroup X) hA)
                (HodgeAtoms.Chow.ChowGroup.flatPullback k f r a)) :=
              (cast_trans hA hC _).symm
        _ = Eq.mp (congrArg (ChowGroup X) hC)
              (HodgeAtoms.Chow.ChowGroup.flatPullback k f r aY) := by
              rw [hAfp]
    rw [hx]
    -- S1 at base degree `n + d`.
    have hc1 : n + (d : ℤ) + 1 + (r : ℤ) =
        n + (d : ℤ) + (r : ℤ) + 1 := by omega
    let b : ChowGroup Y (n + (d : ℤ)) :=
      HodgeAtoms.Chow.ChowGroup.chernCap k M (n := n + (d : ℤ)) aY
    let y : ChowGroup X (n + (d : ℤ) + (r : ℤ) + 1) :=
      Eq.mp (congrArg (ChowGroup X) hc1)
        (HodgeAtoms.Chow.ChowGroup.flatPullback k f r aY)
    have hS1 : HodgeAtoms.Chow.ChowGroup.chernCap k ((Scheme.Modules.pullback f).obj M)
        (n := n + (d : ℤ) + (r : ℤ)) y =
        HodgeAtoms.Chow.ChowGroup.flatPullback k f r b :=
      flatPullback_chernCap (k := k) f r M (n + (d : ℤ)) hc1 aY
    have hba : n + (d : ℤ) + (r : ℤ) = n + (r : ℤ) + (d : ℤ) := by ring
    have hba' : n + (d : ℤ) + (r : ℤ) + 1 =
        n + (r : ℤ) + (d : ℤ) + 1 := by omega
    have hxy : Eq.mp (congrArg (ChowGroup X) hba') y =
        Eq.mp (congrArg (ChowGroup X) hC)
          (HodgeAtoms.Chow.ChowGroup.flatPullback k f r aY) := by
      calc
        Eq.mp (congrArg (ChowGroup X) hba') y
            = Eq.mp (congrArg (ChowGroup X) (hc1.trans hba'))
                (HodgeAtoms.Chow.ChowGroup.flatPullback k f r aY) := by
              dsimp only [y]
              exact cast_trans hc1 hba' _
        _ = Eq.mp (congrArg (ChowGroup X) hC)
              (HodgeAtoms.Chow.ChowGroup.flatPullback k f r aY) :=
              eq_mp_congr _ _ _
    rw [← hxy]
    rw [← hcast_chern (a := n + (d : ℤ) + (r : ℤ))
      (b := n + (r : ℤ) + (d : ℤ)) hba hba' y]
    rw [hS1]
    -- The S1 output has degree `(n + d) + r`, while the induction hypothesis wants `n + r + d`.
    have hcastS1 : Eq.mp (congrArg (ChowGroup X) hba)
        (HodgeAtoms.Chow.ChowGroup.flatPullback k f r b) =
        Eq.mp (congrArg (ChowGroup X)
          (by omega : n + (d : ℤ) + (r : ℤ) = n + (r : ℤ) + (d : ℤ)))
          (HodgeAtoms.Chow.ChowGroup.flatPullback k f r b) :=
      eq_mp_congr _ _ _
    rw [hcastS1]
    rw [ih n b]
    -- Now compare the right-hand side with the successor formula.
    rw [HodgeAtoms.ChernOperators.chernCapPow_succ_apply
      (F := k) (X := Y) (L := M) (d := d) (k := n) (β := a)]

end HodgeAtoms.Stack
