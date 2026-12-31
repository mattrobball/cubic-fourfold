module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Basic

public section

namespace HodgeAtoms

/-- Step 2 (integral descent) of the Čech–de Rham totality argument, at the
level of integer values on small edges: from a family of subsets `U`, a type
`E` of small edges with endpoints `src`, `dst` and a predicate `inside`
saying which cover sets contain the edge (only the endpoint membership and
constancy along edges inside triple intersections are assumed, as stalks are
only locally constant), a chosen containing index per point and per small
edge, and integer triple values `zval` satisfying the quadruple Čech
relation, one builds overlap vertex values `B` with
`B k l x - B j l x + B j k x = -zval j k l x`, edge values
`A j e = B (edgeIdx e) j (dst e) - B (edgeIdx e) j (src e)` with
`A k e - A j e = B j k (dst e) - B j k (src e)`, and the local `dA` on a
triangle of three small edges with matching endpoints is independent of the
local index. -/
@[blueprint "cech_de_rham_edge_descent"]
theorem cechDeRham_edgeDescent {Y κ E : Type} (U : κ → Set Y)
    (src dst : E → Y) (inside : E → κ → Prop)
    (hinside : ∀ e i, inside e i → src e ∈ U i ∧ dst e ∈ U i)
    (ptIdx : Y → κ) (hpt : ∀ x, x ∈ U (ptIdx x))
    (edgeIdx : E → κ) (hedge : ∀ e, inside e (edgeIdx e))
    (zval : κ → κ → κ → Y → Int)
    (hquad : ∀ a b c d x, x ∈ U a → x ∈ U b → x ∈ U c → x ∈ U d →
      zval b c d x - zval a c d x + zval a b d x - zval a b c x = 0)
    (hconst : ∀ a b c e, inside e a → inside e b → inside e c →
      zval a b c (src e) = zval a b c (dst e)) :
    ∃ B : κ → κ → Y → Int, ∃ A : κ → E → Int,
      (∀ j k l x, x ∈ U j → x ∈ U k → x ∈ U l →
        B k l x - B j l x + B j k x = -zval j k l x) ∧
      (∀ j k e, inside e j → inside e k →
        A k e - A j e = B j k (dst e) - B j k (src e)) ∧
      (∀ j k e1 e2 e3, src e2 = dst e1 → src e3 = src e1 → dst e3 = dst e2 →
        inside e1 j → inside e1 k → inside e2 j → inside e2 k →
        inside e3 j → inside e3 k →
        A k e1 + A k e2 - A k e3 = A j e1 + A j e2 - A j e3) := by
  set B : κ → κ → Y → Int := fun j k x => -zval (ptIdx x) j k x with hB
  set A : κ → E → Int :=
    fun j e => B (edgeIdx e) j (dst e) - B (edgeIdx e) j (src e) with hA
  have hδB : ∀ j k l x, x ∈ U j → x ∈ U k → x ∈ U l →
      B k l x - B j l x + B j k x = -zval j k l x := by
    intro j k l x hj hk hl
    have h := hquad (ptIdx x) j k l x (hpt x) hj hk hl
    show -zval (ptIdx x) k l x - -zval (ptIdx x) j l x
      + -zval (ptIdx x) j k x = -zval j k l x
    omega
  have hδA : ∀ j k e, inside e j → inside e k →
      A k e - A j e = B j k (dst e) - B j k (src e) := by
    intro j k e hj hk
    have hs := hquad (ptIdx (src e)) (edgeIdx e) j k (src e) (hpt _)
      (hinside e (edgeIdx e) (hedge e)).1 (hinside e j hj).1 (hinside e k hk).1
    have ht := hquad (ptIdx (dst e)) (edgeIdx e) j k (dst e) (hpt _)
      (hinside e (edgeIdx e) (hedge e)).2 (hinside e j hj).2 (hinside e k hk).2
    have hc := hconst (edgeIdx e) j k e (hedge e) hj hk
    show (-zval (ptIdx (dst e)) (edgeIdx e) k (dst e)
        - -zval (ptIdx (src e)) (edgeIdx e) k (src e))
      - (-zval (ptIdx (dst e)) (edgeIdx e) j (dst e)
        - -zval (ptIdx (src e)) (edgeIdx e) j (src e))
      = -zval (ptIdx (dst e)) j k (dst e) - -zval (ptIdx (src e)) j k (src e)
    omega
  have htri : ∀ j k e1 e2 e3, src e2 = dst e1 → src e3 = src e1 →
      dst e3 = dst e2 →
      inside e1 j → inside e1 k → inside e2 j → inside e2 k →
      inside e3 j → inside e3 k →
      A k e1 + A k e2 - A k e3 = A j e1 + A j e2 - A j e3 := by
    intro j k e1 e2 e3 h12 h13 h23 hj1 hk1 hj2 hk2 hj3 hk3
    have i1 := hδA j k e1 hj1 hk1
    have i2 := hδA j k e2 hj2 hk2
    have i3 := hδA j k e3 hj3 hk3
    rw [h12] at i2
    rw [h13, h23] at i3
    omega
  exact ⟨B, A, hδB, hδA, htri⟩

end HodgeAtoms
