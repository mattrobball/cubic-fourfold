module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Node.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.Polynomial.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_charts
import Mathlib.Tactic.Ring

public noncomputable section

open TauCeti Polynomial

namespace HodgeAtoms.Stack

universe u

/-- The relation submodule of the two-generator presentation of the dual of the ideal of
the old section in `R = A[x,y]/(xy - ab)`: the relations `y e₁ + b e₂ = 0` and
`a e₁ + x e₂ = 0`. -/
noncomputable def nodeRelationSubmodule (A : Type u) [CommRing A] (a b : A) :
    Submodule (NodeAlgebra A (a * b)) (Fin 2 → NodeAlgebra A (a * b)) :=
  Submodule.span (NodeAlgebra A (a * b))
    { (fun i : Fin 2 =>
        if i = 0 then NodeAlgebra.coord (a * b) 1
        else algebraMap A (NodeAlgebra A (a * b)) b),
      (fun i : Fin 2 =>
        if i = 0 then algebraMap A (NodeAlgebra A (a * b)) a
        else NodeAlgebra.coord (a * b) 0) }

/-- The first chart of the two-generator model of the node: setting `e₁ = 1` gives
`Spec (NodeAlgebra A a)`, with map `R → NodeAlgebra A a` underlying `nodeChartMap₀`
(`x ↦ coord 0`, `y ↦ b * coord 1`) and `e₂ ↦ -coord 1`. -/
theorem twoGeneratorNode_chartZero (A : Type u) [CommRing A] (a b : A) :
    ∃ e : (SymmetricAlgebra (NodeAlgebra A (a * b))
        ((Fin 2 → NodeAlgebra A (a * b)) ⧸ nodeRelationSubmodule A a b) ⧸
        Ideal.span {(SymmetricAlgebra.ι (NodeAlgebra A (a * b)) _
          (Submodule.mkQ (nodeRelationSubmodule A a b) (Pi.single 0 1))) - 1}) ≃ₐ[A]
        NodeAlgebra A a,
      e (algebraMap (NodeAlgebra A (a * b)) _
          (NodeAlgebra.coord (a * b) 0)) = NodeAlgebra.coord a 0 ∧
      e (algebraMap (NodeAlgebra A (a * b)) _
          (NodeAlgebra.coord (a * b) 1)) =
        algebraMap A (NodeAlgebra A a) b * NodeAlgebra.coord a 1 ∧
      e (Ideal.Quotient.mk _
          (SymmetricAlgebra.ι (NodeAlgebra A (a * b)) _
            (Submodule.mkQ (nodeRelationSubmodule A a b) (Pi.single 0 1)))) = 1 ∧
      e (Ideal.Quotient.mk _
          (SymmetricAlgebra.ι (NodeAlgebra A (a * b)) _
            (Submodule.mkQ (nodeRelationSubmodule A a b) (Pi.single 1 1)))) =
        -NodeAlgebra.coord a 1 := by
  let R0 := NodeAlgebra A (a * b)
  let x0 : R0 := NodeAlgebra.coord (a * b) 0
  let x1 : R0 := NodeAlgebra.coord (a * b) 1
  let r1 : Fin 2 → R0 := fun i =>
    if i = 0 then x1 else algebraMap A R0 b
  let r2 : Fin 2 → R0 := fun i =>
    if i = 0 then algebraMap A R0 a else x0
  let L : Submodule R0 (Fin 2 → R0) := nodeRelationSubmodule A a b
  let Q := (Fin 2 → R0) ⧸ L
  let e0 : Q := Submodule.mkQ L (Pi.single 0 1)
  let e1 : Q := Submodule.mkQ L (Pi.single 1 1)
  let I : Ideal (SymmetricAlgebra R0 Q) :=
    Ideal.span {SymmetricAlgebra.ι R0 Q e0 - 1}
  let J : Ideal (Polynomial R0) := twoGenChartIdeal R0 L 0 1
  let B := Polynomial R0 ⧸ J
  let qB : Polynomial R0 →+* B := Ideal.Quotient.mk J
  let φ0 : R0 →ₐ[A] NodeAlgebra A a :=
    NodeAlgebra.lift (a * b) (NodeAlgebra.coord a 0)
      (algebraMap A (NodeAlgebra A a) b * NodeAlgebra.coord a 1)
      (by
        rw [← mul_assoc, mul_comm (NodeAlgebra.coord a 0) (algebraMap A _ b),
          mul_assoc, NodeAlgebra.coord_zero_mul_coord_one, ← map_mul, mul_comm])
  let polyToNode : Polynomial R0 →+* NodeAlgebra A a :=
    Polynomial.eval₂RingHom φ0.toRingHom (-NodeAlgebra.coord a 1)
  have hpoly_comm : ∀ r : A,
      polyToNode (algebraMap A (Polynomial R0) r) =
        algebraMap A (NodeAlgebra A a) r := by
    intro r
    rw [IsScalarTower.algebraMap_apply A R0 (Polynomial R0) r,
      Polynomial.algebraMap_eq]
    change Polynomial.eval₂ φ0.toRingHom (-NodeAlgebra.coord a 1)
      (Polynomial.C (algebraMap A R0 r)) = algebraMap A (NodeAlgebra A a) r
    rw [Polynomial.eval₂_C]
    exact φ0.commutes r
  let polyToNodeA : Polynomial R0 →ₐ[A] NodeAlgebra A a :=
    { toRingHom := polyToNode, commutes' := hpoly_comm }
  have hφ0_x0 : φ0 x0 = NodeAlgebra.coord a 0 :=
    NodeAlgebra.lift_coord_zero _ _ _ _
  have hφ0_x1 : φ0 x1 = algebraMap A (NodeAlgebra A a) b * NodeAlgebra.coord a 1 :=
    NodeAlgebra.lift_coord_one _ _ _ _
  have hpoly_C : ∀ r : R0, polyToNode (Polynomial.C r) = φ0 r := by
    intro r
    change Polynomial.eval₂ φ0.toRingHom (-NodeAlgebra.coord a 1) (Polynomial.C r) = φ0 r
    rw [Polynomial.eval₂_C]
    rfl
  have hpoly_X : polyToNode Polynomial.X = -NodeAlgebra.coord a 1 := by
    change Polynomial.eval₂ φ0.toRingHom (-NodeAlgebra.coord a 1) Polynomial.X =
      -NodeAlgebra.coord a 1
    rw [Polynomial.eval₂_X]
  have hp1 : polyToNode (Polynomial.C x1 +
      Polynomial.C (algebraMap A R0 b) * Polynomial.X) = 0 := by
    change Polynomial.eval₂ φ0.toRingHom (-NodeAlgebra.coord a 1)
      (Polynomial.C x1 + Polynomial.C (algebraMap A R0 b) * Polynomial.X) = 0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    rw [show φ0.toRingHom x1 = algebraMap A (NodeAlgebra A a) b * NodeAlgebra.coord a 1 from
      hφ0_x1]
    rw [show φ0.toRingHom (algebraMap A R0 b) = algebraMap A (NodeAlgebra A a) b from
      φ0.commutes b]
    ring
  have hp2 : polyToNode (Polynomial.C (algebraMap A R0 a) +
      Polynomial.C x0 * Polynomial.X) = 0 := by
    change Polynomial.eval₂ φ0.toRingHom (-NodeAlgebra.coord a 1)
      (Polynomial.C (algebraMap A R0 a) + Polynomial.C x0 * Polynomial.X) = 0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    rw [show φ0.toRingHom x0 = NodeAlgebra.coord a 0 from hφ0_x0]
    rw [show φ0.toRingHom (algebraMap A R0 a) = algebraMap A (NodeAlgebra A a) a from
      φ0.commutes a]
    rw [← NodeAlgebra.coord_zero_mul_coord_one a]
    ring
  have hlin_span : ∀ r : Fin 2 → R0,
      r ∈ nodeRelationSubmodule A a b →
      polyToNode (Polynomial.C (r 0) + Polynomial.C (r 1) * Polynomial.X) = 0 := by
    intro r hr
    change r ∈ Submodule.span R0 ({r1, r2} : Set (Fin 2 → R0)) at hr
    induction hr using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact hp1
      · exact hp2
    | zero => simp
    | add y z hy hz ihy ihz =>
      have hsplit : Polynomial.C ((y + z) 0) + Polynomial.C ((y + z) 1) * Polynomial.X =
          (Polynomial.C (y 0) + Polynomial.C (y 1) * Polynomial.X) +
          (Polynomial.C (z 0) + Polynomial.C (z 1) * Polynomial.X) := by
        simp only [Pi.add_apply, map_add, add_mul]
        ring
      rw [hsplit, map_add, ihy, ihz, add_zero]
    | smul c y hy ihy =>
      have hsplit : Polynomial.C ((c • y) 0) + Polynomial.C ((c • y) 1) * Polynomial.X =
          Polynomial.C c * (Polynomial.C (y 0) + Polynomial.C (y 1) * Polynomial.X) := by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_add, mul_assoc]
      rw [hsplit, map_mul, ihy, mul_zero]
  have hkillJ : ∀ p ∈ J, polyToNodeA p = 0 := by
    have hle : J ≤ RingHom.ker polyToNode := by
      change twoGenChartIdeal R0 L 0 1 ≤ RingHom.ker polyToNode
      rw [twoGenChartIdeal_le_iff]
      intro r
      exact hlin_span (r : Fin 2 → R0) r.2
    intro p hp
    exact RingHom.mem_ker.mp (hle hp)
  let F : B →ₐ[A] NodeAlgebra A a := Ideal.Quotient.liftₐ J polyToNodeA hkillJ
  -- inverse map
  have hrel1 : qB (Polynomial.C x1 + Polynomial.C (algebraMap A R0 b) *
      Polynomial.X) = 0 := by
    have hr1 : r1 ∈ L := by
      refine Submodule.subset_span ?_
      left
      funext i
      by_cases hi : i = 0 <;> simp [r1, hi, x1] <;> rfl
    have hmem : Polynomial.C x1 + Polynomial.C (algebraMap A R0 b) * Polynomial.X ∈ J := by
      have h := twoGenChartIdeal_mem_generator R0 L 0 1 ⟨r1, hr1⟩
      change _ ∈ twoGenChartIdeal R0 L 0 1 at h
      simpa [r1, x1] using h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hrel2 : qB (Polynomial.C (algebraMap A R0 a) +
      Polynomial.C x0 * Polynomial.X) = 0 := by
    have hr2 : r2 ∈ L := by
      refine Submodule.subset_span ?_
      right
      funext i
      by_cases hi : i = 0 <;> simp [r2, hi, x0] <;> rfl
    have hmem : Polynomial.C (algebraMap A R0 a) +
        Polynomial.C x0 * Polynomial.X ∈ J := by
      have h := twoGenChartIdeal_mem_generator R0 L 0 1 ⟨r2, hr2⟩
      change _ ∈ twoGenChartIdeal R0 L 0 1 at h
      simpa [r2, x0] using h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hscalar_B : ∀ r : R0, algebraMap R0 B r = qB (Polynomial.C r) := by
    intro r
    rw [← Polynomial.algebraMap_eq]
    rfl
  have hscalarA_B : ∀ r : A,
      algebraMap A B r = qB (Polynomial.C (algebraMap A R0 r)) := by
    intro r
    change qB (algebraMap A (Polynomial R0) r) =
      qB (Polynomial.C (algebraMap A R0 r))
    rw [IsScalarTower.algebraMap_apply A R0 (Polynomial R0) r, Polynomial.algebraMap_eq]
  have hxy : qB (Polynomial.C x0) * qB (-Polynomial.X) =
      algebraMap A B a := by
    have hrel2' := hrel2
    rw [map_add, map_mul] at hrel2'
    have h1 : qB (Polynomial.C (algebraMap A R0 a)) =
        - (qB (Polynomial.C x0) * qB Polynomial.X) := by
      have := congrArg (fun z => z - qB (Polynomial.C x0) * qB Polynomial.X) hrel2'
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    calc qB (Polynomial.C x0) * qB (-Polynomial.X)
        = - (qB (Polynomial.C x0) * qB Polynomial.X) := by
            rw [map_neg]
            ring
      _ = qB (Polynomial.C (algebraMap A R0 a)) := h1.symm
      _ = algebraMap A B a := hscalarA_B a
  let G : NodeAlgebra A a →ₐ[A] B :=
    NodeAlgebra.lift (R := A) a (qB (Polynomial.C x0)) (qB (-Polynomial.X)) hxy
  have hFG_node : F.comp G = AlgHom.id A (NodeAlgebra A a) := by
    apply NodeAlgebra.hom_ext a
    · change F (G (NodeAlgebra.coord a 0)) = NodeAlgebra.coord a 0
      rw [show G (NodeAlgebra.coord a 0) = qB (Polynomial.C x0) from
        NodeAlgebra.lift_coord_zero _ _ _ _]
      change polyToNodeA (Polynomial.C x0) = NodeAlgebra.coord a 0
      change polyToNode (Polynomial.C x0) = NodeAlgebra.coord a 0
      rw [hpoly_C x0]
      exact hφ0_x0
    · change F (G (NodeAlgebra.coord a 1)) = NodeAlgebra.coord a 1
      rw [show G (NodeAlgebra.coord a 1) = qB (-Polynomial.X) from
        NodeAlgebra.lift_coord_one _ _ _ _]
      change polyToNodeA (-Polynomial.X) = NodeAlgebra.coord a 1
      change polyToNode (-Polynomial.X) = NodeAlgebra.coord a 1
      rw [show polyToNode (-Polynomial.X) = -(-NodeAlgebra.coord a 1) by
        rw [map_neg, hpoly_X]]
      ring
  let CtoB : R0 →ₐ[A] B :=
    { toRingHom := qB.comp Polynomial.C
      commutes' := by
        intro r
        exact (hscalarA_B r).symm }
  have hGφ0 : G.comp φ0 = CtoB := by
    apply NodeAlgebra.hom_ext (a * b)
    · change G (φ0 (NodeAlgebra.coord (a * b) 0)) =
        CtoB (NodeAlgebra.coord (a * b) 0)
      rw [hφ0_x0]
      rw [show G (NodeAlgebra.coord a 0) = qB (Polynomial.C x0) from
        NodeAlgebra.lift_coord_zero _ _ _ _]
      change qB (Polynomial.C x0) = qB (Polynomial.C x0)
      rfl
    · change G (φ0 (NodeAlgebra.coord (a * b) 1)) =
        CtoB (NodeAlgebra.coord (a * b) 1)
      rw [hφ0_x1, map_mul, G.commutes b]
      rw [show G (NodeAlgebra.coord a 1) = qB (-Polynomial.X) from
        NodeAlgebra.lift_coord_one _ _ _ _]
      change algebraMap A B b * qB (-Polynomial.X) =
        qB (Polynomial.C (NodeAlgebra.coord (a * b) 1))
      have hrel1' := hrel1
      rw [map_add, map_mul] at hrel1'
      have hb : algebraMap A B b = qB (Polynomial.C (algebraMap A R0 b)) :=
        hscalarA_B b
      rw [hb]
      rw [map_neg]
      have hx : qB (Polynomial.C x1) =
          - (qB (Polynomial.C (algebraMap A R0 b)) * qB Polynomial.X) := by
        have := congrArg (fun z => z - qB (Polynomial.C (algebraMap A R0 b)) * qB Polynomial.X)
          hrel1'
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
      change qB (Polynomial.C (algebraMap A R0 b)) * (-qB Polynomial.X) =
        qB (Polynomial.C x1)
      rw [hx]
      ring
  have hG_qB_C : ∀ r : R0, G (φ0 r) = qB (Polynomial.C r) := by
    intro r
    have h := AlgHom.congr_fun hGφ0 r
    change G (φ0 r) = CtoB r at h
    change G (φ0 r) = qB (Polynomial.C r) at h
    exact h
  have hGF_poly : (G.comp F).toRingHom.comp qB = qB := by
    apply Polynomial.ringHom_ext
    · intro r
      change G (F (qB (Polynomial.C r))) = qB (Polynomial.C r)
      change G (polyToNodeA (Polynomial.C r)) = qB (Polynomial.C r)
      rw [show polyToNodeA (Polynomial.C r) = φ0 r from hpoly_C r]
      exact hG_qB_C r
    · change G (F (qB Polynomial.X)) = qB Polynomial.X
      change G (polyToNodeA Polynomial.X) = qB Polynomial.X
      rw [show polyToNodeA Polynomial.X = -NodeAlgebra.coord a 1 from hpoly_X]
      rw [map_neg, show G (NodeAlgebra.coord a 1) = qB (-Polynomial.X) from
        NodeAlgebra.lift_coord_one _ _ _ _]
      rw [map_neg, neg_neg]
  have hGF : G.comp F = AlgHom.id A B := by
    apply AlgHom.ext
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact RingHom.congr_fun hGF_poly p
  let ePoly : B ≃ₐ[A] NodeAlgebra A a := AlgEquiv.ofAlgHom F G hFG_node hGF
  -- compose with the chart isomorphism
  let eChart : (SymmetricAlgebra R0 Q ⧸ I) ≃ₐ[R0] B :=
    twoGenChartEquiv R0 L 0 1 (by decide)
  let eChartA : (SymmetricAlgebra R0 Q ⧸ I) ≃ₐ[A] B := eChart.restrictScalars A
  let e : (SymmetricAlgebra R0 Q ⧸ I) ≃ₐ[A] NodeAlgebra A a :=
    eChartA.trans ePoly
  have he_R0 : ∀ r : R0,
      e (algebraMap R0 (SymmetricAlgebra R0 Q ⧸ I) r) = φ0 r := by
    intro r
    change ePoly (eChart (algebraMap R0 (SymmetricAlgebra R0 Q ⧸ I) r)) = φ0 r
    rw [eChart.commutes r]
    have hB : algebraMap R0 B r = qB (Polynomial.C r) := hscalar_B r
    rw [hB]
    change F (qB (Polynomial.C r)) = φ0 r
    change polyToNodeA (Polynomial.C r) = φ0 r
    rw [show polyToNodeA (Polynomial.C r) = φ0 r from hpoly_C r]
  have he_mk0 : e (Ideal.Quotient.mk I (SymmetricAlgebra.ι R0 Q e0)) = 1 := by
    have hw := twoGenChartEquiv_mk_mkQ R0 L 0 1 (by decide) (Pi.single 0 1)
    change ePoly (eChart (Ideal.Quotient.mk I
      (SymmetricAlgebra.ι R0 Q (Submodule.mkQ L (Pi.single 0 1))))) = 1
    rw [hw]
    have h1 : (Pi.single 0 1 : Fin 2 → R0) 0 = 1 := by simp
    have h2 : (Pi.single 0 1 : Fin 2 → R0) 1 = 0 := by simp
    rw [h1, h2]
    change ePoly (qB (Polynomial.C 1 + Polynomial.C 0 * Polynomial.X)) = 1
    simp only [map_zero, zero_mul, add_zero, Polynomial.C_1]
    change ePoly (qB 1) = 1
    rw [show qB 1 = 1 from map_one qB]
    exact map_one ePoly
  have he_mk1 : e (Ideal.Quotient.mk I (SymmetricAlgebra.ι R0 Q e1)) =
      -NodeAlgebra.coord a 1 := by
    have hw := twoGenChartEquiv_mk_mkQ R0 L 0 1 (by decide) (Pi.single 1 1)
    change ePoly (eChart (Ideal.Quotient.mk I
      (SymmetricAlgebra.ι R0 Q (Submodule.mkQ L (Pi.single 1 1))))) = _
    rw [hw]
    have h1 : (Pi.single 1 1 : Fin 2 → R0) 0 = 0 := by simp
    have h2 : (Pi.single 1 1 : Fin 2 → R0) 1 = 1 := by simp
    rw [h1, h2]
    change ePoly (qB (Polynomial.C 0 + Polynomial.C 1 * Polynomial.X)) = _
    simp only [map_zero, zero_add, Polynomial.C_1, one_mul]
    change ePoly (qB Polynomial.X) = -NodeAlgebra.coord a 1
    change F (qB Polynomial.X) = -NodeAlgebra.coord a 1
    change polyToNodeA Polynomial.X = -NodeAlgebra.coord a 1
    rw [show polyToNodeA Polynomial.X = -NodeAlgebra.coord a 1 from hpoly_X]
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · have h := he_R0 (NodeAlgebra.coord (a * b) 0)
    change e (algebraMap R0 _ x0) = NodeAlgebra.coord a 0
    rw [h, hφ0_x0]
  · have h := he_R0 (NodeAlgebra.coord (a * b) 1)
    change e (algebraMap R0 _ x1) = algebraMap A (NodeAlgebra A a) b * NodeAlgebra.coord a 1
    rw [h, hφ0_x1]
  · exact he_mk0
  · exact he_mk1

/-- The second chart of the two-generator model of the node: setting `e₂ = 1` gives
`Spec (NodeAlgebra A b)`, with map `R → NodeAlgebra A b` underlying `nodeChartMap₁`
(`x ↦ a * coord 1`, `y ↦ coord 0`) and `e₁ ↦ -coord 1`. -/
theorem twoGeneratorNode_chartOne (A : Type u) [CommRing A] (a b : A) :
    ∃ e : (SymmetricAlgebra (NodeAlgebra A (a * b))
        ((Fin 2 → NodeAlgebra A (a * b)) ⧸ nodeRelationSubmodule A a b) ⧸
        Ideal.span {(SymmetricAlgebra.ι (NodeAlgebra A (a * b)) _
          (Submodule.mkQ (nodeRelationSubmodule A a b) (Pi.single 1 1))) - 1}) ≃ₐ[A]
        NodeAlgebra A b,
      e (algebraMap (NodeAlgebra A (a * b)) _
          (NodeAlgebra.coord (a * b) 0)) =
        algebraMap A (NodeAlgebra A b) a * NodeAlgebra.coord b 1 ∧
      e (algebraMap (NodeAlgebra A (a * b)) _
          (NodeAlgebra.coord (a * b) 1)) = NodeAlgebra.coord b 0 ∧
      e (Ideal.Quotient.mk _
          (SymmetricAlgebra.ι (NodeAlgebra A (a * b)) _
            (Submodule.mkQ (nodeRelationSubmodule A a b) (Pi.single 0 1)))) =
        -NodeAlgebra.coord b 1 ∧
      e (Ideal.Quotient.mk _
          (SymmetricAlgebra.ι (NodeAlgebra A (a * b)) _
            (Submodule.mkQ (nodeRelationSubmodule A a b) (Pi.single 1 1)))) = 1 := by
  let R0 := NodeAlgebra A (a * b)
  let x0 : R0 := NodeAlgebra.coord (a * b) 0
  let x1 : R0 := NodeAlgebra.coord (a * b) 1
  let r1 : Fin 2 → R0 := fun i =>
    if i = 0 then x1 else algebraMap A R0 b
  let r2 : Fin 2 → R0 := fun i =>
    if i = 0 then algebraMap A R0 a else x0
  let L : Submodule R0 (Fin 2 → R0) := nodeRelationSubmodule A a b
  let Q := (Fin 2 → R0) ⧸ L
  let e0 : Q := Submodule.mkQ L (Pi.single 0 1)
  let e1 : Q := Submodule.mkQ L (Pi.single 1 1)
  let I : Ideal (SymmetricAlgebra R0 Q) :=
    Ideal.span {SymmetricAlgebra.ι R0 Q e1 - 1}
  let J : Ideal (Polynomial R0) := twoGenChartIdeal R0 L 1 0
  let B := Polynomial R0 ⧸ J
  let qB : Polynomial R0 →+* B := Ideal.Quotient.mk J
  let φ1 : R0 →ₐ[A] NodeAlgebra A b :=
    NodeAlgebra.lift (a * b)
      (algebraMap A (NodeAlgebra A b) a * NodeAlgebra.coord b 1)
      (NodeAlgebra.coord b 0)
      (by
        rw [mul_assoc, mul_comm (NodeAlgebra.coord b 1) (NodeAlgebra.coord b 0),
          NodeAlgebra.coord_zero_mul_coord_one, ← map_mul])
  let polyToNode : Polynomial R0 →+* NodeAlgebra A b :=
    Polynomial.eval₂RingHom φ1.toRingHom (-NodeAlgebra.coord b 1)
  have hpoly_comm : ∀ r : A,
      polyToNode (algebraMap A (Polynomial R0) r) =
        algebraMap A (NodeAlgebra A b) r := by
    intro r
    rw [IsScalarTower.algebraMap_apply A R0 (Polynomial R0) r,
      Polynomial.algebraMap_eq]
    change Polynomial.eval₂ φ1.toRingHom (-NodeAlgebra.coord b 1)
      (Polynomial.C (algebraMap A R0 r)) = algebraMap A (NodeAlgebra A b) r
    rw [Polynomial.eval₂_C]
    exact φ1.commutes r
  let polyToNodeA : Polynomial R0 →ₐ[A] NodeAlgebra A b :=
    { toRingHom := polyToNode, commutes' := hpoly_comm }
  have hφ1_x0 : φ1 x0 = algebraMap A (NodeAlgebra A b) a * NodeAlgebra.coord b 1 :=
    NodeAlgebra.lift_coord_zero _ _ _ _
  have hφ1_x1 : φ1 x1 = NodeAlgebra.coord b 0 :=
    NodeAlgebra.lift_coord_one _ _ _ _
  have hpoly_C : ∀ r : R0, polyToNode (Polynomial.C r) = φ1 r := by
    intro r
    change Polynomial.eval₂ φ1.toRingHom (-NodeAlgebra.coord b 1) (Polynomial.C r) = φ1 r
    rw [Polynomial.eval₂_C]
    rfl
  have hpoly_X : polyToNode Polynomial.X = -NodeAlgebra.coord b 1 := by
    change Polynomial.eval₂ φ1.toRingHom (-NodeAlgebra.coord b 1) Polynomial.X =
      -NodeAlgebra.coord b 1
    rw [Polynomial.eval₂_X]
  have hp1 : polyToNode (Polynomial.C (algebraMap A R0 b) +
      Polynomial.C x1 * Polynomial.X) = 0 := by
    change Polynomial.eval₂ φ1.toRingHom (-NodeAlgebra.coord b 1)
      (Polynomial.C (algebraMap A R0 b) + Polynomial.C x1 * Polynomial.X) = 0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    rw [show φ1.toRingHom x1 = NodeAlgebra.coord b 0 from hφ1_x1]
    rw [show φ1.toRingHom (algebraMap A R0 b) = algebraMap A (NodeAlgebra A b) b from
      φ1.commutes b]
    rw [← NodeAlgebra.coord_zero_mul_coord_one b]
    ring
  have hp2 : polyToNode (Polynomial.C x0 +
      Polynomial.C (algebraMap A R0 a) * Polynomial.X) = 0 := by
    change Polynomial.eval₂ φ1.toRingHom (-NodeAlgebra.coord b 1)
      (Polynomial.C x0 + Polynomial.C (algebraMap A R0 a) * Polynomial.X) = 0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    rw [show φ1.toRingHom x0 = algebraMap A (NodeAlgebra A b) a * NodeAlgebra.coord b 1 from
      hφ1_x0]
    rw [show φ1.toRingHom (algebraMap A R0 a) = algebraMap A (NodeAlgebra A b) a from
      φ1.commutes a]
    ring
  have hlin_span : ∀ r : Fin 2 → R0,
      r ∈ nodeRelationSubmodule A a b →
      polyToNode (Polynomial.C (r 1) + Polynomial.C (r 0) * Polynomial.X) = 0 := by
    intro r hr
    change r ∈ Submodule.span R0 ({r1, r2} : Set (Fin 2 → R0)) at hr
    induction hr using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · simpa [r1] using hp1
      · simpa [r2] using hp2
    | zero => simp
    | add y z hy hz ihy ihz =>
      have hsplit : Polynomial.C ((y + z) 1) + Polynomial.C ((y + z) 0) * Polynomial.X =
          (Polynomial.C (y 1) + Polynomial.C (y 0) * Polynomial.X) +
          (Polynomial.C (z 1) + Polynomial.C (z 0) * Polynomial.X) := by
        simp only [Pi.add_apply, map_add, add_mul]
        ring
      rw [hsplit, map_add, ihy, ihz, add_zero]
    | smul c y hy ihy =>
      have hsplit : Polynomial.C ((c • y) 1) + Polynomial.C ((c • y) 0) * Polynomial.X =
          Polynomial.C c * (Polynomial.C (y 1) + Polynomial.C (y 0) * Polynomial.X) := by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_add, mul_assoc]
      rw [hsplit, map_mul, ihy, mul_zero]
  have hkillJ : ∀ p ∈ J, polyToNodeA p = 0 := by
    have hle : J ≤ RingHom.ker polyToNode := by
      change twoGenChartIdeal R0 L 1 0 ≤ RingHom.ker polyToNode
      rw [twoGenChartIdeal_le_iff]
      intro r
      exact hlin_span (r : Fin 2 → R0) r.2
    intro p hp
    exact RingHom.mem_ker.mp (hle hp)
  let F : B →ₐ[A] NodeAlgebra A b := Ideal.Quotient.liftₐ J polyToNodeA hkillJ
  have hrel1 : qB (Polynomial.C (algebraMap A R0 b) +
      Polynomial.C x1 * Polynomial.X) = 0 := by
    have hr1 : r1 ∈ L := by
      refine Submodule.subset_span ?_
      left
      funext i
      by_cases hi : i = 0 <;> simp [r1, hi, x1] <;> rfl
    have hmem : Polynomial.C (algebraMap A R0 b) +
        Polynomial.C x1 * Polynomial.X ∈ J := by
      have h := twoGenChartIdeal_mem_generator R0 L 1 0 ⟨r1, hr1⟩
      change _ ∈ twoGenChartIdeal R0 L 1 0 at h
      simpa [r1, x1] using h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hrel2 : qB (Polynomial.C x0 +
      Polynomial.C (algebraMap A R0 a) * Polynomial.X) = 0 := by
    have hr2 : r2 ∈ L := by
      refine Submodule.subset_span ?_
      right
      funext i
      by_cases hi : i = 0 <;> simp [r2, hi, x0] <;> rfl
    have hmem : Polynomial.C x0 +
        Polynomial.C (algebraMap A R0 a) * Polynomial.X ∈ J := by
      have h := twoGenChartIdeal_mem_generator R0 L 1 0 ⟨r2, hr2⟩
      change _ ∈ twoGenChartIdeal R0 L 1 0 at h
      simpa [r2, x0] using h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hscalar_B : ∀ r : R0, algebraMap R0 B r = qB (Polynomial.C r) := by
    intro r
    rw [← Polynomial.algebraMap_eq]
    rfl
  have hscalarA_B : ∀ r : A,
      algebraMap A B r = qB (Polynomial.C (algebraMap A R0 r)) := by
    intro r
    change qB (algebraMap A (Polynomial R0) r) =
      qB (Polynomial.C (algebraMap A R0 r))
    rw [IsScalarTower.algebraMap_apply A R0 (Polynomial R0) r, Polynomial.algebraMap_eq]
  have hxy : qB (Polynomial.C x1) * qB (-Polynomial.X) =
      algebraMap A B b := by
    have hrel1' := hrel1
    rw [map_add, map_mul] at hrel1'
    have h1 : qB (Polynomial.C (algebraMap A R0 b)) =
        - (qB (Polynomial.C x1) * qB Polynomial.X) := by
      have := congrArg (fun z => z - qB (Polynomial.C x1) * qB Polynomial.X) hrel1'
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    calc qB (Polynomial.C x1) * qB (-Polynomial.X)
        = - (qB (Polynomial.C x1) * qB Polynomial.X) := by
            rw [map_neg]
            ring
      _ = qB (Polynomial.C (algebraMap A R0 b)) := h1.symm
      _ = algebraMap A B b := hscalarA_B b
  let G : NodeAlgebra A b →ₐ[A] B :=
    NodeAlgebra.lift (R := A) b (qB (Polynomial.C x1)) (qB (-Polynomial.X)) hxy
  have hFG_node : F.comp G = AlgHom.id A (NodeAlgebra A b) := by
    apply NodeAlgebra.hom_ext b
    · change F (G (NodeAlgebra.coord b 0)) = NodeAlgebra.coord b 0
      rw [show G (NodeAlgebra.coord b 0) = qB (Polynomial.C x1) from
        NodeAlgebra.lift_coord_zero _ _ _ _]
      change polyToNodeA (Polynomial.C x1) = NodeAlgebra.coord b 0
      change polyToNode (Polynomial.C x1) = NodeAlgebra.coord b 0
      rw [hpoly_C x1]
      exact hφ1_x1
    · change F (G (NodeAlgebra.coord b 1)) = NodeAlgebra.coord b 1
      rw [show G (NodeAlgebra.coord b 1) = qB (-Polynomial.X) from
        NodeAlgebra.lift_coord_one _ _ _ _]
      change polyToNodeA (-Polynomial.X) = NodeAlgebra.coord b 1
      change polyToNode (-Polynomial.X) = NodeAlgebra.coord b 1
      rw [show polyToNode (-Polynomial.X) = -(-NodeAlgebra.coord b 1) by
        rw [map_neg, hpoly_X]]
      ring
  let CtoB : R0 →ₐ[A] B :=
    { toRingHom := qB.comp Polynomial.C
      commutes' := by
        intro r
        exact (hscalarA_B r).symm }
  have hGφ1 : G.comp φ1 = CtoB := by
    apply NodeAlgebra.hom_ext (a * b)
    · change G (φ1 (NodeAlgebra.coord (a * b) 0)) =
        CtoB (NodeAlgebra.coord (a * b) 0)
      rw [hφ1_x0, map_mul, G.commutes a]
      rw [show G (NodeAlgebra.coord b 1) = qB (-Polynomial.X) from
        NodeAlgebra.lift_coord_one _ _ _ _]
      change algebraMap A B a * qB (-Polynomial.X) =
        qB (Polynomial.C (NodeAlgebra.coord (a * b) 0))
      have hrel2' := hrel2
      rw [map_add, map_mul] at hrel2'
      have ha : algebraMap A B a = qB (Polynomial.C (algebraMap A R0 a)) :=
        hscalarA_B a
      rw [ha]
      rw [map_neg]
      have hx : qB (Polynomial.C x0) =
          - (qB (Polynomial.C (algebraMap A R0 a)) * qB Polynomial.X) := by
        have := congrArg (fun z => z - qB (Polynomial.C (algebraMap A R0 a)) * qB Polynomial.X)
          hrel2'
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
      change qB (Polynomial.C (algebraMap A R0 a)) * (-qB Polynomial.X) =
        qB (Polynomial.C x0)
      rw [hx]
      ring
    · change G (φ1 (NodeAlgebra.coord (a * b) 1)) =
        CtoB (NodeAlgebra.coord (a * b) 1)
      rw [hφ1_x1]
      rw [show G (NodeAlgebra.coord b 0) = qB (Polynomial.C x1) from
        NodeAlgebra.lift_coord_zero _ _ _ _]
      change qB (Polynomial.C x1) = qB (Polynomial.C x1)
      rfl
  have hG_qB_C : ∀ r : R0, G (φ1 r) = qB (Polynomial.C r) := by
    intro r
    have h := AlgHom.congr_fun hGφ1 r
    change G (φ1 r) = CtoB r at h
    change G (φ1 r) = qB (Polynomial.C r) at h
    exact h
  have hGF_poly : (G.comp F).toRingHom.comp qB = qB := by
    apply Polynomial.ringHom_ext
    · intro r
      change G (F (qB (Polynomial.C r))) = qB (Polynomial.C r)
      change G (polyToNodeA (Polynomial.C r)) = qB (Polynomial.C r)
      rw [show polyToNodeA (Polynomial.C r) = φ1 r from hpoly_C r]
      exact hG_qB_C r
    · change G (F (qB Polynomial.X)) = qB Polynomial.X
      change G (polyToNodeA Polynomial.X) = qB Polynomial.X
      rw [show polyToNodeA Polynomial.X = -NodeAlgebra.coord b 1 from hpoly_X]
      rw [map_neg, show G (NodeAlgebra.coord b 1) = qB (-Polynomial.X) from
        NodeAlgebra.lift_coord_one _ _ _ _]
      rw [map_neg, neg_neg]
  have hGF : G.comp F = AlgHom.id A B := by
    apply AlgHom.ext
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact RingHom.congr_fun hGF_poly p
  let ePoly : B ≃ₐ[A] NodeAlgebra A b := AlgEquiv.ofAlgHom F G hFG_node hGF
  let eChart : (SymmetricAlgebra R0 Q ⧸ I) ≃ₐ[R0] B :=
    twoGenChartEquiv R0 L 1 0 (by decide)
  let eChartA : (SymmetricAlgebra R0 Q ⧸ I) ≃ₐ[A] B := eChart.restrictScalars A
  let e : (SymmetricAlgebra R0 Q ⧸ I) ≃ₐ[A] NodeAlgebra A b :=
    eChartA.trans ePoly
  have he_R0 : ∀ r : R0,
      e (algebraMap R0 (SymmetricAlgebra R0 Q ⧸ I) r) = φ1 r := by
    intro r
    change ePoly (eChart (algebraMap R0 (SymmetricAlgebra R0 Q ⧸ I) r)) = φ1 r
    rw [eChart.commutes r]
    have hB : algebraMap R0 B r = qB (Polynomial.C r) := hscalar_B r
    rw [hB]
    change F (qB (Polynomial.C r)) = φ1 r
    change polyToNodeA (Polynomial.C r) = φ1 r
    rw [show polyToNodeA (Polynomial.C r) = φ1 r from hpoly_C r]
  have he_mk0 : e (Ideal.Quotient.mk I (SymmetricAlgebra.ι R0 Q e0)) =
      -NodeAlgebra.coord b 1 := by
    have hw := twoGenChartEquiv_mk_mkQ R0 L 1 0 (by decide) (Pi.single 0 1)
    change ePoly (eChart (Ideal.Quotient.mk I
      (SymmetricAlgebra.ι R0 Q (Submodule.mkQ L (Pi.single 0 1))))) = _
    rw [hw]
    have h1 : (Pi.single 0 1 : Fin 2 → R0) 1 = 0 := by simp
    have h2 : (Pi.single 0 1 : Fin 2 → R0) 0 = 1 := by simp
    rw [h1, h2]
    change ePoly (qB (Polynomial.C 0 + Polynomial.C 1 * Polynomial.X)) = _
    simp only [map_zero, zero_add, Polynomial.C_1, one_mul]
    change F (qB Polynomial.X) = -NodeAlgebra.coord b 1
    change polyToNodeA Polynomial.X = -NodeAlgebra.coord b 1
    rw [show polyToNodeA Polynomial.X = -NodeAlgebra.coord b 1 from hpoly_X]
  have he_mk1 : e (Ideal.Quotient.mk I (SymmetricAlgebra.ι R0 Q e1)) = 1 := by
    have hw := twoGenChartEquiv_mk_mkQ R0 L 1 0 (by decide) (Pi.single 1 1)
    change ePoly (eChart (Ideal.Quotient.mk I
      (SymmetricAlgebra.ι R0 Q (Submodule.mkQ L (Pi.single 1 1))))) = 1
    rw [hw]
    have h1 : (Pi.single 1 1 : Fin 2 → R0) 1 = 1 := by simp
    have h2 : (Pi.single 1 1 : Fin 2 → R0) 0 = 0 := by simp
    rw [h1, h2]
    change ePoly (qB (Polynomial.C 1 + Polynomial.C 0 * Polynomial.X)) = 1
    simp only [map_zero, zero_mul, add_zero, Polynomial.C_1]
    change ePoly (qB 1) = 1
    rw [show qB 1 = 1 from map_one qB]
    exact map_one ePoly
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · have h := he_R0 (NodeAlgebra.coord (a * b) 0)
    change e (algebraMap R0 _ x0) =
      algebraMap A (NodeAlgebra A b) a * NodeAlgebra.coord b 1
    rw [h, hφ1_x0]
  · have h := he_R0 (NodeAlgebra.coord (a * b) 1)
    change e (algebraMap R0 _ x1) = NodeAlgebra.coord b 0
    rw [h, hφ1_x1]
  · exact he_mk0
  · exact he_mk1

end HodgeAtoms.Stack
