module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.Node.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_syzygy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_syzygy.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module.api
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public noncomputable section

open TauCeti Polynomial

namespace HodgeAtoms.Stack

universe u

/-- The node presentation: for `R = NodeAlgebra A (a*b)` and the section ideal
`I = (x - a, y - b)`, the expansion module `K` with `J = R` is `(Fin 2 → R)` modulo the
two relations `(y, b)` and `(a, x)`; the first generator of `Fin 2 → R` corresponds to the
images of `e1` on the dual basis maps with values `(x, -b)` and `(-a, y)` on the generators
of `I`. -/
theorem nodeExpansionModule_presentation (A : Type u) [CommRing A] (a b : A) :
    ∃ e : expansionModule (NodeAlgebra A (a * b))
        (Ideal.span {NodeAlgebra.coord (a * b) 0 - algebraMap A (NodeAlgebra A (a * b)) a,
                     NodeAlgebra.coord (a * b) 1 - algebraMap A (NodeAlgebra A (a * b)) b}) ⊤
          ≃ₗ[NodeAlgebra A (a * b)]
        (Fin 2 → NodeAlgebra A (a * b)) ⧸
          Submodule.span (NodeAlgebra A (a * b))
            {(![NodeAlgebra.coord (a * b) 1, algebraMap A (NodeAlgebra A (a * b)) b] :
                Fin 2 → NodeAlgebra A (a * b)),
             (![algebraMap A (NodeAlgebra A (a * b)) a, NodeAlgebra.coord (a * b) 0] :
                Fin 2 → NodeAlgebra A (a * b))},
      (∀ (c₀ c₁ : NodeAlgebra A (a * b)),
        ∃ α : (Ideal.span {NodeAlgebra.coord (a * b) 0 - algebraMap A (NodeAlgebra A (a * b)) a,
                           NodeAlgebra.coord (a * b) 1 - algebraMap A (NodeAlgebra A (a * b)) b} :
                  Ideal (NodeAlgebra A (a * b))) →ₗ[NodeAlgebra A (a * b)] NodeAlgebra A (a * b),
          α ⟨NodeAlgebra.coord (a * b) 0 - algebraMap A (NodeAlgebra A (a * b)) a,
              Submodule.subset_span (Set.mem_insert _ _)⟩ =
              c₀ * NodeAlgebra.coord (a * b) 0 -
                c₁ * algebraMap A (NodeAlgebra A (a * b)) a ∧
          α ⟨NodeAlgebra.coord (a * b) 1 - algebraMap A (NodeAlgebra A (a * b)) b,
              Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ =
              - c₀ * algebraMap A (NodeAlgebra A (a * b)) b +
                c₁ * NodeAlgebra.coord (a * b) 1 ∧
          e (expansionModuleE1 (NodeAlgebra A (a * b))
              (Ideal.span {NodeAlgebra.coord (a * b) 0 - algebraMap A (NodeAlgebra A (a * b)) a,
                           NodeAlgebra.coord (a * b) 1 - algebraMap A (NodeAlgebra A (a * b)) b}) ⊤
              α) =
            Submodule.Quotient.mk (![c₀, c₁] : Fin 2 → NodeAlgebra A (a * b))) := by
  let R : Type u := NodeAlgebra A (a * b)
  let x : R := NodeAlgebra.coord (a * b) 0
  let y : R := NodeAlgebra.coord (a * b) 1
  let aa : R := algebraMap A R a
  let bb : R := algebraMap A R b
  let u : R := x - aa
  let v : R := y - bb
  let I1 : Ideal R := Ideal.span {u, v}
  let rel1 : Fin 2 → R := ![y, bb]
  let rel2 : Fin 2 → R := ![aa, x]
  let P : Submodule R (Fin 2 → R) := Submodule.span R {rel1, rel2}
  let Q : Type u := (Fin 2 → R) ⧸ P
  let qQ : (Fin 2 → R) →ₗ[R] Q := Submodule.mkQ P
  have hxy : x * y = aa * bb := by
    rw [show x * y = algebraMap A R (a * b) from NodeAlgebra.coord_zero_mul_coord_one (a * b)]
    rw [map_mul]
  -- A presentation map `q : A[s][t] → R` with `q(s) = x`, `q(t) = y - b`.
  have hq_exists : ∃ q : Polynomial (Polynomial A) →+* R,
      Function.Surjective q ∧
      RingHom.ker q = Ideal.span {HodgeAtoms.nodeSectionEquation a b} ∧
      q (Polynomial.C (Polynomial.X - Polynomial.C a)) = u ∧
      q Polynomial.X = v ∧
      (∀ r : A, q (Polynomial.C (Polynomial.C r)) = algebraMap A R r) := by
    let Qp : Type u := Polynomial (Polynomial A) ⧸
      Ideal.span {HodgeAtoms.nodeSectionEquation a b}
    let mk : Polynomial (Polynomial A) →+* Qp :=
      Ideal.Quotient.mk (Ideal.span {HodgeAtoms.nodeSectionEquation a b})
    let φ : A →+* Qp := mk.comp (Polynomial.C.comp Polynomial.C)
    have hmkC : ∀ r : A, mk (Polynomial.C (Polynomial.C r)) = φ r := by
      intro r
      rfl
    let q : Polynomial (Polynomial A) →+* R :=
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap A R) x) (y - bb)
    have hqC : ∀ r : A, q (Polynomial.C (Polynomial.C r)) = algebraMap A R r := by
      intro r
      simp [q]
    have hqX : q (Polynomial.C Polynomial.X) = x := by simp [q]
    have hqY : q Polynomial.X = y - bb := by simp [q]
    have hqx : q (Polynomial.C (Polynomial.X - Polynomial.C a)) = u := by
      simp [q, u, aa]
    have hqeq : q (HodgeAtoms.nodeSectionEquation a b) = 0 := by
      rw [HodgeAtoms.nodeSectionEquation_def, map_add, map_mul, map_mul, map_add,
        hqx, hqY, hqC, hqC]
      change (x - aa) * (y - bb + bb) + aa * (y - bb) = 0
      linear_combination hxy
    let p : Qp := mk (Polynomial.C Polynomial.X)
    let q2 : Qp := mk (Polynomial.X + Polynomial.C (Polynomial.C b))
    have hpq : p * q2 = φ (a * b) := by
      have hnode : HodgeAtoms.nodeSectionEquation a b =
          Polynomial.C Polynomial.X * (Polynomial.X + Polynomial.C (Polynomial.C b)) -
            Polynomial.C (Polynomial.C (a * b)) := by
        have hCab : (Polynomial.C (Polynomial.C a) : Polynomial (Polynomial A)) *
            Polynomial.C (Polynomial.C b) = Polynomial.C (Polynomial.C (a * b)) := by
          rw [← map_mul, ← map_mul]
        rw [HodgeAtoms.nodeSectionEquation_def, map_sub]
        linear_combination -hCab
      change mk (Polynomial.C Polynomial.X) *
          mk (Polynomial.X + Polynomial.C (Polynomial.C b)) =
        mk (Polynomial.C (Polynomial.C (a * b)))
      rw [← map_mul]
      apply Ideal.Quotient.eq.mpr
      rw [show Polynomial.C Polynomial.X * (Polynomial.X + Polynomial.C (Polynomial.C b)) -
          Polynomial.C (Polynomial.C (a * b)) = HodgeAtoms.nodeSectionEquation a b by
        rw [hnode]]
      exact Ideal.mem_span_singleton_self _
    let g : R →+* Qp := NodeAlgebra.liftRingHom φ p q2 hpq
    have hgq : g.comp q = mk := by
      refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
      · ext r
        change g (q (Polynomial.C (Polynomial.C r))) =
          mk (Polynomial.C (Polynomial.C r))
        rw [hqC]
        change NodeAlgebra.liftRingHom φ p q2 hpq (algebraMap A R r) = _
        rw [NodeAlgebra.liftRingHom_algebraMap]
        rfl
      · change g (q (Polynomial.C Polynomial.X)) = mk (Polynomial.C Polynomial.X)
        rw [hqX]
        change NodeAlgebra.liftRingHom φ p q2 hpq (NodeAlgebra.coord (a * b) 0) = _
        rw [NodeAlgebra.liftRingHom_coord]
        simp [p]
      · change g (q Polynomial.X) = mk Polynomial.X
        rw [hqY]
        have hbmap : g bb = mk (Polynomial.C (Polynomial.C b)) := by
          change NodeAlgebra.liftRingHom φ p q2 hpq (algebraMap A R b) = _
          rw [NodeAlgebra.liftRingHom_algebraMap]
          rfl
        rw [map_sub]
        have hy2 : g y = q2 := by
          change NodeAlgebra.liftRingHom φ p q2 hpq (NodeAlgebra.coord (a * b) 1) = _
          rw [NodeAlgebra.liftRingHom_coord]
          simp [q2]
        rw [hy2, hbmap]
        change q2 - mk (Polynomial.C (Polynomial.C b)) = mk Polynomial.X
        change mk (Polynomial.X + Polynomial.C (Polynomial.C b)) -
          mk (Polynomial.C (Polynomial.C b)) = mk Polynomial.X
        rw [map_add]
        abel
    have hgen_eq : Algebra.adjoin A ({x, y} : Set R) = ⊤ := by
      rw [← NodeAlgebra.adjoin_range_coord (a * b)]
      congr 1
      ext z
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, by simp [x]⟩
        · exact ⟨1, by simp [y]⟩
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [x, y]
    have hqsurj : Function.Surjective q := by
      have hrange : ∀ z : R, z ∈ q.range := by
        intro z
        have hz : z ∈ Algebra.adjoin A ({x, y} : Set R) := by
          rw [hgen_eq]
          trivial
        induction hz using Algebra.adjoin_induction with
        | mem t ht =>
          rcases ht with rfl | ht
          · exact ⟨Polynomial.C Polynomial.X, hqX⟩
          · rw [Set.mem_singleton_iff] at ht
            subst ht
            refine ⟨Polynomial.X + Polynomial.C (Polynomial.C b), ?_⟩
            rw [map_add, hqY, hqC]
            simp [y, bb]
        | algebraMap r =>
          exact ⟨Polynomial.C (Polynomial.C r), hqC r⟩
        | add t s _ _ ht hs =>
          obtain ⟨pt, hpt⟩ := ht
          obtain ⟨ps, hps⟩ := hs
          exact ⟨pt + ps, by rw [map_add, hpt, hps]⟩
        | mul t s _ _ ht hs =>
          obtain ⟨pt, hpt⟩ := ht
          obtain ⟨ps, hps⟩ := hs
          exact ⟨pt * ps, by rw [map_mul, hpt, hps]⟩
      intro z
      exact hrange z
    have hker : RingHom.ker q = Ideal.span {HodgeAtoms.nodeSectionEquation a b} := by
      apply le_antisymm
      · intro r hr
        have h1 : g (q r) = 0 := by
          rw [RingHom.mem_ker.mp hr, map_zero]
        have h2 : g (q r) = mk r := by
          change (g.comp q) r = mk r
          rw [hgq]
        exact Ideal.Quotient.eq_zero_iff_mem.mp (h2.symm.trans h1)
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact RingHom.mem_ker.mpr hqeq
    exact ⟨q, hqsurj, hker, hqx, hqY, hqC⟩
  obtain ⟨q, hqsurj, hqker, hqx, hqy, hqC⟩ := hq_exists
  let I2 : Ideal R :=
    Ideal.span {q (Polynomial.C (Polynomial.X - Polynomial.C a)), q Polynomial.X}
  have hI : I1 = I2 := by
    dsimp only [I1, I2]
    rw [← hqx, ← hqy]
  obtain ⟨φ₂, hφu₂, hφv₂, hrep₂, hker₂⟩ :=
    HodgeAtoms.exists_node_section_homs (R := A) (a := a) (b := b) (B₀ := R) (T := R)
      q hqsurj hqker
  let tr : I1 ≃ₗ[R] I2 := LinearEquiv.ofEq I1 I2 hI
  let φ : I1 →ₗ[R] R := φ₂.comp tr.toLinearMap
  have hu_mem : u ∈ I1 := Submodule.subset_span (Set.mem_insert _ _)
  have hv_mem : v ∈ I1 :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let uI : I1 := ⟨u, hu_mem⟩
  let vI : I1 := ⟨v, hv_mem⟩
  have hφu : φ uI = aa := by
    change φ₂ (tr uI) = aa
    have htr : tr uI =
        ⟨q (Polynomial.C (Polynomial.X - Polynomial.C a)),
          Submodule.subset_span (Set.mem_insert _ _)⟩ := by
      apply Subtype.ext
      rw [LinearEquiv.coe_ofEq_apply]
      exact hqx.symm
    rw [htr]
    simpa [hqC, aa] using hφu₂
  have hφv : φ vI = -y := by
    change φ₂ (tr vI) = -y
    have htr : tr vI =
        ⟨q Polynomial.X,
          Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ := by
      apply Subtype.ext
      rw [LinearEquiv.coe_ofEq_apply]
      exact hqy.symm
    rw [htr]
    have hsum : q (Polynomial.X + Polynomial.C (Polynomial.C b)) = y := by
      rw [map_add, hqy, hqC]
      simp [v, bb, y]
    simpa [hqC, hsum, y] using hφv₂
  have hrep : ∀ ψ : I1 →ₗ[R] R, ∃ l m : R,
      ∀ h : I1, ψ h = l * φ h + m * (h : R) := by
    intro ψ
    let ψ₂ : I2 →ₗ[R] R := ψ.comp tr.symm.toLinearMap
    obtain ⟨l, m, hlm⟩ := hrep₂ ψ₂
    refine ⟨l, m, fun h => ?_⟩
    have hh := hlm (tr h)
    have hleft : ψ₂ (tr h) = ψ h := by
      change ψ (tr.symm (tr h)) = ψ h
      rw [LinearEquiv.symm_apply_apply]
    have hval : ((tr h : I2) : R) = (h : R) := LinearEquiv.coe_ofEq_apply hI h
    rw [← hleft, hh]
    change l * φ₂ (tr h) + m * ((tr h : I2) : R) = l * φ₂ (tr h) + m * (h : R)
    rw [hval]
  have hkerφ : ∀ l m : R, (∀ h : I1, l * φ h + m * (h : R) = 0) →
      ∃ hl : l ∈ I1, φ ⟨l, hl⟩ = -m := by
    intro l m hlm
    have hlm₂ : ∀ g : I2, l * φ₂ g + m * (g : R) = 0 := by
      intro g
      have hg := hlm (tr.symm g)
      have htr : tr (tr.symm g) = g := LinearEquiv.apply_symm_apply tr g
      have hval : ((tr.symm g : I1) : R) = (g : R) := by
        have h := LinearEquiv.coe_ofEq_apply hI (tr.symm g)
        rw [htr] at h
        exact h.symm
      have hφeq : φ (tr.symm g) = φ₂ g := by
        change φ₂ (tr (tr.symm g)) = φ₂ g
        rw [htr]
      rw [hφeq, hval] at hg
      exact hg
    obtain ⟨hl2, hφl2⟩ := hker₂ l m hlm₂
    have hl1 : l ∈ I1 := by rw [hI]; exact hl2
    refine ⟨hl1, ?_⟩
    have htr : tr ⟨l, hl1⟩ = ⟨l, hl2⟩ := by
      apply Subtype.ext
      rw [LinearEquiv.coe_ofEq_apply]
    change φ₂ (tr ⟨l, hl1⟩) = -m
    rw [htr]
    exact hφl2
  let p0 : (Fin 2 → R) →ₗ[R] R :=
    { toFun := fun w => w 0
      map_add' := fun w z => rfl
      map_smul' := fun c w => rfl }
  let p1 : (Fin 2 → R) →ₗ[R] R :=
    { toFun := fun w => w 1
      map_add' := fun w z => rfl
      map_smul' := fun c w => rfl }
  let ψmap : (Fin 2 → R) →ₗ[R] (I1 →ₗ[R] R) :=
    (LinearMap.toSpanSingleton R (I1 →ₗ[R] R) I1.subtype).comp p0 +
      (LinearMap.toSpanSingleton R (I1 →ₗ[R] R) φ).comp (p0 - p1)
  have hψ_apply : ∀ (w : Fin 2 → R) (h : I1),
      ψmap w h = w 0 * (h : R) + (w 0 - w 1) * φ h := by
    intro w h
    change ((w 0) • (I1.subtype : I1 →ₗ[R] R) +
      ((w 0) - (w 1)) • φ) h = w 0 * (h : R) + (w 0 - w 1) * φ h
    simp [smul_eq_mul]
  have hrel1_u : ψmap rel1 uI = 0 := by
    rw [hψ_apply]
    change y * (uI : R) + (y - bb) * φ uI = 0
    rw [hφu]
    change y * u + (y - bb) * aa = 0
    dsimp only [u]
    linear_combination hxy
  have hrel1_v : ψmap rel1 vI = 0 := by
    rw [hψ_apply]
    change y * (vI : R) + (y - bb) * φ vI = 0
    rw [hφv]
    change y * v + (y - bb) * (-y) = 0
    dsimp only [v]
    ring
  have hrel2_u : ψmap rel2 uI = 0 := by
    rw [hψ_apply]
    change aa * (uI : R) + (aa - x) * φ uI = 0
    rw [hφu]
    change aa * u + (aa - x) * aa = 0
    dsimp only [u]
    ring
  have hrel2_v : ψmap rel2 vI = 0 := by
    rw [hψ_apply]
    change aa * (vI : R) + (aa - x) * φ vI = 0
    rw [hφv]
    change aa * v + (aa - x) * (-y) = 0
    dsimp only [v]
    linear_combination hxy
  have hψ_rel1 : ψmap rel1 = 0 := by
    apply LinearMap.ext
    intro h
    obtain ⟨r, s, hrs⟩ :=
      Submodule.mem_span_pair.mp
        (show (h : R) ∈ Submodule.span R ({u, v} : Set R) from h.2)
    have hh : h = r • uI + s • vI := by
      apply Subtype.ext
      change (h : R) = r • (u : R) + s • (v : R)
      exact hrs.symm
    rw [hh, map_add, map_smul, map_smul, hrel1_u, hrel1_v]
    simp
  have hψ_rel2 : ψmap rel2 = 0 := by
    apply LinearMap.ext
    intro h
    obtain ⟨r, s, hrs⟩ :=
      Submodule.mem_span_pair.mp
        (show (h : R) ∈ Submodule.span R ({u, v} : Set R) from h.2)
    have hh : h = r • uI + s • vI := by
      apply Subtype.ext
      change (h : R) = r • (u : R) + s • (v : R)
      exact hrs.symm
    rw [hh, map_add, map_smul, map_smul, hrel2_u, hrel2_v]
    simp
  have hP_le_ker : P ≤ LinearMap.ker ψmap := by
    dsimp only [P]
    rw [Submodule.span_le]
    intro z hz
    rcases hz with rfl | hz
    · exact hψ_rel1
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hψ_rel2
  have hker_le_P : LinearMap.ker ψmap ≤ P := by
    intro w hw
    have hw0 : ∀ h : I1, w 0 * (h : R) + (w 0 - w 1) * φ h = 0 := by
      intro h
      have hcongr := congrArg (fun f : I1 →ₗ[R] R => f h) hw
      simpa [hψ_apply] using hcongr
    have hcond : ∀ h : I1, (w 0 - w 1) * φ h + w 0 * (h : R) = 0 := by
      intro h
      rw [add_comm]
      exact hw0 h
    obtain ⟨hl, hφl⟩ := hkerφ (w 0 - w 1) (w 0) hcond
    have hl' : (w 0 - w 1) ∈ Submodule.span R ({u, v} : Set R) := hl
    obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp hl'
    have hφl_val : (w 0 - w 1) = r * u + s * v := by
      simpa [smul_eq_mul] using hrs.symm
    have hhl : (⟨w 0 - w 1, hl⟩ : I1) = r • uI + s • vI := by
      apply Subtype.ext
      change (w 0 - w 1) = r • (u : R) + s • (v : R)
      rw [hφl_val]
      simp [smul_eq_mul]
    have hφ_l : φ ⟨w 0 - w 1, hl⟩ = r * aa - s * y := by
      rw [hhl, map_add, map_smul, map_smul, hφu, hφv]
      change r * aa + s * (-y) = r * aa - s * y
      ring
    have hm_eq : r * aa - s * y = -(w 0) := by
      rw [← hφ_l]
      exact hφl
    have hw0_eq : w 0 = -r * aa + s * y := by
      linear_combination hm_eq
    have hl_eq : w 0 - w 1 = r * (x - aa) + s * (y - bb) := by
      rw [hφl_val]
    have hw1_eq : w 1 = -r * x + s * bb := by
      have hsub : w 1 = w 0 - (w 0 - w 1) := by ring
      rw [hsub, hl_eq, hw0_eq]
      ring
    have hrel1_mem : rel1 ∈ P :=
      Submodule.subset_span (Set.mem_insert _ _)
    have hrel2_mem : rel2 ∈ P :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hw_eq : w = (-r) • rel2 + s • rel1 := by
      funext i
      fin_cases i
      · simpa [rel1, rel2, smul_eq_mul] using hw0_eq
      · simpa [rel1, rel2, smul_eq_mul] using hw1_eq
    rw [hw_eq]
    exact Submodule.add_mem P (Submodule.smul_mem P (-r) hrel2_mem)
      (Submodule.smul_mem P s hrel1_mem)
  have hkerψ : LinearMap.ker ψmap = P := le_antisymm hker_le_P hP_le_ker
  have hψsurj : Function.Surjective ψmap := by
    intro α
    obtain ⟨l, m, hlm⟩ := hrep α
    refine ⟨![m, m - l], ?_⟩
    apply LinearMap.ext
    intro h
    rw [hψ_apply]
    change m * (h : R) + (m - (m - l)) * φ h = α h
    have hl : m - (m - l) = l := by ring
    rw [hl]
    rw [hlm h]
    ring
  let hker_le : P ≤ LinearMap.ker ψmap := by rw [hkerψ]
  let Ψ : Q →ₗ[R] (I1 →ₗ[R] R) := P.liftQ ψmap hker_le
  have hΨ_mk : Ψ.comp qQ = ψmap := P.liftQ_mkQ ψmap hker_le
  have hkerΨ : LinearMap.ker Ψ = ⊥ := by
    apply le_antisymm
    · intro q hq
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective P q
      have hw : ψmap w = 0 := by
        have h1 : Ψ (qQ w) = ψmap w := by
          have h := LinearMap.congr_fun hΨ_mk w
          simpa [LinearMap.comp_apply] using h
        have h2 : Ψ (qQ w) = 0 := hq
        exact h1.symm.trans h2
      have hwP : w ∈ P := by
        rw [← hkerψ]
        exact hw
      change qQ w = 0
      change Submodule.Quotient.mk w = 0
      exact (Submodule.Quotient.mk_eq_zero (p := P)).mpr hwP
    · intro q hq
      have hq0 : q = 0 := by simpa using hq
      simp [hq0]
  have hΨinj : Function.Injective Ψ := by
    intro a b hab
    have hsub : Ψ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hmem : a - b ∈ LinearMap.ker Ψ := hsub
    rw [hkerΨ] at hmem
    have hzero : a - b = 0 := by simpa using hmem
    exact sub_eq_zero.mp hzero
  have hΨsurj : Function.Surjective Ψ := by
    intro α
    obtain ⟨w, hw⟩ := hψsurj α
    refine ⟨qQ w, ?_⟩
    have h1 : Ψ (qQ w) = ψmap w := by
      have h := LinearMap.congr_fun hΨ_mk w
      simpa [LinearMap.comp_apply] using h
    rw [h1, hw]
  let Eeq : Q ≃ₗ[R] (I1 →ₗ[R] R) :=
    LinearEquiv.ofBijective Ψ ⟨hΨinj, hΨsurj⟩
  let E : (I1 →ₗ[R] R) ≃ₗ[R] Q := Eeq.symm
  have hE_ψ : ∀ w : Fin 2 → R, E (ψmap w) = Submodule.Quotient.mk w := by
    intro w
    have hΨw : Ψ (P.mkQ w) = ψmap w := by
      change Ψ (qQ w) = ψmap w
      have h := LinearMap.congr_fun hΨ_mk w
      simpa [LinearMap.comp_apply] using h
    change Eeq.symm (ψmap w) = P.mkQ w
    rw [← hΨw]
    exact Eeq.symm_apply_apply (P.mkQ w)
  have hEeq_mk : ∀ w : Fin 2 → R,
      Eeq (Submodule.Quotient.mk w) = ψmap w := by
    intro w
    change E.symm (Submodule.Quotient.mk w) = ψmap w
    rw [← hE_ψ w]
    exact E.symm_apply_apply (ψmap w)
  refine ⟨(expansionModule_top_equiv R I1).trans E, ?_⟩
  intro c₀ c₁
  let w : Fin 2 → R := ![c₀, c₁]
  let α : I1 →ₗ[R] R := ψmap w
  have hαu : α uI = c₀ * x - c₁ * aa := by
    change ψmap w uI = c₀ * x - c₁ * aa
    rw [hψ_apply]
    change c₀ * (uI : R) + (c₀ - c₁) * φ uI = c₀ * x - c₁ * aa
    rw [hφu]
    change c₀ * u + (c₀ - c₁) * aa = c₀ * x - c₁ * aa
    dsimp only [u]
    ring
  have hαv : α vI = -c₀ * bb + c₁ * y := by
    change ψmap w vI = -c₀ * bb + c₁ * y
    rw [hψ_apply]
    change c₀ * (vI : R) + (c₀ - c₁) * φ vI = -c₀ * bb + c₁ * y
    rw [hφv]
    change c₀ * v + (c₀ - c₁) * (-y) = -c₀ * bb + c₁ * y
    dsimp only [v]
    ring
  refine ⟨α, ?_, ?_, ?_⟩
  · change ψmap w uI = c₀ * x - c₁ * aa
    exact hαu
  · change ψmap w vI = -c₀ * bb + c₁ * y
    exact hαv
  · change E (expansionModule_top_equiv R I1 (expansionModuleE1 R I1 ⊤ α)) =
      Submodule.Quotient.mk w
    rw [expansionModule_top_equiv_e1_apply]
    change E (ψmap w) = Submodule.Quotient.mk w
    exact hE_ψ w

end HodgeAtoms.Stack
