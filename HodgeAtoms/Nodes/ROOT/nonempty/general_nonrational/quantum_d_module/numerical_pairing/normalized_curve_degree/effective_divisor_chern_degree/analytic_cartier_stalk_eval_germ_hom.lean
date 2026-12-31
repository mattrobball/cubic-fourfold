module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Order.Filter.Germ.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Along a parametrization through a complex point, evaluation of regular functions
gives a ring homomorphism from the algebraic stalk to germs of complex-valued functions. -/
theorem analyticCartierStalkEvalGermHom
    (X : Over (Spec ↧ℂ)) (p : ComplexPoint X) {a : ℂ} (f : ℂ → ComplexPoint X)
    (hf : ContinuousAt f a) (hfa : f a = p) :
    ∃ L : X.left.presheaf.stalk p.underlying →+* Filter.Germ (nhds a) ℂ,
      ∀ (U : X.left.Opens) (hpU : p.underlying ∈ U) (g : Γ(X.left, U)),
        L (X.left.presheaf.germ U p.underlying hpU g) =
          ↑(fun z => Point.evaluate U g (f z)) := by
  classical
  choose U0 hU0 g0 hg0 using
    (fun t : ↥(X.left.presheaf.stalk p.underlying) =>
      X.left.presheaf.exists_germ_eq t)
  have hev : ∀ (W : X.left.Opens), p.underlying ∈ W →
      ∀ᶠ z in nhds a, f z ∈ Point.overOpen W := by
    intro W hW
    have hmem : f a ∈ Point.overOpen W := by
      rw [hfa]
      exact hW
    exact hf ((Point.isOpen_overOpen W).mem_nhds hmem)
  have heval_mul : ∀ (W : X.left.Opens) (hW : p.underlying ∈ W)
      (u v : Γ(X.left, W)), ∀ᶠ z in nhds a,
        Point.evaluate W (u * v) (f z) =
          Point.evaluate W u (f z) * Point.evaluate W v (f z) := by
    intro W hW u v
    filter_upwards [hev W hW] with z hz
    have hzW : (f z).underlying ∈ W := hz
    rw [← Point.evaluationHom_apply W ⟨f z, hzW⟩ (u * v), map_mul,
      Point.evaluationHom_apply, Point.evaluationHom_apply]
  have heval_add : ∀ (W : X.left.Opens) (hW : p.underlying ∈ W)
      (u v : Γ(X.left, W)), ∀ᶠ z in nhds a,
        Point.evaluate W (u + v) (f z) =
          Point.evaluate W u (f z) + Point.evaluate W v (f z) := by
    intro W hW u v
    filter_upwards [hev W hW] with z hz
    have hzW : (f z).underlying ∈ W := hz
    rw [← Point.evaluationHom_apply W ⟨f z, hzW⟩ (u + v), map_add,
      Point.evaluationHom_apply, Point.evaluationHom_apply]
  have heval_one : ∀ (W : X.left.Opens) (hW : p.underlying ∈ W),
      ∀ᶠ z in nhds a, Point.evaluate W 1 (f z) = 1 := by
    intro W hW
    filter_upwards [hev W hW] with z hz
    have hzW : (f z).underlying ∈ W := hz
    rw [← Point.evaluationHom_apply W ⟨f z, hzW⟩ 1, map_one]
  have heval_zero : ∀ (W : X.left.Opens) (hW : p.underlying ∈ W),
      ∀ᶠ z in nhds a, Point.evaluate W 0 (f z) = 0 := by
    intro W hW
    filter_upwards [hev W hW] with z hz
    have hzW : (f z).underlying ∈ W := hz
    rw [← Point.evaluationHom_apply W ⟨f z, hzW⟩ 0, map_zero]
  obtain ⟨Ff, hF⟩ : ∃ Ff : ↥(X.left.presheaf.stalk p.underlying) →
        Filter.Germ (nhds a) ℂ,
      ∀ (U : X.left.Opens) (hU : p.underlying ∈ U) (g : Γ(X.left, U)),
        Ff (X.left.presheaf.germ U p.underlying hU g) =
          ↑(fun z => Point.evaluate U g (f z)) := by
    refine ⟨fun t => ↑(fun z => Point.evaluate (U0 t) (g0 t) (f z)), ?_⟩
    intro U hU g
    obtain ⟨W, hW, iU, iV, heq⟩ := X.left.presheaf.germ_eq p.underlying
      (hU0 (X.left.presheaf.germ U p.underlying hU g)) hU _ g
      (hg0 (X.left.presheaf.germ U p.underlying hU g))
    have hle1 : W ≤ U0 (X.left.presheaf.germ U p.underlying hU g) := iU.le
    have hle2 : W ≤ U := iV.le
    have e1 : CategoryTheory.homOfLE hle1 = iU := Subsingleton.elim _ _
    have e2 : CategoryTheory.homOfLE hle2 = iV := Subsingleton.elim _ _
    have heq' : X.left.presheaf.map (CategoryTheory.homOfLE hle1).op
          (g0 (X.left.presheaf.germ U p.underlying hU g)) =
        X.left.presheaf.map (CategoryTheory.homOfLE hle2).op g := by
      rw [e1, e2]
      exact heq
    apply Filter.EventuallyEq.germ_eq
    filter_upwards [hev W hW] with z hz
    show Point.evaluate (U0 (X.left.presheaf.germ U p.underlying hU g))
        (g0 (X.left.presheaf.germ U p.underlying hU g)) (f z) =
      Point.evaluate U g (f z)
    rw [Point.evaluate_res hle1 _ (f z) hz, Point.evaluate_res hle2 g (f z) hz, heq']
  have hF_one : Ff 1 = 1 := by
    have hmem : p.underlying ∈ (⊤ : X.left.Opens) := by simp
    have h1rep : X.left.presheaf.germ ⊤ p.underlying hmem
        (1 : Γ(X.left, ⊤)) = 1 := map_one _
    calc Ff 1 = Ff (X.left.presheaf.germ ⊤ p.underlying hmem 1) := by rw [h1rep]
      _ = ↑(fun z => Point.evaluate ⊤ 1 (f z)) := hF ⊤ hmem 1
      _ = ↑(1 : ℂ → ℂ) := Filter.EventuallyEq.germ_eq (heval_one ⊤ hmem)
      _ = 1 := Filter.Germ.coe_one
  have hF_zero : Ff 0 = 0 := by
    have hmem : p.underlying ∈ (⊤ : X.left.Opens) := by simp
    have h0rep : X.left.presheaf.germ ⊤ p.underlying hmem
        (0 : Γ(X.left, ⊤)) = 0 := map_zero _
    calc Ff 0 = Ff (X.left.presheaf.germ ⊤ p.underlying hmem 0) := by rw [h0rep]
      _ = ↑(fun z => Point.evaluate ⊤ 0 (f z)) := hF ⊤ hmem 0
      _ = ↑(0 : ℂ → ℂ) := Filter.EventuallyEq.germ_eq (heval_zero ⊤ hmem)
      _ = 0 := Filter.Germ.coe_zero
  have hF_mul : ∀ s t : ↥(X.left.presheaf.stalk p.underlying),
      Ff (s * t) = Ff s * Ff t := by
    intro s t
    obtain ⟨U1, h1, g1, hg1⟩ := X.left.presheaf.exists_germ_eq s
    obtain ⟨U2, h2, g2, hg2⟩ := X.left.presheaf.exists_germ_eq t
    have hW : p.underlying ∈ U1 ⊓ U2 := ⟨h1, h2⟩
    have hgu : X.left.presheaf.germ (U1 ⊓ U2) p.underlying hW
        (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_left).op g1) = s := by
      rw [X.left.presheaf.germ_res_apply]
      exact hg1
    have hgv : X.left.presheaf.germ (U1 ⊓ U2) p.underlying hW
        (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_right).op g2) = t := by
      rw [X.left.presheaf.germ_res_apply]
      exact hg2
    have hprod : X.left.presheaf.germ (U1 ⊓ U2) p.underlying hW
        (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_left).op g1 *
          X.left.presheaf.map (CategoryTheory.homOfLE inf_le_right).op g2) =
        s * t := by
      rw [map_mul, hgu, hgv]
    calc Ff (s * t) = Ff (X.left.presheaf.germ (U1 ⊓ U2) p.underlying hW
          (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_left).op g1 *
            X.left.presheaf.map (CategoryTheory.homOfLE inf_le_right).op g2)) := by
          rw [hprod]
      _ = ↑(fun z => Point.evaluate (U1 ⊓ U2)
          (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_left).op g1 *
            X.left.presheaf.map (CategoryTheory.homOfLE inf_le_right).op g2) (f z)) :=
        hF (U1 ⊓ U2) hW _
      _ = ↑(fun z => Point.evaluate (U1 ⊓ U2)
          (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_left).op g1) (f z) *
            Point.evaluate (U1 ⊓ U2)
              (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_right).op g2) (f z)) :=
        Filter.EventuallyEq.germ_eq (heval_mul (U1 ⊓ U2) hW _ _)
      _ = ↑(fun z => Point.evaluate (U1 ⊓ U2)
            (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_left).op g1) (f z)) *
          ↑(fun z => Point.evaluate (U1 ⊓ U2)
            (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_right).op g2) (f z)) :=
        Filter.Germ.coe_mul _ _
      _ = Ff (X.left.presheaf.germ (U1 ⊓ U2) p.underlying hW
            (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_left).op g1)) *
          Ff (X.left.presheaf.germ (U1 ⊓ U2) p.underlying hW
            (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_right).op g2)) := by
          rw [hF, hF]
      _ = Ff s * Ff t := by rw [hgu, hgv]
  have hF_add : ∀ s t : ↥(X.left.presheaf.stalk p.underlying),
      Ff (s + t) = Ff s + Ff t := by
    intro s t
    obtain ⟨U1, h1, g1, hg1⟩ := X.left.presheaf.exists_germ_eq s
    obtain ⟨U2, h2, g2, hg2⟩ := X.left.presheaf.exists_germ_eq t
    have hW : p.underlying ∈ U1 ⊓ U2 := ⟨h1, h2⟩
    have hgu : X.left.presheaf.germ (U1 ⊓ U2) p.underlying hW
        (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_left).op g1) = s := by
      rw [X.left.presheaf.germ_res_apply]
      exact hg1
    have hgv : X.left.presheaf.germ (U1 ⊓ U2) p.underlying hW
        (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_right).op g2) = t := by
      rw [X.left.presheaf.germ_res_apply]
      exact hg2
    have hsum : X.left.presheaf.germ (U1 ⊓ U2) p.underlying hW
        (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_left).op g1 +
          X.left.presheaf.map (CategoryTheory.homOfLE inf_le_right).op g2) =
        s + t := by
      rw [map_add, hgu, hgv]
    calc Ff (s + t) = Ff (X.left.presheaf.germ (U1 ⊓ U2) p.underlying hW
          (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_left).op g1 +
            X.left.presheaf.map (CategoryTheory.homOfLE inf_le_right).op g2)) := by
          rw [hsum]
      _ = ↑(fun z => Point.evaluate (U1 ⊓ U2)
          (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_left).op g1 +
            X.left.presheaf.map (CategoryTheory.homOfLE inf_le_right).op g2) (f z)) :=
        hF (U1 ⊓ U2) hW _
      _ = ↑(fun z => Point.evaluate (U1 ⊓ U2)
          (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_left).op g1) (f z) +
            Point.evaluate (U1 ⊓ U2)
              (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_right).op g2) (f z)) :=
        Filter.EventuallyEq.germ_eq (heval_add (U1 ⊓ U2) hW _ _)
      _ = ↑(fun z => Point.evaluate (U1 ⊓ U2)
            (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_left).op g1) (f z)) +
          ↑(fun z => Point.evaluate (U1 ⊓ U2)
            (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_right).op g2) (f z)) :=
        Filter.Germ.coe_add _ _
      _ = Ff (X.left.presheaf.germ (U1 ⊓ U2) p.underlying hW
            (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_left).op g1)) +
          Ff (X.left.presheaf.germ (U1 ⊓ U2) p.underlying hW
            (X.left.presheaf.map (CategoryTheory.homOfLE inf_le_right).op g2)) := by
          rw [hF, hF]
      _ = Ff s + Ff t := by rw [hgu, hgv]
  refine ⟨{ toFun := Ff, map_one' := hF_one, map_mul' := hF_mul, map_zero' := hF_zero, map_add' := hF_add }, hF⟩

end HodgeAtoms
