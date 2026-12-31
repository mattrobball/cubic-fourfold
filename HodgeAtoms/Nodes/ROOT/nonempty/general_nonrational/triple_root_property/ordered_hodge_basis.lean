module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- Reindex a finite homogeneous rational Hodge basis so the unit comes first, followed by all
degree-two classes and then all classes of degree at least four. -/
@[blueprint "ROOT.nonempty.general_nonrational.triple_root_property.ordered_hodge_basis"]
theorem existsOrderedHodgeBasis
    (Y : SmoothProjectiveComplexVariety) [ConnectedSpace Y.scheme]
    {ι : Type} [Fintype ι]
    (φ₀ : Module.Basis ι ℂ (hodgeClassSpaces Y).1.1)
    (p : ι → ℕ)
    (hφ₀ : ∀ i, ∃ (a : HodgeStructure.Pure.hodgeClasses (p i)
        (pureHodgeStructureDegree Y (p i))),
      (φ₀ i).val = DirectSum.of _ (2 * p i)
        ((complexCoefficients Y.analyticPoint (2 * p i)).1.1 a))
    (i₀ : ι)
    (hunit₀ : (φ₀ i₀).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hzero : ∀ i, p i = 0 ↔ i = i₀) :
    ∃ (s m : ℕ) (hms : m ≤ s)
      (e : ι ≃ Fin (s + 1))
      (he0 : e i₀ = 0)
      (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
      (hφ_reindex : φ = φ₀.reindex e)
      (deg : Fin (s + 1) → ℕ)
      (hdeg_eq : ∀ j, deg j = 2 * p (e.symm j))
      (hφ : ∀ j, ∃ (q : ℕ)
        (a : HodgeStructure.Pure.hodgeClasses q (pureHodgeStructureDegree Y q)),
        deg j = 2 * q ∧
          (φ j).val = DirectSum.of _ (2 * q)
            ((complexCoefficients Y.analyticPoint (2 * q)).1.1 a))
      (hunit : (φ 0).val = DirectSum.of _ 0
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
          (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
            (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
      (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2),
      ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k := by
  -- Block cardinalities.
  have hp0 : p i₀ = 0 := (hzero i₀).mpr rfl
  have hcard0 : Fintype.card {i // p i = 0} = 1 := by
    apply Fintype.card_eq_one_of_forall_eq (i := (⟨i₀, hp0⟩ : {i // p i = 0}))
    intro j
    apply Subtype.ext
    have hj : p j.1 = 0 := j.2
    have := (hzero j.1).mp hj
    rw [this]
  let eA : {i // p i = 0} ≃ Fin 1 := Fintype.equivFinOfCardEq hcard0
  let eB : {i // p i = 1} ≃ Fin (Fintype.card {i // p i = 1}) :=
    Fintype.equivFinOfCardEq rfl
  let eC : {i // 2 ≤ p i} ≃ Fin (Fintype.card {i // 2 ≤ p i}) :=
    Fintype.equivFinOfCardEq rfl
  -- Splitting of the complement of degree zero.
  let hB : {x : {i // ¬ p i = 0} // p x.1 = 1} ≃ {i // p i = 1} := {
    toFun := fun x => ⟨x.1.1, x.2⟩
    invFun := fun y => ⟨⟨y.1, fun h => by rw [y.2] at h; simp at h⟩, y.2⟩
    left_inv := fun x => rfl
    right_inv := fun y => rfl
  }
  let hC : {x : {i // ¬ p i = 0} // ¬ p x.1 = 1} ≃ {i // 2 ≤ p i} := {
    toFun := fun x => ⟨x.1.1, by have h0 := x.1.2; have h1 := x.2; omega⟩
    invFun := fun y => ⟨⟨y.1, fun h => by have h2 := y.2; omega⟩,
      fun h => by have h' : p y.1 = 1 := h; have h2 := y.2; omega⟩
    left_inv := fun x => rfl
    right_inv := fun y => rfl
  }
  let hsplit : {i // p i = 1} ⊕ {i // 2 ≤ p i} ≃ {i // ¬ p i = 0} :=
    (Equiv.sumCongr hB.symm hC.symm).trans
      (Equiv.sumCompl (fun (x : {i // ¬ p i = 0}) => p x.1 = 1))
  let hι : {i // p i = 0} ⊕ ({i // p i = 1} ⊕ {i // 2 ≤ p i}) ≃ ι :=
    (Equiv.sumCongr (Equiv.refl _) hsplit).trans
      (Equiv.sumCompl (fun i => p i = 0))
  let hι' : ({i // p i = 0} ⊕ {i // p i = 1}) ⊕ {i // 2 ≤ p i} ≃ ι :=
    (Equiv.sumAssoc {i // p i = 0} {i // p i = 1} {i // 2 ≤ p i}).trans hι
  let eAB : {i // p i = 0} ⊕ {i // p i = 1} ≃ Fin (1 + Fintype.card {i // p i = 1}) :=
    (Equiv.sumCongr eA eB).trans finSumFinEquiv
  let eABC : ({i // p i = 0} ⊕ {i // p i = 1}) ⊕ {i // 2 ≤ p i} ≃
      Fin (1 + Fintype.card {i // p i = 1} + Fintype.card {i // 2 ≤ p i}) :=
    (Equiv.sumCongr eAB eC).trans finSumFinEquiv
  let e0 : ι ≃ Fin (1 + Fintype.card {i // p i = 1} + Fintype.card {i // 2 ≤ p i}) :=
    hι'.symm.trans eABC
  let e : ι ≃ Fin ((Fintype.card {i // p i = 1} + Fintype.card {i // 2 ≤ p i}) + 1) :=
    e0.trans (finCongr (by omega))
  have hblock0 : ∀ i, p i = 0 → (e i).val = 0 := by
    intro i hi
    simp [e, e0, eABC, eAB, hι', hι, hsplit, hi]
  have hblock1 : ∀ i, p i = 1 → 1 ≤ (e i).val ∧
      (e i).val ≤ Fintype.card {i // p i = 1} := by
    intro i hi
    simp [e, e0, eABC, eAB, hι', hι, hsplit, hi]
    have h := (eB (hB ⟨⟨i, by omega⟩, hi⟩)).is_lt
    omega
  have hblock2 : ∀ i, 2 ≤ p i → Fintype.card {i // p i = 1} < (e i).val := by
    intro i hi
    have h0 : ¬ p i = 0 := by omega
    have h1 : ¬ p i = 1 := by omega
    simp [e, e0, eABC, eAB, hι', hι, hsplit, h0, h1]
    omega
  have he0 : e i₀ = 0 := by
    apply Fin.ext
    exact hblock0 i₀ hp0
  refine ⟨Fintype.card {i // p i = 1} + Fintype.card {i // 2 ≤ p i},
    Fintype.card {i // p i = 1}, by omega, e, he0, φ₀.reindex e, rfl,
    fun j => 2 * p (e.symm j), fun j => rfl, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨a, ha⟩ := hφ₀ (e.symm j)
    exact ⟨p (e.symm j), a, rfl, by
      rw [Module.Basis.reindex_apply]; exact ha⟩
  · have he0symm : e.symm 0 = i₀ := by
      rw [Equiv.symm_apply_eq]; exact he0.symm
    rw [Module.Basis.reindex_apply, he0symm]; exact hunit₀
  · intro j hj1 hj2
    have htri : p (e.symm j) = 0 ∨ p (e.symm j) = 1 ∨ 2 ≤ p (e.symm j) := by omega
    have hej : e (e.symm j) = j := e.apply_symm_apply j
    have hval : (e (e.symm j)).val = j.val := by rw [hej]
    rcases htri with h0 | h1 | h2
    · have := hblock0 (e.symm j) h0
      omega
    · simp [h1]
    · have := hblock2 (e.symm j) h2
      omega
  · intro j hj
    refine ⟨p (e.symm j), ?_, rfl⟩
    have htri : p (e.symm j) = 0 ∨ p (e.symm j) = 1 ∨ 2 ≤ p (e.symm j) := by omega
    have hej : e (e.symm j) = j := e.apply_symm_apply j
    have hval : (e (e.symm j)).val = j.val := by rw [hej]
    rcases htri with h0 | h1 | h2
    · have := hblock0 (e.symm j) h0
      omega
    · have := hblock1 (e.symm j) h1
      omega
    · exact h2

end HodgeAtoms
