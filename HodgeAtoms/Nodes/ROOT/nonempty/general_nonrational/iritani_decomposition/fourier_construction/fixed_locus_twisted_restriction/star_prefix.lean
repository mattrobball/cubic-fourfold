module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- Glue all branches except the last, keeping every unpaired label and in
particular the section needed for the final one-node gluing. -/
theorem bigJFixed_star_prefix {S V : Scheme.{0}} {q : V ⟶ S} [LocallyOfFiniteType q] {n : ℕ}
    {m : Fin (n+2) → ℕ} (A : ∀ i, PrestableMap q (m i))
    (hg : ∀ i, Stack.GenusZero (A i).curve.toBase)
    (u : Fin (n+1) ↪ Fin (m 0)) (v : ∀ w : Fin (n+1), Fin (m w.succ))
    (he : ∀ w, (A 0).ev (u w) = (A w.succ).ev (v w)) :
    let B := fun i : Fin (n+1) => A i.castSucc
    ∃ (k : ℕ) (P : PrestableMap q k) (j : Fin k) (p : ∀ i, (B i).curve.total ⟶ P.curve.total),
      Stack.GenusZero P.curve.toBase ∧ (P.IsStableMap ↔ ∀ i, (B i).IsStableMap) ∧
      (∀ i, IsClosedImmersion (p i)) ∧ (∀ i, p i ≫ P.map = (B i).map) ∧
      (A 0).curve.marking (u (Fin.last n)) ≫ p 0 = P.curve.marking j ∧
      P.ev j = (A (Fin.last (n+1))).ev (v (Fin.last n)) ∧
      (∀ w : Fin n, (B 0).curve.marking (u w.castSucc) ≫ p 0 =
        (B w.succ).curve.marking (v w.castSucc) ≫ p w.succ) ∧
      ∀ (Z : Scheme.{0}) (f : ∀ i, (B i).curve.total ⟶ Z),
        (∀ w : Fin n, (B 0).curve.marking (u w.castSucc) ≫ f 0 =
          (B w.succ).curve.marking (v w.castSucc) ≫ f w.succ) →
        ∃! b : P.curve.total ⟶ Z, ∀ i, p i ≫ b = f i := by
  classical
  intro B
  let M := fun i : Fin (n+1) => m i.castSucc
  let U : Fin n ↪ Fin (M 0) := ⟨fun w => u w.castSucc,
    fun _ _ h => Fin.castSucc_injective _ (u.injective h)⟩
  let W : ∀ w : Fin n, Fin (M w.succ) := fun w => v w.castSucc
  let L := Σ i, Fin (M i)
  let Free := fun t : L => (∀ w : Fin n, t ≠ ⟨0,U w⟩) ∧ (∀ w : Fin n, t ≠ ⟨w.succ,W w⟩)
  let e := (Fintype.equivFin {t : L // Free t}).symm
  let a := fun j => (e j).val
  have inj : Function.Injective a := fun _ _ h => e.injective (Subtype.ext h)
  have full (i) (y : Fin (M i)) : (∃ j, (⟨i,y⟩ : L) = a j) ∨
      (∃ w : Fin n, (⟨i,y⟩ : L) = ⟨0,U w⟩) ∨ ∃ w : Fin n, (⟨i,y⟩ : L) = ⟨w.succ,W w⟩ := by
    by_cases h : Free ⟨i,y⟩
    · exact .inl ⟨e.symm ⟨_,h⟩, by simp [a]⟩
    · right
      by_contra! hf
      exact h hf
  have free : Free ⟨0,u (Fin.last n)⟩ := by
    constructor
    · intro w h
      exact Fin.castSucc_ne_last w (u.injective (eq_of_heq (Sigma.mk.inj h).2).symm)
    · intro w h
      exact w.succ_ne_zero (congrArg Sigma.fst h.symm)
  let j := e.symm ⟨_, free⟩
  have hj : a j = ⟨0,u (Fin.last n)⟩ := by simp [a,j]
  obtain ⟨P,p,hP,stable,closed,maps,nodes,marks,ev,desc,_⟩ :=
    bigJFixed_star (m := M) B (fun i => hg i.castSucc) U W (fun w => he w.castSucc)
      (fun i => (a i).1) (fun i => (a i).2) inj (fun i => (e i).property.1)
      (fun i => (e i).property.2) full
  refine ⟨_,P,j,p,hP,stable,closed,maps,?_,?_,nodes,desc⟩
  · let sectionMap := fun t : L => (B t.1).curve.marking t.2 ≫ p t.1
    exact (congrArg sectionMap hj.symm).trans (marks j)
  · let eval := fun t : L => (B t.1).ev t.2
    exact (ev j).trans ((congrArg eval hj).trans (he (Fin.last n)))

end HodgeAtoms
