module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_prefix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_step
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- Propagate classes through a simultaneous gluing with at least one node.
The one-node rule only has to hold on genus-zero maps. The result applies
to any numbering of the output markings. -/
theorem bigJFixed_star_additive {S V : Scheme.{0}} {q : V ⟶ S} [LocallyOfFiniteType q]
    {Γ : Type*} [AddCommMonoid Γ] (D : ∀ {l}, PrestableMap q l → Γ → Prop)
    (step : ∀ {i j k} (A : PrestableMap q i) (B : PrestableMap q j) (G : PrestableMap q k),
      Stack.GenusZero A.curve.toBase → Stack.GenusZero B.curve.toBase →
      Stack.GenusZero G.curve.toBase → ∀ (a : Fin i) (b : Fin j) (α β : Γ),
      D A α → D B β → ∀ (f : A.curve.total ⟶ G.curve.total) (g : B.curve.total ⟶ G.curve.total),
      IsPushout (A.curve.marking a) (B.curve.marking b) f g →
      f ≫ G.map = A.map → g ≫ G.map = B.map → D G (α + β))
    {n k : ℕ} {m : Fin (n+2) → ℕ} (A : ∀ i, PrestableMap q (m i))
    (hg : ∀ i, Stack.GenusZero (A i).curve.toBase)
    (u : Fin (n+1) ↪ Fin (m 0)) (v : ∀ w : Fin (n+1), Fin (m w.succ))
    (he : ∀ w, (A 0).ev (u w) = (A w.succ).ev (v w))
    (d : Fin (n+2) → Γ) (hd : ∀ i, D (A i) (d i))
    (G : PrestableMap q k) (hG : Stack.GenusZero G.curve.toBase)
    (ι : ∀ i, (A i).curve.total ⟶ G.curve.total) (hm : ∀ i, ι i ≫ G.map = (A i).map)
    (hn : ∀ w, (A 0).curve.marking (u w) ≫ ι 0 = (A w.succ).curve.marking (v w) ≫ ι w.succ)
    (univ : ∀ (Z : Scheme.{0}) (f : ∀ i, (A i).curve.total ⟶ Z),
      (∀ w, (A 0).curve.marking (u w) ≫ f 0 = (A w.succ).curve.marking (v w) ≫ f w.succ) →
        ∃! b : G.curve.total ⟶ Z, ∀ i, ι i ≫ b = f i) :
    D G (∑ i, d i) := by
  induction n generalizing k with
  | zero =>
    have push : IsPushout ((A 0).curve.marking (u 0)) ((A 1).curve.marking (v 0)) (ι 0) (ι 1) := by
      refine IsPushout.mk' (hn 0) ?_ ?_
      · intro Z f g hf hg'
        have uq := univ Z (fun i => ι i ≫ f) (fun i => by rw [← Category.assoc, hn, Category.assoc])
        refine uq.unique (fun _ => rfl) ?_
        intro i
        fin_cases i
        · exact hf.symm
        · exact hg'.symm
      · intro Z f g h
        let a : ∀ i : Fin 2, (A i).curve.total ⟶ Z := Fin.cons f (fun i => by
          obtain rfl : i = 0 := by omega
          exact g)
        have a0 : a 0 = f := by simp [a]
        have a1 : a 1 = g := by rfl
        obtain ⟨b,hb,_⟩ := univ Z a (by
          intro i
          obtain rfl : i = 0 := by omega
          exact h)
        exact ⟨b,(hb 0).trans a0,(hb 1).trans a1⟩
    rw [Fin.sum_univ_two]
    exact step _ _ _ (hg 0) (hg 1) hG _ _ _ _ (hd 0) (hd 1) _ _ push (hm 0) (hm 1)
  | succ n ih =>
    obtain ⟨l,P,j,p,hP,_,_,maps,mark,_,nodes,desc⟩ := bigJFixed_star_prefix A hg u v he
    let U : Fin (n+1) ↪ Fin (m 0) :=
      ⟨fun i => u i.castSucc, fun _ _ h => Fin.castSucc_injective _ (u.injective h)⟩
    have degree := ih (m := fun i => m i.castSucc) (fun i => A i.castSucc)
      (fun i => hg i.castSucc) U (fun i => v i.castSucc) (fun i => he i.castSucc)
      (fun i => d i.castSucc) (fun i => hd i.castSucc) P hP p maps nodes desc
    obtain ⟨a,ha,push⟩ := bigJFixed_star_step (fun i => (A i).curve.total)
      (fun w => (A 0).curve.marking (u w)) (fun w => (A w.succ).curve.marking (v w))
      p ι nodes hn desc univ
    rw [mark] at push
    have haG : a ≫ G.map = P.map := by
      have uq := desc V (fun i => p i ≫ P.map) (fun i => by erw [← Category.assoc, nodes, Category.assoc])
      refine uq.unique (fun i => ?_) (fun _ => rfl)
      erw [← Category.assoc, ha, hm, maps]
    rw [Fin.sum_univ_castSucc]
    exact step P _ G hP (hg (Fin.last _)) hG j (v (Fin.last _)) _ _ degree
      (hd (Fin.last _)) a _ push haG (hm (Fin.last _))

end HodgeAtoms
