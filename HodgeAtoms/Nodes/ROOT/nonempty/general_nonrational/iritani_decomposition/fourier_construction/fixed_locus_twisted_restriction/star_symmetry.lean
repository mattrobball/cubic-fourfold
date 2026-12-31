module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.infinite_contact_fixed_stabilizer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_iso
public section
open AlgebraicGeometry CategoryTheory Opposite Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The identity on a fixed central piece glues with the pointed
lifts on the branches to a lift on the whole family. -/
theorem bigJFixed_star_symmetry {S : Scheme.{0}} (T : Grp (Over S))
    {F Y : Over S} [ModObj T.X Y] (i : F ⟶ Y)
    (fixed : i ∈ (fixedPointFunctor T.X Y).obj (op F))
    (U : Over S) (g : U ⟶ T.X) {n k : ℕ} {m : Fin (n+1) → ℕ}
    (G : PrestableMap (pullback.snd Y.hom U.hom) k)
    (A : ∀ j, PointedPrestableFamily U.left (m j))
    (u : Fin n → Fin (m 0)) (v : ∀ w : Fin n, Fin (m w.succ))
    (c : Fin k → Fin (n+1)) (a : ∀ l, Fin (m (c l)))
    (b : ∀ j, (A j).total ⟶ G.curve.total)
    (hn : ∀ w, (A 0).marking (u w) ≫ b 0 = (A w.succ).marking (v w) ≫ b w.succ)
    (hm : ∀ l, (A (c l)).marking (a l) ≫ b (c l) = G.curve.marking l)
    (glue : ∀ (Z : Scheme.{0}) (f : ∀ j, (A j).total ⟶ Z),
      (∀ w, (A 0).marking (u w) ≫ f 0 = (A w.succ).marking (v w) ≫ f w.succ) →
        ∃! h : G.curve.total ⟶ Z, ∀ j, b j ≫ h = f j)
    (core : ∃ z, b 0 ≫ G.map ≫ pullback.fst _ _ = z ≫ i.left) :
    let h := ((TargetPresheafAction.ofModObj T Y).act U g).hom
    (∀ w : Fin n, ∃ e : A w.succ ≅ A w.succ,
      e.hom.hom ≫ b w.succ ≫ G.map = b w.succ ≫ G.map ≫ h) →
    ∃ e : G.curve ≅ G.curve, e.hom.hom ≫ G.map = G.map ≫ h := by
  intro h branch
  have each (j) : ∃ e : A j ≅ A j,
      e.hom.hom ≫ b j ≫ G.map = b j ≫ G.map ≫ h := by
    cases j using Fin.cases with
    | succ w => exact branch w
    | zero =>
      obtain ⟨z,hz⟩ := core
      refine ⟨Iso.refl _,?_⟩
      change 𝟙 _ ≫ b 0 ≫ G.map = _
      rw [Category.id_comp,← Category.assoc]
      symm
      apply targetPresheafAction_ofModObj_eq_self_of_fixed T Y U g
      intro Q y
      have hy : y.left = z ≫ i.left := (Category.assoc _ _ _).trans hz
      let p : Q ⟶ F := Over.homMk z (by rw [← Over.w i,← Category.assoc,← hy,Over.w])
      have hp : p ≫ i = y := Over.OverMorphism.ext hy.symm
      rw [← hp]
      exact (fixedPointFunctor T.X Y).map p.op fixed
  choose e he using each
  let E := fun j => asIso (e j).hom.hom
  have marks (j l) : (A j).marking l ≫ (E j).hom = (A j).marking l :=
    (e j).hom.marking_comp_hom l
  obtain ⟨D,⟨_,hd⟩,_⟩ := bigJFixed_star_iso G G h
    ((TargetPresheafAction.ofModObj T Y).act_snd U g)
    (fun w => (A 0).marking (u w)) (fun w => (A w.succ).marking (v w))
    (fun w => (A 0).marking (u w)) (fun w => (A w.succ).marking (v w))
    b b hn hn glue glue E (fun w => marks _ _) (fun w => marks _ _)
    (fun j => (he j).symm) c (fun l => (A (c l)).marking (a l)) hm
    (fun l => by rw [← Category.assoc,marks,hm])
  exact ⟨D,hd⟩
end HodgeAtoms
