module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.clutch_count
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutch_cover
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- A three-special-point contracted component through a surviving left marking remains exceptional on the glued geometric fibre. -/
theorem qrrGluedException {V S : Scheme.{0}} {q : V ⟶ S}  {n₁ n₂ k : ℕ}
    (i₁ : Fin n₁) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k)
    (A : PrestableMap q n₁) (B : PrestableMap q n₂)
    (hA : Stack.GenusZero A.curve.toBase) (hB : Stack.GenusZero B.curve.toBase)
    (G : PrestableMap q k) (hg : Stack.GenusZero G.curve.toBase)
    (a : A.curve.total ⟶ G.curve.total) (b : B.curve.total ⟶ G.curve.total)
    [IsClosedImmersion a] [IsClosedImmersion b]
    (P : IsPushout (A.curve.marking i₁) (B.curve.marking i₂) a b)
    (ma : a ≫ G.map = A.map) (mb : b ≫ G.map = B.map)
    (la : ∀ t : {t // t ≠ i₁}, A.curve.marking t.1 ≫ a = G.curve.marking (e (.inl t)))
    (lb : ∀ t : {t // t ≠ i₂}, B.curve.marking t.1 ≫ b = G.curve.marking (e (.inr t)))
    (x : Fin n₁) (w : Fin k) (hx : A.curve.marking x ≫ a = G.curve.marking w)
    (K : Type) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
    (E : Set (A.pullback t).curve.total) (h : (A.pullback t).IsContractedComponent E)
    (he : {(A.pullback t).curve.marking x (IsLocalRing.closedPoint K)} ⊆ E)
    (hn : specialPointCount (A.pullback t).curve h.mem_irreducibleComponents.1.genericPoint = 3) :
    ∃ (D : Set (G.pullback t).curve.total) (hd : (G.pullback t).IsContractedComponent D),
      {(G.pullback t).curve.marking w (IsLocalRing.closedPoint K)} ⊆ D ∧
      specialPointCount (G.pullback t).curve hd.mem_irreducibleComponents.1.genericPoint = 3 ∧
      pullback.fst G.curve.toBase t '' D = (pullback.fst A.curve.toBase t ≫ a) '' E := by
  let m : Fin 2 → ℕ := Fin.cons n₁ (fun _ => n₂)
  let F : ∀ i, PrestableMap q (m i) := Fin.cons A (fun _ => B)
  let node : (Σ i, Fin (m i)) → Prop := fun x => x = ⟨0, i₁⟩ ∨ x = ⟨1, i₂⟩
  let lab : OneNodeMarks i₁ i₂ → Σ i, Fin (m i) :=
    Sum.elim (fun t => ⟨0, t.1⟩) (fun t => ⟨1, t.1⟩)
  let j : ∀ i, (F i).curve.total ⟶ G.curve.total := Fin.cons a (fun _ => b)
  have hj : ∀ i, IsClosedImmersion (j i) := Fin.cases (inferInstanceAs (IsClosedImmersion a))
    (fun _ => inferInstanceAs (IsClosedImmersion b))
  have hm : ∀ i, j i ≫ G.map = (F i).map := Fin.cases ma (fun _ => mb)
  have hb (i) : j i ≫ G.curve.toBase = (F i).curve.toBase := by
    rw [← G.w, ← Category.assoc, hm, (F i).w]
  let s : ∀ _ : Fin 1, S ⟶ (F 0).curve.total := fun _ => A.curve.marking i₁
  let u : ∀ l : Fin 1, S ⟶ (F l.succ).curve.total := fun _ => B.curve.marking i₂
  have hi : ∀ l, s l ≫ j 0 = u l ≫ j l.succ := fun _ => P.w
  have hu (Z : Scheme.{0}) (f : ∀ i, (F i).curve.total ⟶ Z)
      (hw : ∀ l, s l ≫ f 0 = u l ≫ f l.succ) :
      ∃! g : G.curve.total ⟶ Z, ∀ i, j i ≫ g = f i := by
    let g := P.desc (f 0) (f 1) (hw 0)
    have hl : a ≫ g = f 0 := P.inl_desc _ _ _
    have hr : b ≫ g = f 1 := P.inr_desc _ _ _
    refine ⟨g,Fin.cases hl (fun l => ?_),fun y hy =>
      P.hom_ext ((hy 0).trans hl.symm) ((hy 1).trans hr.symm)⟩
    obtain rfl : l = 0 := Subsingleton.elim _ _
    exact hr
  have cover := bigJFixed_clutch_cover (fun i => (F i).curve.total) j (fun _ => 0) Fin.succ s u hi hu
  have hgen : ∀ i, Stack.GenusZero (F i).curve.toBase := Fin.cases hA (fun _ => hB)
  have marks := bigJFixed_star_marks (n := 1) F hgen
    ⟨fun _ => i₁, fun _ _ _ => Subsingleton.elim _ _⟩ (fun _ => i₂)
    (fun j => (lab (e.symm j)).1) (fun j => (lab (e.symm j)).2)
    (by
      intro i
      refine Fin.cases ?_ (fun l => ?_) i
      · intro y
        by_cases hy : y = i₁
        · exact Or.inr (Or.inl ⟨0, by rw [hy]; rfl⟩)
        · refine Or.inl ⟨e (.inl ⟨y, hy⟩), ?_⟩
          exact congrArg lab (e.symm_apply_apply (.inl ⟨y, hy⟩)).symm
      · obtain rfl : l = 0 := Subsingleton.elim _ _
        intro y
        by_cases hy : y = i₂
        · exact Or.inr (Or.inr ⟨0, by rw [hy]⟩)
        · refine Or.inl ⟨e (.inr ⟨y, hy⟩), ?_⟩
          exact congrArg lab (e.symm_apply_apply (.inr ⟨y, hy⟩)).symm)
    G j hb hi (by
      intro l
      obtain ⟨v,rfl⟩ := e.surjective l
      rw [e.symm_apply_apply]
      cases v with
      | inl z => exact la z
      | inr z => exact lb z) hu
  let L : PrestableMap G.curve.toBase n₁ := ⟨A.curve,a,hb 0⟩
  let r := (L.pullback t).map
  obtain ⟨hd,eq⟩ := qrrClutchFiber F G hgen hg j hm cover marks K t 0 (E := E) h
  refine ⟨r '' E,hd,?_,eq.trans hn,?_⟩
  · have eqm : (A.pullback t).curve.marking x ≫ r = (G.pullback t).curve.marking w := by
      apply pullback.hom_ext (f := G.curve.toBase) (g := t)
      · erw [Category.assoc,L.pullback_map_fst,← Category.assoc,
          A.curve.pullback_marking_fst, G.curve.pullback_marking_fst, Category.assoc]
        exact congrArg (t ≫ ·) hx
      · erw [Category.assoc,(L.pullback t).w,A.curve.pullback_marking_snd,G.curve.pullback_marking_snd]
    exact Set.singleton_subset_iff.mpr ⟨_,he rfl,congrArg
      (fun z : Spec (.of K) ⟶ (G.pullback t).curve.total => z (IsLocalRing.closedPoint K)) eqm⟩
  · refine (Set.image_image (⇑(pullback.fst G.curve.toBase t)) (⇑r) E).trans ?_
    exact congrArg (fun z : (A.pullback t).curve.total ⟶ G.curve.total => z '' E)
      (L.pullback_map_fst t)

end HodgeAtoms
