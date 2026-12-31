module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_map
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
local notation "Hom" => StackOver.Hom
local notation "cmp(" f "," g ")" => @CategoryStruct.comp (Over (schemeStack _)) inferInstance _ _ _ f g

/-- On all test schemes, the successive product evaluations project to
the original arm evaluations. Hence the endpoint agrees with the map
used for the simultaneous matching cut. -/
theorem bigJFixed_product_points {S : Scheme.{0}} {m : ℕ} (F : Over S)
    (K : Fin (m+1) → Over S) (a : ∀ i, K i ⟶ F)
    (L : ∀ k, (Fin k → Fin m) → Over S)
    (p : ∀ k (e : Fin (k+1) → Fin m), L (k+1) e ⟶ L k (fun i => e i.succ))
    (q : ∀ k (e : Fin (k+1) → Fin m), L (k+1) e ⟶ K (e 0).castSucc)
    (r : ∀ k e, (i : Fin k) → (L k e ⟶ K (e i).castSucc)) (s : ∀ k e, L k e ⟶ K (Fin.last m))
    (proj : ∀ k e, r (k+1) e 0 = q k e ∧
        (∀ i : Fin k, r (k+1) e i.succ = p k e ≫ r k (fun j => e j.succ) i) ∧
        s (k+1) e = p k e ≫ s k (fun j => e j.succ))
    (B : Fin (m+1) → StackOver S) (M : ∀ k : ℕ, (Fin k → Fin m) → StackOver S)
    (u : ∀ k (e : Fin (k+1) → Fin m), Hom (M (k+1) e) (M k (fun i => e i.succ)))
    (v : ∀ k (e : Fin (k+1) → Fin m), Hom (M (k+1) e) (B (e 0).castSucc))
    (w : ∀ k e, (i : Fin k) → Hom (M k e) (B (e i).castSucc))
    (c : ∀ k e, Hom (M k e) (B (Fin.last m)))
    (hw : ∀ k e, w (k+1) e 0 = v k e ∧
        (∀ i : Fin k, w (k+1) e i.succ = cmp(u k e,w k (fun j => e j.succ) i)) ∧
        c (k+1) e = cmp(u k e,c k (fun j => e j.succ)))
    (f : ∀ k e, Hom (M k e) (schemeOverStack (L k e)))
    (g : ∀ i, Hom (B i) (schemeOverStack (K i)))
    (base : ∀ e V z, (pt(f 0 e,V).obj z).down.as ≫ (s 0 e).left =
      (pt(g (Fin.last m),V).obj (pt(c 0 e,V).obj z)).down.as)
    (step : ∀ k e V z, let t := (pt(f (k+1) e,V).obj z).down.as
      t ≫ (p k e).left = (pt(f k (fun i => e i.succ),V).obj (pt(u k e,V).obj z)).down.as ∧
      t ≫ (q k e).left = (pt(g (e 0).castSucc,V).obj (pt(v k e,V).obj z)).down.as) :
    let R : ∀ i, L m id ⟶ K i := Fin.snoc (α := fun i => L m id ⟶ K i) (r m id) (s m id)
    let W : ∀ i, Hom (M m id) (B i) :=
      Fin.lastCases (motive := fun i => Hom (M m id) (B i)) (c m id) (w m id)
    let A := schemePowerLift F (m+1) (fun i => R i ≫ a i)
    (∀ V z i, (pt(f m id,V).obj z).down.as ≫ (R i).left =
      (pt(g i,V).obj (pt(W i,V).obj z)).down.as) ∧
    ∀ (b : ∀ i, Hom (B i) (schemeOverStack F)) (β : Hom (M m id) (schemeOverStack (schemePower F (m+1)))),
    (∀ i V z, (pt(g i,V).obj z).down.as ≫ (a i).left = (pt(b i,V).obj z).down.as) →
    (∀ V z i, (pt(β,V).obj z).down.as ≫ WidePullback.π (fun _ : Fin (m+1) => F.hom) i =
      (pt(b i,V).obj (pt(W i,V).obj z)).down.as) →
    ∀ V z, (pt(f m id,V).obj z).down.as ≫ A.left = (pt(β,V).obj z).down.as := by
  intro R W A
  have all (k : ℕ) (e : Fin k → Fin m) (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (z : (M k e).X.toSchPseudofunctor.obj V) :
      (pt(f k e,V).obj z).down.as ≫ (s k e).left =
        (pt(g (Fin.last m),V).obj (pt(c k e,V).obj z)).down.as ∧
      ∀ i, (pt(f k e,V).obj z).down.as ≫ (r k e i).left =
        (pt(g (e i).castSucc,V).obj (pt(w k e i,V).obj z)).down.as := by
    induction k with
    | zero => exact ⟨base e V z,fun i => Fin.elim0 i⟩
    | succ k ih =>
      have h := ih (fun i => e i.succ) (pt(u k e,V).obj z)
      constructor
      · rw [(proj k e).2.2,(hw k e).2.2,Over.comp_left,← Category.assoc,(step k e V z).1]
        exact h.1
      · intro i
        cases i using Fin.cases with
        | zero => rw [(proj k e).1,(hw k e).1]; exact (step k e V z).2
        | succ i =>
          rw [(proj k e).2.1,(hw k e).2.1,Over.comp_left,← Category.assoc,(step k e V z).1]
          exact h.2 i
  have pts : ∀ V z i, (pt(f m id,V).obj z).down.as ≫ (R i).left =
      (pt(g i,V).obj (pt(W i,V).obj z)).down.as := by
    intro V z i
    cases i using Fin.lastCases with
    | last => simp only [R,W,Fin.snoc_last,Fin.lastCases_last]; exact (all m id V z).1
    | cast i => simp only [R,W,Fin.snoc_castSucc,Fin.lastCases_castSucc]; exact (all m id V z).2 i
  refine ⟨pts,?_⟩
  intro b β hb hβ V z
  have h (i : Fin (m+1)) : ((pt(f m id,V).obj z).down.as ≫ A.left) ≫
      WidePullback.π (fun _ : Fin (m+1) => F.hom) i =
      (pt(β,V).obj z).down.as ≫ WidePullback.π (fun _ : Fin (m+1) => F.hom) i := by
    have hi : A.left ≫ WidePullback.π (fun _ : Fin (m+1) => F.hom) i = (R i ≫ a i).left :=
      WidePullback.lift_π _ (L m id).hom (fun i => (R i ≫ a i).left) (fun i => Over.w _) i
    rw [Category.assoc,hi,Over.comp_left,← Category.assoc,pts,hb,hβ]
  apply WidePullback.hom_ext (arrows := fun _ : Fin (m+1) => F.hom)
  · exact h
  · have e := congrArg (fun t => t ≫ F.hom) (h 0)
    simp only [Category.assoc,WidePullback.π_arrow] at e
    exact e
end HodgeAtoms
