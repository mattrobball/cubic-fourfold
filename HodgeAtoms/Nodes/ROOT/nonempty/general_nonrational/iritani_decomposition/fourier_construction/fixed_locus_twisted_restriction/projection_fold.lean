module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_fold
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_product
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "Arr" => StackInGroupoids.Hom
local notation "Cell(" f "," g ")" => @Iso _ Pseudofunctor.StrongTrans.homCategory f g
local notation "PB(" f "," B ")" => stackFiniteLocallyFree_pullback f B
local notation "Et(" F ")" => stackFiniteLocallyFree_toEtale F
local notation "Vec" => StackFiniteLocallyFreeModule
local notation "Hom" => StackOver.Hom
local notation "cmp(" f "," g ")" => @CategoryStruct.comp (Over (schemeStack _)) inferInstance _ _ _ f g

/-- Slice cancellation identifies the recursive sum with the pullbacks
along the actual projections, after any further map to the top slice. -/
theorem bigJFixed_projection_fold {S : Scheme.{0}} {m : ℕ}
    (B : Fin (m+1) → StackOver S) (X H : ∀ k : ℕ, (Fin k → Fin m) → StackOver S)
    (f : ∀ k e, Hom (H k e) (X k e)) (r : ∀ k e, Hom (X k e) (H k e))
    (c : ∀ k e, Hom (X k e) (B (Fin.last m)))
    (w : ∀ k e (i : Fin k), Hom (X k e) (B (e i).castSucc))
    (p : ∀ k (e : Fin (k+1) → Fin m), Hom (X (k+1) e) (X k (fun j => e j.succ)))
    (q : ∀ k (e : Fin (k+1) → Fin m), Hom (X (k+1) e) (B (e 0).castSucc))
    (step : ∀ k e, w (k+1) e 0 = q k e ∧
      (∀ i : Fin k, w (k+1) e i.succ = cmp(p k e,w k (fun j => e j.succ) i)) ∧
      c (k+1) e = cmp(p k e,c k (fun j => e j.succ)))
    (cancel : ∀ k e, ∀ {Q A D : StackOver S} (t : Hom Q (X k e)) (v : Hom (X k e) A)
        (p : Hom Q A) (g : Hom A D),
        Nonempty Cell(t.left.vcomp v.left,p.left) →
        Nonempty Cell((t.left.vcomp (r k e).left).vcomp ((f k e).left.vcomp (v.left.vcomp g.left)),p.left.vcomp g.left))
    (V : ∀ i, Vec (B i).X) (W : ∀ k e, Vec (H k e).X) :
    let l := Fin.last m
    (∀ e, X 0 e = B l ∧ H 0 e = B l ∧ HEq (f 0 e) (𝟙 (B l).toOver) ∧
      HEq (c 0 e) (𝟙 (B l).toOver) ∧ HEq (W 0 e) (V l)) →
    (∀ k (e : Fin (k+1) → Fin m),
      let t := fun i : Fin k => e i.succ
      W (k+1) e = stackFiniteLocallyFree_biprod
        (PB((f (k+1) e).left.vcomp ((p k e).left.vcomp (r k t).left),W k t))
        (PB((f (k+1) e).left.vcomp ((q k e).left.vcomp (𝟙 (B (e 0).castSucc).X.toSchPseudofunctor)),V (e 0).castSucc))) →
    let proj : ∀ i, Hom (X m id) (B i) :=
      Fin.lastCases (motive := fun i => Hom (X m id) (B i)) (c m id) (w m id)
    ∀ {D : StackInGroupoids.{0}} (j : Arr D (H m id).X),
    let rows := fun i => PB(j.vcomp ((f m id).left.vcomp (proj i).left),V i)
    Nonempty (Et(PB(j,W m id)) ≅ Et((List.ofFn rows).foldr stackFiniteLocallyFree_biprod
      (stackFiniteLocallyFree_zero D))) := by
  intro l seed add proj D j rows
  have start {Z U A : StackOver S} (a : Hom U Z) (b : Hom Z A)
      (hz : Z = A) (hu : U = A) (ha : HEq a (𝟙 A.toOver)) (hb : HEq b (𝟙 A.toOver)) :
      let u := (eqToHom (congrArg StackOver.toOver hu)).left
      HEq u (𝟙 A.X.toSchPseudofunctor) ∧ Nonempty Cell(u,a.left.vcomp b.left) := by
    subst Z U
    cases eq_of_heq ha
    cases eq_of_heq hb
    exact ⟨HEq.rfl,⟨(Bicategory.leftUnitor (B := SchPseudofunctor.{0})
      (𝟙 A.X.toSchPseudofunctor)).symm⟩⟩
  let PL := fun k (e : Fin (k+1) → Fin m) =>
    (f (k+1) e).left.vcomp ((p k e).left.vcomp (r k (fun i => e i.succ)).left)
  let PR := fun k (e : Fin (k+1) → Fin m) =>
    (f (k+1) e).left.vcomp ((q k e).left.vcomp (𝟙 (B (e 0).castSucc).X.toSchPseudofunctor))
  let last : ∀ k e, Arr (H k e).X (B l).X := fun k =>
    Nat.casesOn (motive := fun k => ∀ e, Arr (H k e).X (B l).X) k
      (fun e => (eqToHom (congrArg StackOver.toOver (seed e).2.1)).left)
      (fun k e => (f (k+1) e).left.vcomp (c (k+1) e).left)
  have compare (k) (e : Fin k → Fin m) :
      Nonempty Cell(last k e,(f k e).left.vcomp (c k e).left) := by
    cases k with
    | zero =>
      obtain ⟨hx,hh,hf,hc,_⟩ := seed e
      exact (start _ _ hx hh hf hc).2
    | succ k => exact ⟨Iso.refl _⟩
  let line := fun k e i => (f k e).left.vcomp (w k e i).left
  have tail (k) (e : Fin (k+1) → Fin m) {A : StackOver S}
      (g : Hom (X k (fun i => e i.succ)) A) :
      Nonempty Cell((PL k e).vcomp ((f k (fun i => e i.succ)).left.vcomp g.left),
        (f (k+1) e).left.vcomp ((p k e).left.vcomp g.left)) := by
    let t := fun i : Fin k => e i.succ
    let v : Hom (X k t) (X k t) := 𝟙 (X k t).toOver
    obtain ⟨u⟩ := cancel k t (p k e) v (p k e) g
      ⟨Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (p k e).left⟩
    let a := (p k e).left.vcomp (r k t).left
    let b := (f k t).left
    exact ⟨Bicategory.associator (B := SchPseudofunctor.{0}) (f (k+1) e).left a (b.vcomp g.left) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (f (k+1) e).left
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b
            (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g.left).symm) ≪≫ u)⟩
  rw [List.ofFn_succ_last]
  refine bigJFixed_arm_fold (fun i => (B i).X) V (fun k e => (H k e).X) W last line PL PR
    ?_ ?_ D m id j (j.vcomp ((f m id).left.vcomp (proj l).left))
    (fun i => j.vcomp ((f m id).left.vcomp (proj i.castSucc).left)) ?_ ?_
  · intro e
    obtain ⟨hx,hh,hf,hc,hw⟩ := seed e
    exact ⟨congrArg StackOver.X hh,(start _ _ hx hh hf hc).1,hw⟩
  · intro k e t
    refine ⟨add k e,?_,?_,?_⟩
    · refine ⟨Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (PL k e)
        (compare k t).some ≪≫ ?_ ≪≫ (compare (k+1) e).some.symm⟩
      rw [(step k e).2.2]
      exact (tail k e (c k t)).some
    · unfold line
      rw [(step k e).1]
      exact ⟨Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (f (k+1) e).left
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (q k e).left)⟩
    · intro i
      unfold line
      rw [(step k e).2.1 i]
      exact tail k e _
  · dsimp only [proj,l]
    rw [Fin.lastCases_last]
    exact ⟨Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) j (compare m id).some⟩
  · intro i
    dsimp only [proj]
    rw [Fin.lastCases_castSucc]
    exact ⟨Iso.refl _⟩

end HodgeAtoms.Stack
