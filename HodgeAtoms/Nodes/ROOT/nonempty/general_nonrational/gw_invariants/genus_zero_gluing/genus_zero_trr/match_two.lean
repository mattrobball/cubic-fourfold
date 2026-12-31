module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.matched_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.label_fold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_dilaton.step_comm

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms
open Stack
open scoped Classical

/-- A compatible two-input operation carries the two descendant classes
with zero node powers to the fold on all surviving labels. -/
@[blueprint "HodgeAtoms.trrMatch_two"]
theorem trrMatch_two (Y : SmoothProjectiveComplexVariety)
    (β δ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {s : ℕ} (I : Finset (Fin s)) (k l m : ℕ) (p : Fin s → ℕ)
    (T : ∀ a b : ℤ, rationalChowGroup (stableMapDMRealization Y (I.card + 2) δ).X a →
      rationalChowGroup (stableMapDMRealization Y (Iᶜ.card + 3) (β-δ)).X b →
      ∀ r : ℤ, rationalChowGroup (stableMapDMRealization Y (s + 3) β).X r) :
    let L : Fin (I.card + 1) → Fin (s + 3) :=
      Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ)
    let R : Fin (Iᶜ.card + 2) → Fin (s + 3) :=
      Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ))
    let u : Fin (s+3) → ℕ := Fin.cons k (Fin.cons l (Fin.cons m p))
    let v : Fin (I.card + 2) → ℕ :=
      Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => p (I.orderEmbOfFin rfl t))) 0
    let w : Fin (Iᶜ.card + 3) → ℕ :=
      Fin.cons 0 (Fin.cons l (Fin.cons m (fun t => p (Iᶜ.orderEmbOfFin rfl t))))
    let a := descendantCycleDim Y (I.card + 2) (fun _ => 0) δ
    let b := descendantCycleDim Y (Iᶜ.card + 3) (fun _ => 0) (β-δ)
    let c := descendantCycleDim Y (I.card + 2) v δ
    let d := descendantCycleDim Y (Iᶜ.card + 3) w (β-δ)
    (∀ t i j x y, stableMapPsiPowerStep Y (s+3) β (L t) (T i j x y) =
      T (i-1) j (stableMapPsiPower Y (I.card+2) δ t.castSucc 1 i x) y) →
    (∀ t i j x y, stableMapPsiPowerStep Y (s+3) β (R t) (T i j x y) =
      T i (j-1) x (stableMapPsiPower Y (Iᶜ.card+3) (β-δ) t.succ 1 j y)) →
    ((List.finRange (s+3)).flatMap (fun i => List.replicate (u i) i)).foldl
      (fun z i => stableMapPsiPowerStep Y (s+3) β i z)
      (T a b (virtualFundamentalClass Y (I.card+2) δ a)
        (virtualFundamentalClass Y (Iᶜ.card+3) (β-δ) b)) =
    T c d (descendantPsiCapClass Y (I.card+2) δ v c)
      (descendantPsiCapClass Y (Iᶜ.card+3) (β-δ) w d) := by
  intro L R u v w a b c d hl hr
  let LL : Fin (I.card+2) → Fin (s+3) := Fin.snoc (α := fun _ => Fin (s+3)) L 0
  let RR : Fin (Iᶜ.card+3) → Fin (s+3) := Fin.cons 0 R
  let V := ∀ r : ℤ, rationalChowGroup (stableMapDMRealization Y (s+3) β).X r
  let step := fun (z : V) i => stableMapPsiPowerStep Y (s+3) β i z
  let y := virtualFundamentalClass Y (Iᶜ.card+3) (β-δ) b
  let x := descendantPsiCapClass Y (I.card+2) δ v c
  have left := trrMatch_fold Y (I.card+2) δ v (fun z i => step z (LL i))
    (fun i t => T i b t y) (by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [v]
      · intro _ r z
        simp only [LL, Fin.snoc_castSucc]
        exact hl j r b z y)
  have right := trrMatch_fold Y (Iᶜ.card+3) (β-δ) w (fun z i => step z (RR i))
    (fun j t => T c j x t) (by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [w]
      · intro _ r z
        simp only [RR, Fin.cons_succ]
        exact hr j c r x z)
  have vl (i : Fin (I.card+1)) : v i.castSucc = u (L i) := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp only [v, Fin.snoc_castSucc, u, L, Fin.cons_succ, Fin.cons_zero]
  have wr (i : Fin (Iᶜ.card+2)) : w i.succ = u (R i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun t => ?_) j <;> simp only [w, u, R, Fin.cons_succ, Fin.cons_zero]; rfl
  have eqL : v (Fin.last _) = 0 := by simp [v]
  have eqR : w 0 = 0 := rfl
  rw [List.finRange_succ_last (n := I.card+1)] at left
  rw [List.finRange_succ (n := Iᶜ.card+2)] at right
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.flatMap_map,
    eqL, eqR, List.replicate_zero, List.append_nil, List.nil_append, vl, wr] at left right
  have push {n : ℕ} (e : Fin n → Fin (s+3)) (a : List (Fin n)) (z : V) :
      (a.flatMap (fun i => List.replicate (u (e i)) i)).foldl (fun z i => step z (e i)) z =
      (a.flatMap (fun i => List.replicate (u (e i)) i.castSucc)).foldl
        (fun z i => step z (Fin.snoc (α := fun _ => Fin (s+3)) e 0 i)) z := by
    simpa only [List.map_flatMap, List.map_replicate, Function.comp_def, Fin.snoc_castSucc]
      using (List.foldl_map (f := Fin.castSucc) (g := fun z i => step z
        (Fin.snoc (α := fun _ => Fin (s+3)) e 0 i))
        (l := a.flatMap (fun i => List.replicate (u (e i)) i)) (init := z)).symm
  have pushR {n : ℕ} (e : Fin n → Fin (s+3)) (a : List (Fin n)) (z : V) :
      (a.flatMap (fun i => List.replicate (u (e i)) i)).foldl (fun z i => step z (e i)) z =
      (a.flatMap (fun i => List.replicate (u (e i)) i.succ)).foldl
        (fun z i => step z (Fin.cons (α := fun _ => Fin (s+3)) 0 e i)) z := by
    simpa only [List.map_flatMap, List.map_replicate, Function.comp_def, Fin.cons_succ]
      using (List.foldl_map (f := Fin.succ) (g := fun z i => step z (Fin.cons (α := fun _ => Fin (s+3)) 0 e i))
        (l := a.flatMap (fun i => List.replicate (u (e i)) i)) (init := z)).symm
  refine (trrLabel_fold I step (fun z i j => stableMapPsiPowerStep_comm Y _ β j i z) u _).trans ?_
  exact (congrArg (fun q => ((List.finRange (Iᶜ.card+2)).flatMap
    (fun i => List.replicate (u (R i)) i)).foldl (fun z i => step z (R i)) q)
    ((push L _ _).trans left)).trans ((pushR R _ _).trans right)

end HodgeAtoms
