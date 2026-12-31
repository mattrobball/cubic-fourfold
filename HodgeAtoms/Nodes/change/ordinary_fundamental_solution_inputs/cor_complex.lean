module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

public section

namespace HodgeAtoms

/-- A correlator family identified by `OrdinaryFundamentalSolutionInputs` is
the complex descendant correlator: on a list of insertions and a final test class it
agrees with the complex multilinear extension, with the given cotangent power on the
test marking and zero elsewhere. -/
theorem ordinaryCorrelator_eq_complexDescendantCorrelator
    (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) (k n : ℕ)
    (xs : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    cor d k (List.ofFn xs) y =
      complexDescendantCorrelator Y (n + 1) (Fin.snoc (fun _ => 0) k) d (Fin.snoc xs y) := by
  classical
  have hML := hIn.2.1
  have hRat := hIn.2.2
  obtain ⟨Bmap, hBmap⟩ := hML d k n
  set G : _root_.MultilinearMap (RingHom.id ℂ)
      (fun _ : Fin (n + 1) => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ℂ :=
    { toFun := fun v => Bmap (fun i => v i.castSucc) (v (Fin.last n))
      map_update_add' := by
        intro _ v i a b
        show Bmap (fun j => Function.update v i (a + b) j.castSucc)
            (Function.update v i (a + b) (Fin.last n)) =
          Bmap (fun j => Function.update v i a j.castSucc)
            (Function.update v i a (Fin.last n)) +
          Bmap (fun j => Function.update v i b j.castSucc)
            (Function.update v i b (Fin.last n))
        by_cases hi : i = Fin.last n
        · subst hi
          have htup : ∀ z, (fun j : Fin n => Function.update v (Fin.last n) z j.castSucc) =
              (fun j : Fin n => v j.castSucc) := by
            intro z
            funext j
            exact Function.update_of_ne (Fin.castSucc_lt_last j).ne z v
          rw [htup (a + b), htup a, htup b, Function.update_self, Function.update_self,
            Function.update_self]
          exact map_add _ _ _
        · obtain ⟨j0, rfl⟩ : ∃ j : Fin n, i = j.castSucc := by
            rcases Fin.eq_castSucc_or_eq_last i with h | h
            · exact h
            · exact absurd h hi
          have htup : ∀ z, (fun j : Fin n => Function.update v j0.castSucc z j.castSucc) =
              Function.update (fun j : Fin n => v j.castSucc) j0 z := by
            intro z
            funext j
            by_cases hj : j = j0
            · subst hj
              simp [Function.update_self]
            · rw [Function.update_of_ne
                (show j.castSucc ≠ j0.castSucc from fun h => hj (Fin.castSucc_inj.mp h)),
                Function.update_of_ne hj]
          have hlast : ∀ z, Function.update v j0.castSucc z (Fin.last n) = v (Fin.last n) :=
            fun z => Function.update_of_ne (Fin.castSucc_lt_last j0).ne.symm z v
          rw [htup (a + b), htup a, htup b, hlast (a + b), hlast a, hlast b,
            MultilinearMap.map_update_add, LinearMap.add_apply]
      map_update_smul' := by
        intro _ v i c a
        show Bmap (fun j => Function.update v i (c • a) j.castSucc)
            (Function.update v i (c • a) (Fin.last n)) =
          (RingHom.id ℂ) c • Bmap (fun j => Function.update v i a j.castSucc)
            (Function.update v i a (Fin.last n))
        by_cases hi : i = Fin.last n
        · subst hi
          have htup : ∀ z, (fun j : Fin n => Function.update v (Fin.last n) z j.castSucc) =
              (fun j : Fin n => v j.castSucc) := by
            intro z
            funext j
            exact Function.update_of_ne (Fin.castSucc_lt_last j).ne z v
          rw [htup (c • a), htup a, Function.update_self, Function.update_self]
          exact map_smul _ _ _
        · obtain ⟨j0, rfl⟩ : ∃ j : Fin n, i = j.castSucc := by
            rcases Fin.eq_castSucc_or_eq_last i with h | h
            · exact h
            · exact absurd h hi
          have htup : ∀ z, (fun j : Fin n => Function.update v j0.castSucc z j.castSucc) =
              Function.update (fun j : Fin n => v j.castSucc) j0 z := by
            intro z
            funext j
            by_cases hj : j = j0
            · subst hj
              simp [Function.update_self]
            · rw [Function.update_of_ne
                (show j.castSucc ≠ j0.castSucc from fun h => hj (Fin.castSucc_inj.mp h)),
                Function.update_of_ne hj]
          have hlast : ∀ z, Function.update v j0.castSucc z (Fin.last n) = v (Fin.last n) :=
            fun z => Function.update_of_ne (Fin.castSucc_lt_last j0).ne.symm z v
          rw [htup (c • a), htup a, hlast (c • a), hlast a,
            MultilinearMap.map_update_smul, LinearMap.smul_apply] } with hGdef
  have hG_rat : ∀ x : Fin (n + 1) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
      G (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ x) =
        (((descendantCorrelators Y (n + 1) (Fin.snoc (fun _ => 0) k)).2 d x : ℚ) : ℂ) := by
    intro x
    have hGapp : G (DirectSum.map (rationalToComplexCohomology
          (TopCat.of (ComplexPoint Y.over))) ∘ x) =
        Bmap (fun i => DirectSum.map (rationalToComplexCohomology
            (TopCat.of (ComplexPoint Y.over))) (x i.castSucc))
          (DirectSum.map (rationalToComplexCohomology
            (TopCat.of (ComplexPoint Y.over))) (x (Fin.last n))) := rfl
    rw [hGapp, hBmap]
    have hofFn : List.ofFn (fun i => DirectSum.map
          (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) (x i.castSucc)) =
        (List.ofFn (fun i => x i.castSucc)).map
          (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))) := by
      simp only [List.ofFn_eq_map, List.map_map, Function.comp_def]
    rw [hofFn]
    have hrat0 := hRat d k (List.ofFn (fun i => x i.castSucc)) (x (Fin.last n))
    have hx : Fin.snoc (fun i => x i.castSucc) (x (Fin.last n)) = x := by
      funext i
      refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
    have hmarks : (List.ofFn (fun i => x i.castSucc) ++ [x (Fin.last n)]) = List.ofFn x := by
      have h1 : List.ofFn (Fin.cons (x (Fin.last n)) Fin.elim0) = [x (Fin.last n)] := by
        simp [List.ofFn_succ]
      have hsnoc : List.ofFn (Fin.snoc (fun i => x i.castSucc) (x (Fin.last n))) =
          List.ofFn (fun i => x i.castSucc) ++ [x (Fin.last n)] := by
        rw [Fin.snoc_eq_append, List.ofFn_fin_append, h1]
      rw [← hsnoc, hx]
    have hrat : cor d k
          ((List.ofFn (fun i => x i.castSucc)).map
            (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))))
          ((DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))))
            (x (Fin.last n))) =
        (((descendantCorrelators Y (List.ofFn (fun i => x i.castSucc) ++ [x (Fin.last n)]).length
            (fun i : Fin (List.ofFn (fun i => x i.castSucc) ++ [x (Fin.last n)]).length =>
              if i.val = (List.ofFn (fun i => x i.castSucc)).length then k else 0)).2 d
            (List.ofFn (fun i => x i.castSucc) ++ [x (Fin.last n)]).get : ℚ) : ℂ) := hrat0
    have hpow : (fun i : Fin (n + 1) => if i.val = n then k else 0) =
        Fin.snoc (fun _ => 0) k := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc_last]
      · intro i
        simp only [Fin.snoc_castSucc, Fin.val_castSucc, ite_eq_right (Nat.ne_of_lt i.isLt)]
    have hvelem : ∀ i : ℕ, ∀ h : i <
        (List.ofFn (fun i => x i.castSucc) ++ [x (Fin.last n)]).length, ∀ h' : i < n + 1,
        (List.ofFn (fun i => x i.castSucc) ++ [x (Fin.last n)])[i]'h = x ⟨i, h'⟩ := by
      have hP : ∀ i : ℕ, ∀ h : i < (List.ofFn x).length, ∀ h' : i < n + 1,
          (List.ofFn x)[i]'h = x ⟨i, h'⟩ :=
        fun i h h' => List.getElem_ofFn h
      exact hmarks ▸ hP
    have key : ∀ (m : ℕ) (e : m = n + 1) (pw : Fin m → ℕ)
        (v : Fin m → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ),
        pw = (Fin.snoc (fun _ => 0) k) ∘ (finCongr e) → v = x ∘ (finCongr e) →
        (descendantCorrelators Y m pw).2 d v =
          (descendantCorrelators Y (n + 1) (Fin.snoc (fun _ => 0) k)).2 d x := by
      intro m e pw v hp hv
      subst hp
      subst hv
      subst e
      simp
    have hfin : (descendantCorrelators Y (n + 1) (Fin.snoc (fun _ => 0) k)).2 d x =
        (descendantCorrelators Y
          (List.ofFn (fun i => x i.castSucc) ++ [x (Fin.last n)]).length
          (fun i : Fin (List.ofFn (fun i => x i.castSucc) ++ [x (Fin.last n)]).length =>
            if i.val = (List.ofFn (fun i => x i.castSucc)).length then k else 0)).2 d
          (List.ofFn (fun i => x i.castSucc) ++ [x (Fin.last n)]).get := by
      have e : (List.ofFn (fun i => x i.castSucc) ++ [x (Fin.last n)]).length = n + 1 := by
        rw [hmarks, List.length_ofFn]
      refine (key _ e _ _ ?_ ?_).symm
      · funext i
        simp only [Function.comp_apply, ← hpow, List.length_ofFn]
        rfl
      · funext i
        simp only [Function.comp_apply, List.get_eq_getElem]
        exact (hvelem i.val i.isLt (e ▸ i.isLt)).trans (congrArg x (Fin.ext rfl))
    exact hrat.trans (congrArg (fun q : ℚ => (q : ℂ)) hfin.symm)
  have hGeq : G = complexDescendantCorrelator Y (n + 1) (Fin.snoc (fun _ => 0) k) d :=
    (existsUnique_complexDescendantCorrelator Y (n + 1) (Fin.snoc (fun _ => 0) k) d).unique
      hG_rat (fun x => complexDescendantCorrelator_rational Y (n + 1)
        (Fin.snoc (fun _ => 0) k) d x)
  have hGapp2 : G (Fin.snoc (α := fun _ : Fin (n + 1) =>
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs y) = Bmap xs y := by
    show Bmap (fun i => (Fin.snoc (α := fun _ : Fin (n + 1) =>
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs y) i.castSucc)
        ((Fin.snoc (α := fun _ : Fin (n + 1) =>
          OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs y) (Fin.last n)) =
      Bmap xs y
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  calc cor d k (List.ofFn xs) y = Bmap xs y := by rw [← hBmap xs]
    _ = G (Fin.snoc (α := fun _ : Fin (n + 1) =>
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs y) := hGapp2.symm
    _ = complexDescendantCorrelator Y (n + 1) (Fin.snoc (fun _ => 0) k) d
        (Fin.snoc (α := fun _ : Fin (n + 1) =>
          OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs y) := by rw [hGeq]

end HodgeAtoms
