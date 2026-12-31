module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_lines

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

local notation "Hβ(" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- Construct the three operators from the evaluation-product line comparisons and the
marked-line identification. A word on homogeneous Chow summands then holds on the stage. -/
theorem contact_stage_operators_of_lines {n s b : ℕ} {Y B : TopCat.{0}}
    (F : FiniteBorelDescendantStage PUnit.{1} (n + 1) s b Y B)
    (v w : DirectSum ℕ (Hβ(Y)))
    (d : ℕ) [smooth : SmoothOfRelativeDimension d F.P.hom]
    [sep : T2Space (ComplexPoint F.P)] [countable : SecondCountableTopology (ComplexPoint F.P)]
    (N L C : SheafOfModules.{1} (structureSheaf (F.M PUnit.unit).X.toSchPseudofunctor))
    [iN : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (F.M PUnit.unit).X.toSchPseudofunctor) N]
    [iL : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (F.M PUnit.unit).X.toSchPseudofunctor) L]
    [iC : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (F.M PUnit.unit).X.toSchPseudofunctor) C]
    (K : Finset ℕ) (l e : ℕ) (A : ℕ → ℕ) :
    let rep := fun (u : DirectSum ℕ (Hβ(Y)))
        (M : SheafOfModules.{1} (structureSheaf (F.M PUnit.unit).X.toSchPseudofunctor)) =>
      ∃ (c : Hβ(Y) 2) (D : StackFiniteLocallyFreeModule (schemeStack F.P.left))
        (E : InvertibleSheaf F.P.left),
        DirectSum.of (Hβ(Y)) 2 c = u ∧
        (∀ (x : (schemeStack F.P.left).toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (D.pullback x).rank t = 1) ∧
        ContactLinePullback (F.ev PUnit.unit).left (F.hM PUnit.unit).1 F.hP.1 M D
          ⟨F.P.left, ⟨⟨𝟙 F.P.left⟩⟩⟩ E ∧
        complexIntegralClass (TopCat.of (ComplexPoint F.P)) 2
            (algebraicLineBundleFirstChernClass F.P d E) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (F.pr (Fin.last n)) 2).hom c
    let M := F.M PUnit.unit
    let h := F.hM PUnit.unit
    let lifts := fun (op : Module.End ℚ (DirectSum ℤ (rationalChowGroup M.X)))
        (f : ∀ j : ℤ, rationalChowGroup M.X j →ₗ[ℚ] rationalChowGroup M.X (j-1)) =>
      ∀ j x, op (DirectSum.lof ℚ ℤ (rationalChowGroup M.X) j x) =
        DirectSum.lof ℚ ℤ (rationalChowGroup M.X) (j-1) (f j x)
    rep v N → rep w C →
    F.psi PUnit.unit (Fin.last n) = firstChernChowOperation M h L →
    (∀ η ψ χ, lifts η (firstChernChowOperation M h N) →
      lifts ψ (firstChernChowOperation M h L) → lifts χ (firstChernChowOperation M h C) →
      η * χ ^ l * ψ ^ e *
        ((K.sort (· ≤ ·)).map fun r : ℕ => (η + (r : ℚ) • ψ) ^ A r).prod = 0) →
    ∃ O : ContactStageOperators F v w,
      O.divisor.op * O.weight.op ^ l * O.psi ^ e *
        ((K.sort (· ≤ ·)).map fun r : ℕ => (O.divisor.op + (r : ℚ) • O.psi) ^ A r).prod = 0 := by
  intro rep M h lifts hv hw hl word
  have liftOp (f : ∀ j : ℤ, rationalChowGroup M.X j →ₗ[ℚ] rationalChowGroup M.X (j-1)) :
      ∃ op, lifts op f := by
    refine ⟨DirectSum.toModule ℚ ℤ _ (fun j =>
      (DirectSum.lof ℚ ℤ (rationalChowGroup M.X) (j-1)).comp (f j)), ?_⟩
    intro j x
    rw [DirectSum.toModule_lof]
    rfl
  obtain ⟨η, hη⟩ := liftOp (firstChernChowOperation M h N)
  obtain ⟨ψ, hψ⟩ := liftOp (firstChernChowOperation M h L)
  obtain ⟨χ, hχ⟩ := liftOp (firstChernChowOperation M h C)
  obtain ⟨c, D, E, he, hr, h1, hc⟩ := hv
  obtain ⟨⟨ei⟩, ⟨ep⟩⟩ := (contactLinePullback_iff _ _ _ _ _ _ _).mp h1
  obtain ⟨c', D', E', he', hr', h2, hc'⟩ := hw
  obtain ⟨⟨ei'⟩, ⟨ep'⟩⟩ := (contactLinePullback_iff _ _ _ _ _ _ _).mp h2
  have hy : lifts ψ (F.psi PUnit.unit (Fin.last n)) := hl.symm ▸ hψ
  exact ⟨⟨d,
    ⟨c, he, D, hr, E, ei, hc, N, iN, ep, η, hη⟩,
    ⟨c', he', D', hr', E', ei', hc', C, iC, ep', χ, hχ⟩,
    L, iL, hl, ψ, hy⟩, word η ψ χ hη hψ hχ⟩

end HodgeAtoms
