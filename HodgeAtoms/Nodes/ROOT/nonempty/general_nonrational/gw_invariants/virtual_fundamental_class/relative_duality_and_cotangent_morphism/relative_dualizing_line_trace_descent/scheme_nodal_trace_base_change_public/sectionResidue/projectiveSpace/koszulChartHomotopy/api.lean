module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.koszulChartHomotopy
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.koszulChartHomotopy

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n
local notation "O[" X "]" => SheafOfModules.unit (Scheme.ringCatSheaf X)

/-- Unfolding characterization of `koszulChartHomotopy`, separating degree `0` and positive degrees
`q + 1`. -/
theorem koszulChartHomotopy_iff {P : Scheme.{u}} {n : ℕ} (V : P.Opens)
    (y : Fin n → Γ(P, V)) {T : P.Modules} (t : Γ(T, V))
    {I : CochainComplex P.Modules ℤ} (e : (K[P, -(n : ℤ)]).obj T ⟶ I)
    (γ : (K[P, 0]).obj O[P] ⟶ I) :
    koszulChartHomotopy V y t e γ ↔
      let u := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 O[P]).inv ≫ γ.f 0
      let v := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) T).inv ≫ e.f (-(n : ℤ))
      let one : Γ(O[P], V) := (1 : P.presheaf.obj (op V))
      ∃ H : ∀ p : ℕ, (Fin p → Fin n) → Γ(I.X (-(p : ℤ) - 1), V),
        (∀ s, H n s = 0) ∧
        (∀ s : Fin 0 → Fin n,
          Scheme.Modules.Hom.app (X := P) u V one =
            (I.d (-((0 : ℕ) : ℤ) - 1) 0).app V (H 0 s) +
              if hn : n = 0 then
                (eqToHom (show I.X (-(n : ℤ)) = I.X 0 by rw [hn]; simp)).app V (v.app V t)
              else 0) ∧
        (∀ (q : ℕ) (s : Fin (q + 1) → Fin n), StrictMono s →
          -∑ i : Fin (q + 1), ((-1 : ℤ) ^ (i : ℕ)) • (y (s i) •
            ((eqToHom (show I.X (-(q : ℤ) - 1) = I.X (-((q + 1 : ℕ) : ℤ)) by
              congr 1; omega)).app V (H q (fun k => s (i.succAbove k))))) =
          (I.d (-((q + 1 : ℕ) : ℤ) - 1) (-((q + 1 : ℕ) : ℤ))).app V (H (q + 1) s) +
            if hq : q + 1 = n then
              ((-1 : ℤ) ^ (n * (n - 1) / 2)) •
                (eqToHom (show I.X (-(n : ℤ)) = I.X (-((q + 1 : ℕ) : ℤ)) by rw [hq])).app V
                  (v.app V t)
            else 0) := by
  dsimp only [koszulChartHomotopy]
  constructor
  · rintro ⟨H, hHn, hH⟩
    refine ⟨H, hHn, ?_, ?_⟩
    · intro s
      have h0 := hH 0 s (fun a => a.elim0)
      by_cases hn : n = 0
      · subst hn
        simpa [id] using h0
      · have h0n : (0 : ℕ) ≠ n := Ne.symm hn
        simpa [id, hn, h0n] using h0
    · intro q s hs
      have h1 := hH (q + 1) s hs
      by_cases hqn : q + 1 = n
      · subst hqn
        simpa using h1
      · simpa [hqn] using h1
  · rintro ⟨H, hHn, h0, hsucc⟩
    refine ⟨H, hHn, ?_⟩
    intro p s hs
    cases p with
    | zero =>
      by_cases hn : n = 0
      · subst hn
        simpa [id] using h0 s
      · have h0n : (0 : ℕ) ≠ n := Ne.symm hn
        simpa [id, hn, h0n] using h0 s
    | succ q =>
      have h1 := hsucc q s hs
      by_cases hqn : q + 1 = n
      · subst hqn
        simpa using h1
      · simpa [hqn] using h1

end HodgeAtoms
