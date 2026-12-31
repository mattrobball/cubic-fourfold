module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.strictCechStaircase
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.strictCechStaircase

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open CategoryTheory.Limits TauCeti.CategoryTheory

namespace HodgeAtoms

universe u

local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n
local notation "O[" X "]" => SheafOfModules.unit (Scheme.ringCatSheaf X)

/-- Unfolding characterization of `strictCechStaircase`, separating degree `0` and positive degrees
`q + 1 ≤ n`. -/
theorem strictCechStaircase_iff {P : Scheme.{u}} {ι : Type u} [Preorder ι] (U : ι → P.Opens)
    {T : P.Modules} {n : ℕ} {I : CochainComplex P.Modules ℤ}
    (e : (K[P, -(n : ℤ)]).obj T ⟶ I) (γ : (K[P, 0]).obj O[P] ⟶ I)
    (z : AddCommGrpCat.of (ULift.{u} ℤ) ⟶
      ((strictMonoCechComplexFunctor U).obj ((SheafOfModules.toSheaf P.ringCatSheaf).obj T).obj).X n) :
    strictCechStaircase U e γ z ↔
      let F := SheafOfModules.toSheaf P.ringCatSheaf
      let C := strictMonoCechComplexFunctor (A := AddCommGrpCat.{u}) U
      let B := fun i => C.obj (F.obj (I.X i)).obj
      let z' := (C.map (F.map
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) T).inv ≫
          e.f (-(n : ℤ)))).hom).f n (z (ULift.up 1))
      let u := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 O[P]).inv ≫ γ.f 0
      let one : (F.obj O[P]).obj.obj (op ⊤) := (1 : P.presheaf.obj (op ⊤))
      let s := (F.map u).hom.app (op ⊤) one
      let r : (B 0).X 0 := (strictMonoCechComplexLift U (F.obj (I.X 0)).obj
        (W := (F.obj (I.X 0)).obj.obj (op ⊤)) (fun _ =>
          (F.obj (I.X 0)).obj.map (homOfLE le_top).op)) s
      ∃ w : ∀ p : ℕ, (B (-(p : ℤ) - 1)).X p,
        w n = 0 ∧
        (r = (C.map (F.map (I.d (-((0 : ℕ) : ℤ) - 1) 0)).hom).f 0 (w 0) +
          if hn : n = 0 then
            (eqToHom (show (B (-(n : ℤ))).X n = (B 0).X 0 by rw [hn]; simp)) z'
          else 0) ∧
        (∀ q : ℕ, q + 1 ≤ n →
          (B (-((q + 1 : ℕ) : ℤ))).d q (q + 1)
            ((eqToHom (show (B (-(q : ℤ) - 1)).X q = (B (-((q + 1 : ℕ) : ℤ))).X q by
              congr 2; omega)) (w q)) =
          (C.map (F.map (I.d (-((q + 1 : ℕ) : ℤ) - 1) (-((q + 1 : ℕ) : ℤ)))).hom).f (q + 1)
            (w (q + 1)) +
            if hq : q + 1 = n then
              ((-1 : ℤ) ^ (n * (n - 1) / 2)) •
                (eqToHom (show (B (-(n : ℤ))).X n = (B (-((q + 1 : ℕ) : ℤ))).X (q + 1) by
                  rw [hq])) z'
            else 0) := by
  dsimp only [strictCechStaircase]
  constructor
  · rintro ⟨w, hwn, hw⟩
    refine ⟨w, hwn, ?_, ?_⟩
    · have h0 := hw 0 (Nat.zero_le n)
      by_cases hn : n = 0
      · subst hn
        simpa [id] using h0
      · have h0n : (0 : ℕ) ≠ n := Ne.symm hn
        simpa [id, hn, h0n] using h0
    · intro q hq
      have h1 := hw (q + 1) hq
      by_cases hqn : q + 1 = n
      · subst hqn
        simpa using h1
      · simpa [hqn] using h1
  · rintro ⟨w, hwn, h0, hsucc⟩
    refine ⟨w, hwn, ?_⟩
    intro p hp
    cases p with
    | zero =>
      by_cases hn : n = 0
      · subst hn
        simpa [id] using h0
      · have h0n : (0 : ℕ) ≠ n := Ne.symm hn
        simpa [id, hn, h0n] using h0
    | succ q =>
      have h1 := hsucc q hp
      by_cases hqn : q + 1 = n
      · subst hqn
        simpa using h1
      · simpa [hqn] using h1

end HodgeAtoms
