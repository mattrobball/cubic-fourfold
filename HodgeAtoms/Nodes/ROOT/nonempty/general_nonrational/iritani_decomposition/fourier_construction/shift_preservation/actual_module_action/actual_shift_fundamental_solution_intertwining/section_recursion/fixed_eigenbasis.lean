module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fixed_fibre_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.refine_basis
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
open MonoidalClosed CategoryTheory.Limits

open Scheme.Modules Stacks.AlgebraicGeometry.Scheme.Hom

open scoped Classical
set_option quotPrecheck false
local notation "U" => _root_.SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf

/-- For the zero block and a family of nonzero weight blocks, the fibre
of the weight function over a nonzero weight indexes exactly that block. -/
theorem seidelWeightMultiplicity {Wt : Finset ℤ} (hWt : Wt ⊆ {-1, 1})
    (n : Option Wt → ℕ) (j : Wt) :
    Fintype.card {a : Σ k, Fin (n k) // a.1.elim 0 Subtype.val = j.val} = n (some j) := by
  let f : Fin (n (some j)) → {a : Σ k, Fin (n k) // a.1.elim 0 Subtype.val = j.val} :=
    fun a => ⟨⟨some j,a⟩, rfl⟩
  have h : Function.Bijective f := by
    constructor
    · intro a b e
      exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val e)).2
    · rintro ⟨⟨_|k,a⟩,ha⟩
      · change 0 = j.val at ha
        have hj := hWt j.property
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        omega
      · have : k = j := Subtype.ext ha
        subst k
        exact ⟨a,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective f h).symm).trans (Fintype.card_fin _)

/-- Simultaneous basis of the ambient cotangent fibre, recording all
normal multiplicities and allowing a zero weight for the tangent block. -/
theorem seidelFixedEigenbasis (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : Wt ⊆ {-1, 1}) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V) (p : ComplexPoint F.over) :
    let E := (Scheme.Modules.pullback (p.left ≫ i.left)).obj (relativeDifferentials Y.structureMap)
    ∃ (J : Type) (_ : Fintype J) (w : J → ℤ) (u : J → (U ⟶ E)) (v : J → (E ⟶ U)),
      (∀ a, w a = 0 ∨ w a ∈ Wt) ∧
      (∀ j : Wt, Fintype.card {a // w a = j.val} = (V j).rank (genericPoint F.scheme)) ∧
      (∀ a, u a ≫ v a = 𝟙 _) ∧ (∀ a b, a ≠ b → u a ≫ v b = 0) ∧
      (∑ a, v a ≫ u a = 𝟙 _) ∧
    ∀ t : 𝟙_ (Over S) ⟶ (T₀).X,
    let a := (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)
    ∃ h : (p.left ≫ i.left) ≫ a.left = p.left ≫ i.left,
    let d := pointedRelativeDifferential _ _ a.left Y.structureMap Y.structureMap (𝟙 S)
      (a.w.trans (Category.comp_id _).symm) h
    ∀ a, u a ≫ d = globalSectionsSmul U ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
      ((ClosedPointAction.pointsEquiv t).val ^ w a)) ≫ u a := by
  intro E
  let : Y.scheme.Over S := ⟨Y.structureMap⟩
  let : F.scheme.Over S := ⟨F.structureMap⟩
  let : i.left.IsOver S := ⟨i.w⟩
  have : Smooth (F.scheme ↘ S) := inferInstanceAs (Smooth F.structureMap)
  let Q : FiniteLocallyFreeSheaf F.scheme :=
    ⟨F.scheme.relativeDifferentials ℂ, isFiniteLocallyFree_relativeDifferentials ℂ F.scheme⟩
  let W : Option Wt → FiniteLocallyFreeSheaf F.scheme := fun j => j.elim Q (fun k => (V k).dual)
  let x := genericPoint F.scheme
  let n := fun j => (W j).rank x
  let P := Scheme.Modules.pullback p.left
  obtain ⟨m,r,hz,b,e,hm,hr,ho,ha⟩ := seidelFixedFibreAction Y F i hWt V hV p
  let M : ∀ j, P.obj (W j).obj ⟶ E
    | none => P.map b.s ≫ e.hom
    | some j => P.map (m j ≫ conormalToPullbackDifferentialsMap F.scheme Y.scheme Y.structureMap i.left) ≫ e.hom
  have hb : ∃ R : ∀ j, E ⟶ P.obj (W j).obj, (∀ j, M j ≫ R j = 𝟙 _) ∧
      (∀ j k, j ≠ k → M j ≫ R k = 0) ∧ (∑ j, R j ≫ M j = 𝟙 _) := by
    obtain ⟨R,h1,h2,h3⟩ := seidelSplitBlocks P b e m r hm ho hr
    let R' : ∀ j, E ⟶ P.obj (W j).obj
      | none => R none
      | some j => R (some j)
    refine ⟨R', ?_, ?_, ?_⟩
    · intro j; cases j <;> apply h1
    · intro j k h; cases j <;> cases k <;> exact h2 _ _ h
    · rw [Fintype.sum_option] at h3 ⊢
      exact h3
  obtain ⟨R,h1,h2,h3⟩ := hb
  choose u v hu hv ht using fun j => seidelFibreBasis p.left (W j) x
  let J := Σ j, Fin (n j)
  let w := fun a : J => a.1.elim (0 : ℤ) Subtype.val
  obtain ⟨h4,h5,h6⟩ := seidelRefineBasis M R h1 h2 h3 n u v hu hv ht
  refine ⟨J, inferInstance, w, _, _, ?_, ?_, h4,h5,h6, ?_⟩
  · rintro ⟨_|j,a⟩
    · exact Or.inl rfl
    · exact Or.inr j.property
  · intro j
    exact (seidelWeightMultiplicity hWt n j).trans (FiniteLocallyFreeSheaf.rank_dual_apply _ _)
  · intro t a
    obtain ⟨h,hl,hh⟩ := ha t
    refine ⟨h, ?_⟩
    intro d
    rintro ⟨_|j,c⟩
    · dsimp only [w, Option.elim, M]
      rw [Category.assoc, hl, zpow_zero, map_one, globalSectionsSmul_one, Category.id_comp]
    · dsimp only [w, Option.elim, M]
      rw [Category.assoc, hh, globalSectionsSmul_naturality_assoc (u (some j) c)]
      rfl

end HodgeAtoms
