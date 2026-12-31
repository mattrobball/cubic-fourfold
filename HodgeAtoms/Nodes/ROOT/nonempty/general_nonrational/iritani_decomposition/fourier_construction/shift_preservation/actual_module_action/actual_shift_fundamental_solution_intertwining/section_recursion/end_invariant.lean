module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.commuting_cotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.invariant_summands
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fixed_conormal_sequence
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
open MonoidalClosed CategoryTheory.Limits

open Scheme.Modules CategoryTheory.Preadditive
/-- The simultaneous normal weight decomposition supplies eigenvectors of
the fibre conormal and an invertible difference from the identity. -/
theorem seidelEndFibreDifference (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V) (t : 𝟙_ (Over S) ⟶ (T₀).X) :
    let a := (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)
    let w := fun j : Wt => F.over.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
      ((ClosedPointAction.pointsEquiv t).val ^ (j : ℤ)))
    ∀ ca : i.left ≫ a.left = 𝟙 _ ≫ i.left, (∀ j, IsUnit (w j - 1)) →
    let K : F.scheme.Modules := i.left.conormal.obj
    let B : K ⟶ K := (pullbackId F.scheme).inv.app K ≫ conormalSquareMap ca
    IsIso (B - 𝟙 K) ∧
      ∃ (m : ∀ j, (V j).dual.obj ⟶ K) (r : ∀ j, K ⟶ (V j).dual.obj),
        (∀ j, m j ≫ r j = 𝟙 _) ∧ (∑ j, r j ≫ m j = 𝟙 _) ∧
        (∀ j k, j ≠ k → m j ≫ r k = 0) ∧
        ∀ j, m j ≫ B = globalSectionsSmul _ (w j) ≫ m j := by
  intro a w ca hw K B
  let : Y.scheme.Over S := ⟨Y.structureMap⟩
  let : a.left.IsOver S := ⟨a.w⟩
  have : Smooth Y.structureMap := Y.smooth
  have : Smooth F.structureMap := F.smooth
  have : IsProjective Y.structureMap := Y.projective
  have : IsProjective F.structureMap := F.projective
  obtain ⟨hz, hex, _⟩ := conormalSequence_fixedQuotient F.scheme Y.scheme Y.structureMap
    F.structureMap i.left i.w
  let z := conormalToPullbackDifferentialsMap F.scheme Y.scheme Y.structureMap i.left
  have : Mono z := hex.mono_f
  obtain ⟨m, r, hm, hs, ho, he⟩ := bigJFixed_conormal_eigen Y F i V hV
  obtain ⟨_, he'⟩ := he t
  have hn := bigJFixed_conormal_naturality Y F i a ca
  have hB (j : Wt) : m j ≫ B = globalSectionsSmul _ (w j) ≫ m j := by
    rw [← cancel_mono z, Category.assoc, Category.assoc]
    exact (congrArg (fun v => m j ≫ v) hn.symm).trans (he' j)
  refine ⟨?_, m, r, hm, hs, ho, hB⟩
  let d := fun j : Wt => globalSectionsSmul (V j).dual.obj (w j) - 𝟙 _
  have hd (j : Wt) : IsIso (d j) := globalSectionsSmulDifference _ _ (hw j)
  have hl (j : Wt) : m j ≫ (B - 𝟙 K) = d j ≫ m j := by
    unfold d
    rw [comp_sub, hB, Category.comp_id, sub_comp, Category.id_comp]
  refine isIsoOfDiagonalSummands (fun j => (V j).dual.obj) m r hs _ d hl ?_
  intro k
  have hh (j : Wt) : m j ≫ (B - 𝟙 K) ≫ r k = m j ≫ r k ≫ d k := by
    rw [← Category.assoc, hl, Category.assoc, ← Category.assoc (m j)]
    by_cases hj : j = k
    · subst j
      rw [hm, Category.comp_id, Category.id_comp]
    · rw [ho j k hj, comp_zero, zero_comp]
  calc
    _ = (∑ j, r j ≫ m j) ≫ (B - 𝟙 K) ≫ r k := by rw [hs, Category.id_comp]
    _ = (∑ j, r j ≫ m j) ≫ r k ≫ d k := by simp only [sum_comp, Category.assoc, hh]
    _ = _ := by rw [hs, Category.id_comp]

/-- If the two graded pieces of the conormal have no invariant vectors,
the fixed cotangent quotient has an invariant section. -/
theorem seidelEndInvariantSection {X : Scheme.{0}} {P K Q M N : X.Modules}
    (α : P ⟶ K) (β : K ⟶ Q) (w : α ≫ β = 0) (h : (ShortComplex.mk α β w).ShortExact)
    (z : K ⟶ M) (q : M ⟶ N) (v : z ≫ q = 0) (hv : (ShortComplex.mk z q v).ShortExact)
    (y : Γ(X, ⊤)) (hy : IsUnit (y - 1))
    (A : K ⟶ K) (B : Q ⟶ Q) (d : M ⟶ M)
    (ha : α ≫ A = globalSectionsSmul _ y ≫ α) (hb : A ≫ β = β ≫ B)
    (hB : IsIso (B - 𝟙 _)) (hz : z ≫ d = A ≫ z) (hq : d ≫ q = q) :
    ∃ l : N ⟶ M, l ≫ q = 𝟙 _ ∧ l ≫ d = l := by
  let f : ShortComplex.mk α β w ⟶ ShortComplex.mk α β w :=
    ShortComplex.homMk (globalSectionsSmul P y - 𝟙 _) (A - 𝟙 _) (B - 𝟙 _)
      (by change _ ≫ α = α ≫ _; rw [sub_comp, comp_sub, ha, Category.id_comp, Category.comp_id])
      (by change _ ≫ β = β ≫ _; rw [sub_comp, comp_sub, hb, Category.id_comp, Category.comp_id])
  have : IsIso (A - 𝟙 _) := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' f h h
    (globalSectionsSmulDifference P y hy) hB
  have hl : z ≫ (d - 𝟙 _) = (A - 𝟙 _) ≫ z := by
    rw [comp_sub, sub_comp, hz, Category.id_comp, Category.comp_id]
  obtain ⟨b, he⟩ := invariantSectionOfInvertibleDifference hv d hq (A - 𝟙 _) hl
  exact ⟨b.s, b.s_g, he d hq rfl⟩

end HodgeAtoms
