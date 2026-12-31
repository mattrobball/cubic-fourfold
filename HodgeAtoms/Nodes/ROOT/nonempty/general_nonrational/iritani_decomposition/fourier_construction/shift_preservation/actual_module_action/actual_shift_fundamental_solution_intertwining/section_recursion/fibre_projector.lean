module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.pointed_cotangent_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fixed_conormal_splitting
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive AlgebraicGeometry
open TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory SemiCartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- For a split sequence with an invariant section, projecting to a kernel
summand is equivariant if all the kernel inclusions are equivariant. -/
theorem seidelNormalProjection {C : Type*} [Category C] [Preadditive C] {L : ShortComplex C}
    (b : L.Splitting) {J : Type} [Fintype J] {V : J → C}
    (m : ∀ j, V j ⟶ L.X₁) (r : ∀ j, L.X₁ ⟶ V j)
    (hm : ∀ j, m j ≫ r j = 𝟙 _) (hs : ∑ j, r j ≫ m j = 𝟙 _)
    (ho : ∀ j k, j ≠ k → m j ≫ r k = 0)
    (d : L.X₂ ⟶ L.X₂) (hb : b.s ≫ d = b.s)
    (a : ∀ j, V j ⟶ V j) (hd : ∀ j, m j ≫ L.f ≫ d = a j ≫ m j ≫ L.f)
    (k : J) : d ≫ b.r ≫ r k = b.r ≫ r k ≫ a k := by
  have h (j : J) : m j ≫ L.f ≫ d ≫ b.r ≫ r k = m j ≫ L.f ≫ b.r ≫ r k ≫ a k := by
    rw [← Category.assoc L.f d, ← Category.assoc, hd]
    simp only [Category.assoc, b.f_r_assoc]
    by_cases h : j = k
    · subst j
      rw [← Category.assoc (m k), hm, Category.id_comp, Category.comp_id]
    · rw [← Category.assoc (m j), ho j k h, comp_zero, zero_comp]
  have ht : L.f ≫ d ≫ b.r ≫ r k = L.f ≫ b.r ≫ r k ≫ a k := by
    rw [← Category.id_comp (L.f ≫ d ≫ b.r ≫ r k), ← Category.id_comp (L.f ≫ b.r ≫ r k ≫ a k), ← hs]
    simp only [sum_comp, Category.assoc, h]
  rw [← Category.id_comp (d ≫ b.r ≫ r k), ← Category.id_comp (b.r ≫ r k ≫ a k), ← b.id]
  simp only [add_comp, Category.assoc, ht, reassoc_of% hb, b.s_r_assoc, zero_comp]

/-- The normal block of a specified weight admits equivariant inclusion
and projection on the restricted ordinary cotangent bundle. -/
theorem seidelFibreProjector (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : Wt ⊆ {-1, 1}) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V) (k : ℤ) (K : F.scheme.Modules)
    (hK : (∃ j : Wt, j.val = k ∧ Nonempty (K ≅ (V j).dual.obj)) ∨ IsZero K) :
    letI : Y.scheme.Over S := ⟨Y.structureMap⟩
    letI : F.scheme.Over S := ⟨F.structureMap⟩
    letI : i.left.IsOver S := ⟨i.w⟩
    let z := conormalToPullbackDifferentialsMap F.scheme Y.scheme Y.structureMap i.left
    let q := cotangentMap ℂ i.left
    let M := (Scheme.Modules.pullback i.left).obj (Y.scheme.relativeDifferentials ℂ)
    ∃ (l : K ⟶ i.left.conormal.obj) (r : M ⟶ K),
      l ≫ z ≫ r = 𝟙 _ ∧ l ≫ z ≫ q = 0 ∧
    ∀ t : 𝟙_ (Over S) ⟶ (T₀).X,
    let a := (toUnit Y.over ≫ t) • (𝟙 Y.over)
    ∃ ca : i.left ≫ a.left = i.left,
    letI : a.left.IsOver S := ⟨a.w⟩
    let d := pointedCotangentMap i.left i.left a.left ca
    let w := globalSectionsSmul K (F.structureMap.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
      ((ClosedPointAction.pointsEquiv t).val ^ k)))
    l ≫ z ≫ d = w ≫ l ≫ z ∧ d ≫ r = r ≫ w ∧ d ≫ q = q := by
  let : Y.scheme.Over S := ⟨Y.structureMap⟩
  let : F.scheme.Over S := ⟨F.structureMap⟩
  let : i.left.IsOver S := ⟨i.w⟩
  intro z q M
  have : Smooth Y.structureMap := Y.smooth
  have : Smooth F.structureMap := F.smooth
  have : IsProjective Y.structureMap := Y.projective
  have : IsProjective F.structureMap := F.projective
  obtain ⟨_, _, hq⟩ := conormalSequence_fixedQuotient F.scheme Y.scheme Y.structureMap
    F.structureMap i.left i.w
  obtain ⟨hz, b, hb⟩ := seidelFixedConormalSplitting Y F i hWt V hV
  obtain ⟨m, r, hm, hs, ho, he⟩ := bigJFixed_conormal_eigen Y F i V hV
  rcases hK with ⟨j, rfl, ⟨e⟩⟩ | hK
  · refine ⟨e.hom ≫ m j, b.r ≫ r j ≫ e.inv, ?_, ?_, ?_⟩
    · change (e.hom ≫ m j) ≫ _ ≫ b.r ≫ _ = _
      rw [Category.assoc, b.f_r_assoc, ← Category.assoc (m j), hm, Category.id_comp, e.hom_inv_id]
    · rw [hz, comp_zero]
    intro t a
    obtain ⟨ca, h⟩ := he t
    have ha := ca.trans (Category.id_comp _)
    refine ⟨ha, ?_⟩
    let : a.left.IsOver S := ⟨a.w⟩
    intro d w
    let c := fun j : Wt => F.structureMap.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
      ((ClosedPointAction.pointsEquiv t).val ^ j.val))
    let D := fun j => globalSectionsSmul (V j).dual.obj (c j)
    have hl (j : Wt) : m j ≫ z ≫ d = D j ≫ m j ≫ z := by
      unfold d
      rw [pointedCotangentMap_eq]
      exact h j
    have hbs : b.s ≫ d = b.s := by
      unfold d
      rw [pointedCotangentMap_eq]
      exact (hb t).choose_spec
    have hr := seidelNormalProjection b m r hm hs ho d hbs D hl j
    refine ⟨?_, ?_, ?_⟩
    · rw [Category.assoc, hl, Category.assoc e.hom, globalSectionsSmul_naturality_assoc e.hom]
    · have hh := congrArg (fun t => t ≫ e.inv) hr
      simp only [Category.assoc] at hh ⊢
      rw [hh]
      unfold D
      rw [globalSectionsSmul_naturality e.inv]
    · unfold d
      rw [pointedCotangentMap_eq]
      exact hq a.left a.w ha
  · refine ⟨0, 0, by rw [zero_comp, hK.eq_of_src (𝟙 _) 0], by rw [zero_comp], ?_⟩
    intro t a
    obtain ⟨ca, _⟩ := he t
    have ha := ca.trans (Category.id_comp _)
    refine ⟨ha, ?_⟩
    let : a.left.IsOver S := ⟨a.w⟩
    intro d w
    refine ⟨by simp, by simp, ?_⟩
    unfold d
    rw [pointedCotangentMap_eq]
    exact hq a.left a.w ha

end HodgeAtoms
