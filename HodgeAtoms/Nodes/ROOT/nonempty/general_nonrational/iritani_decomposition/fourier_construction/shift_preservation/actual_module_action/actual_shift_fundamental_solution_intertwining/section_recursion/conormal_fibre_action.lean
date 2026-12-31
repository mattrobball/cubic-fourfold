module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.pointed_differential.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_eigen
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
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
/-- At a point of the fixed component, one common family of conormal inclusions
into the ambient cotangent fibre has the prescribed eigenvalues for all
torus elements. The comparison with the conormal sequence is retained. -/
theorem seidelConormalFibreAction_extended (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V) :
    let K := i.left.conormal.obj
    let z := conormalToPullbackDifferentialsMap F.scheme Y.scheme Y.structureMap i.left
    ∃ (m : ∀ j, (V j).dual.obj ⟶ K) (r : ∀ j, K ⟶ (V j).dual.obj),
      (∀ j, m j ≫ r j = 𝟙 _) ∧ (∑ j, r j ≫ m j = 𝟙 _) ∧
      (∀ j k, j ≠ k → m j ≫ r k = 0) ∧
    letI : Y.scheme.Over S := ⟨Y.structureMap⟩
    ∃ e : relativeDifferentials Y.structureMap ≅ Y.scheme.relativeDifferentials ℂ,
    (∀ (a : Y.over ⟶ Y.over) (hi : i.left ≫ a.left = i.left),
      letI : a.left.IsOver S := ⟨a.w⟩
      let Ω := Y.scheme.relativeDifferentials ℂ
      pointedRelativeDifferential i.left i.left a.left Y.structureMap Y.structureMap (𝟙 S)
        (a.w.trans (Category.comp_id _).symm) hi ≫ (Scheme.Modules.pullback i.left).map e.hom =
        (Scheme.Modules.pullback i.left).map e.hom ≫ (pullbackCongr hi.symm).hom.app Ω ≫
        (pullbackComp i.left a.left).inv.app Ω ≫
        (Scheme.Modules.pullback i.left).map (cotangentMap ℂ a.left)) ∧
    ∀ (p : ComplexPoint F.over) (t : 𝟙_ (Over S) ⟶ (T₀).X),
    let a := (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)
    ∃ h : (p.left ≫ i.left) ≫ a.left = p.left ≫ i.left,
    let d := pointedRelativeDifferential _ _ a.left Y.structureMap Y.structureMap (𝟙 S)
      (a.w.trans (Category.comp_id _).symm) h
    let M := fun j => (Scheme.Modules.pullback p.left).map
      (m j ≫ z ≫ (Scheme.Modules.pullback i.left).map e.inv) ≫
        (pullbackComp p.left i.left).hom.app (relativeDifferentials Y.structureMap)
    ∀ j, M j ≫ d = globalSectionsSmul ((Scheme.Modules.pullback p.left).obj (V j).dual.obj)
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
        ((ClosedPointAction.pointsEquiv t).val ^ (j : ℤ))) ≫ M j := by
  intro K z
  obtain ⟨m, r, hm, hr, hmr, ht⟩ := bigJFixed_conormal_eigen Y F i V hV
  refine ⟨m, r, hm, hr, hmr, ?_⟩
  letI : Y.scheme.Over S := ⟨Y.structureMap⟩
  obtain ⟨e, he⟩ := pointedRelativeDifferential_compare (R := ℂ) Y.scheme
  refine ⟨e, ?_, ?_⟩
  · intro a hi
    letI : a.left.IsOver S := ⟨a.w⟩
    exact he a.left (a.w.trans (Category.comp_id _).symm) i.left hi
  intro p t a
  obtain ⟨ca, ha⟩ := ht t
  letI : a.left.IsOver S := ⟨a.w⟩
  have hi : i.left ≫ a.left = i.left := ca.trans (Category.id_comp _)
  have hp : (p.left ≫ i.left) ≫ a.left = p.left ≫ i.left := by rw [Category.assoc, hi]
  refine ⟨hp, ?_⟩
  intro d M j
  let w := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((ClosedPointAction.pointsEquiv t).val ^ (j : ℤ))
  let D := pointedRelativeDifferential i.left i.left a.left Y.structureMap Y.structureMap
    (𝟙 S) (a.w.trans (Category.comp_id _).symm) hi
  let l := m j ≫ z ≫ (Scheme.Modules.pullback i.left).map e.inv
  have hl : l ≫ D = globalSectionsSmul (V j).dual.obj (F.over.hom.appTop w) ≫ l := by
    apply (cancel_mono ((Scheme.Modules.pullback i.left).map e.hom)).mp
    have ee := he a.left (a.w.trans (Category.comp_id _).symm) i.left hi
    dsimp only at ee
    unfold l D
    rw [Category.assoc]
    erw [ee]
    have hh : (Scheme.Modules.pullback i.left).map e.inv ≫ (Scheme.Modules.pullback i.left).map e.hom = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    simp only [Category.assoc, reassoc_of% hh, hh, Category.id_comp, Category.comp_id]
    exact ha j
  have eq := pointedRelativeDifferential_restrict i.left i.left a.left Y.structureMap
    Y.structureMap (𝟙 S) (a.w.trans (Category.comp_id _).symm) hi p.left _ _ rfl rfl hp
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id,
    Category.id_comp] at eq
  have hw : p.left.appTop (F.over.hom.appTop w) = w := by
    change (F.over.hom.appTop ≫ p.left.appTop) w = w
    rw [← Scheme.Hom.comp_appTop, p.w]
    rfl
  have h := congrArg (Scheme.Modules.pullback p.left).map hl
  rw [Functor.map_comp _ l D, Functor.map_comp _ _ l] at h
  erw [pullback_map_globalSectionsSmul, hw] at h
  change ((Scheme.Modules.pullback p.left).map l ≫ _) ≫ d = _ ≫ (Scheme.Modules.pullback p.left).map l ≫ _
  rw [Category.assoc, ← eq, ← Category.assoc, h, Category.assoc]

/-- At a point of the fixed component, one common family of conormal inclusions
into the ambient cotangent fibre has the prescribed eigenvalues for all
torus elements. The comparison with the conormal sequence is retained. -/
theorem seidelConormalFibreAction (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V) :
    let K := i.left.conormal.obj
    let z := conormalToPullbackDifferentialsMap F.scheme Y.scheme Y.structureMap i.left
    ∃ (m : ∀ j, (V j).dual.obj ⟶ K) (r : ∀ j, K ⟶ (V j).dual.obj),
      (∀ j, m j ≫ r j = 𝟙 _) ∧ (∑ j, r j ≫ m j = 𝟙 _) ∧
      (∀ j k, j ≠ k → m j ≫ r k = 0) ∧
    letI : Y.scheme.Over S := ⟨Y.structureMap⟩
    ∃ e : relativeDifferentials Y.structureMap ≅ Y.scheme.relativeDifferentials ℂ,
    ∀ (p : ComplexPoint F.over) (t : 𝟙_ (Over S) ⟶ (T₀).X),
    let a := (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)
    ∃ h : (p.left ≫ i.left) ≫ a.left = p.left ≫ i.left,
    let d := pointedRelativeDifferential _ _ a.left Y.structureMap Y.structureMap (𝟙 S)
      (a.w.trans (Category.comp_id _).symm) h
    let M := fun j => (Scheme.Modules.pullback p.left).map
      (m j ≫ z ≫ (Scheme.Modules.pullback i.left).map e.inv) ≫
        (pullbackComp p.left i.left).hom.app (relativeDifferentials Y.structureMap)
    ∀ j, M j ≫ d = globalSectionsSmul ((Scheme.Modules.pullback p.left).obj (V j).dual.obj)
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
        ((ClosedPointAction.pointsEquiv t).val ^ (j : ℤ))) ≫ M j := by
  obtain ⟨m, r, hm, hr, hmr, e, _, he⟩ := seidelConormalFibreAction_extended Y F i V hV
  exact ⟨m, r, hm, hr, hmr, e, he⟩

end HodgeAtoms
