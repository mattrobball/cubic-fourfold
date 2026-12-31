module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fixed_conormal_splitting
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
/-- The normal cotangent summands and the invariant complement identify the
whole ambient cotangent fibre, simultaneously for all translations. -/
theorem seidelFixedFibreAction (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : Wt ⊆ {-1, 1}) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V) (p : ComplexPoint F.over) :
    letI : Y.scheme.Over S := ⟨Y.structureMap⟩
    letI : F.scheme.Over S := ⟨F.structureMap⟩
    letI : i.left.IsOver S := ⟨i.w⟩
    let K := i.left.conormal.obj
    let z := conormalToPullbackDifferentialsMap F.scheme Y.scheme Y.structureMap i.left
    let q := cotangentMap ℂ i.left
    ∃ (m : ∀ j, (V j).dual.obj ⟶ K) (r : ∀ j, K ⟶ (V j).dual.obj)
      (hz : z ≫ q = 0) (b : (ShortComplex.mk z q hz).Splitting)
      (e : (Scheme.Modules.pullback p.left).obj
        ((Scheme.Modules.pullback i.left).obj (Y.scheme.relativeDifferentials ℂ)) ≅
        (Scheme.Modules.pullback (p.left ≫ i.left)).obj (relativeDifferentials Y.structureMap)),
      (∀ j, m j ≫ r j = 𝟙 _) ∧ (∑ j, r j ≫ m j = 𝟙 _) ∧
      (∀ j k, j ≠ k → m j ≫ r k = 0) ∧
    ∀ t : 𝟙_ (Over S) ⟶ (T₀).X,
    let a := (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)
    ∃ h : (p.left ≫ i.left) ≫ a.left = p.left ≫ i.left,
    let d := pointedRelativeDifferential _ _ a.left Y.structureMap Y.structureMap (𝟙 S)
      (a.w.trans (Category.comp_id _).symm) h
    let P := Scheme.Modules.pullback p.left
    (P.map b.s ≫ e.hom) ≫ d = P.map b.s ≫ e.hom ∧
    ∀ j, (P.map (m j ≫ z) ≫ e.hom) ≫ d = globalSectionsSmul (P.obj (V j).dual.obj)
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
        ((ClosedPointAction.pointsEquiv t).val ^ (j : ℤ))) ≫ P.map (m j ≫ z) ≫ e.hom := by
  letI : Y.scheme.Over S := ⟨Y.structureMap⟩
  letI : F.scheme.Over S := ⟨F.structureMap⟩
  letI : i.left.IsOver S := ⟨i.w⟩
  obtain ⟨hz, b, hb⟩ := seidelFixedConormalSplitting Y F i hWt V hV
  obtain ⟨m, r, hm, hr, ho, e, he, ht⟩ := seidelConormalFibreAction_extended Y F i V hV
  let P := Scheme.Modules.pullback p.left
  let I := Scheme.Modules.pullback i.left
  let j := P.mapIso (I.mapIso e.symm) ≪≫ (pullbackComp p.left i.left).app _
  refine ⟨m, r, hz, b, j, hm, hr, ho, ?_⟩
  intro t a
  obtain ⟨ca, hca⟩ := hb t
  obtain ⟨hp, hv⟩ := ht p t
  refine ⟨hp, ?_, ?_⟩
  · let D := pointedRelativeDifferential i.left i.left a.left Y.structureMap Y.structureMap
      (𝟙 S) (a.w.trans (Category.comp_id _).symm) ca
    have hl : (b.s ≫ I.map e.inv) ≫ D = b.s ≫ I.map e.inv := by
      apply (cancel_mono (I.map e.hom)).mp
      have ee := he a ca
      dsimp only at ee
      unfold D I
      rw [Category.assoc, ee]
      have hh : I.map e.inv ≫ I.map e.hom = 𝟙 _ := by
        rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      unfold I at hh
      simp only [Category.assoc, reassoc_of% hh, hh, Category.id_comp, Category.comp_id]
      exact hca
    have eq := pointedRelativeDifferential_restrict i.left i.left a.left Y.structureMap
      Y.structureMap (𝟙 S) (a.w.trans (Category.comp_id _).symm) ca p.left _ _ rfl rfl hp
    simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id,
      Category.id_comp] at eq
    have h := congrArg P.map hl
    rw [Functor.map_comp _ _ D] at h
    dsimp only [j, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom]
    rw [← Category.assoc, ← Functor.map_comp, Category.assoc, ← eq, ← Category.assoc, h]
  · intro k
    have h := hv k
    simp only [Functor.map_comp, Category.assoc] at h
    dsimp only [j, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom]
    simp only [Functor.map_comp, Category.assoc]
    exact h

end HodgeAtoms
