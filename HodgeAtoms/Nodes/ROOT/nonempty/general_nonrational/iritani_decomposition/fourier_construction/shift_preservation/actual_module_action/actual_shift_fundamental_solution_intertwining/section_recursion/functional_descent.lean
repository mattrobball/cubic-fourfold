module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.weight_line_frame.transport
public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Scheme.Modules
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "U" => 𝟙_ (S).Modules
set_option backward.isDefEq.respectTransparency false

variable {X Y : Over S} (f : X ⟶ Y) (M : Y.left.Modules) (B : (S).Modules)
    (e : (pullback f.left).obj M ≅ (pullback X.hom).obj B)
    (φ : B ⟶ U) (r : Γ(X.left, ⊤))

/-- Evaluate a functional in a frame after multiplying it by a regular function. -/
theorem seidelFunctionalValue (u : 𝟙_ (Over S) ⟶ X) (x : S ⟶ Y.left)
    (h : u.left ≫ f.left = x) :
    let D := pullbackComp u.left f.left ≪≫ pullbackCongr h
    let L := pullbackObjUnitIso f.left ≪≫ (pullbackObjUnitIso X.hom).symm
    let a := e.hom ≫ (pullback X.hom).map φ ≫ L.inv ≫ globalSectionsSmul _ r
    (D.app M).hom ≫ (pointedFrameValue e u.left h u.w).hom ≫
      (pullbackId S).hom.app B ≫ φ ≫ globalSectionsSmul U (u.left.appTop r) =
      (pullback u.left).map a ≫ (D.app (𝟙_ Y.left.Modules)).hom ≫
        (pullbackObjUnitIso x).hom := by
  intro D L a
  let H := pullbackComp u.left X.hom ≪≫ pullbackCongr u.w
  have hL : (pullback u.left).map L.inv ≫ (D.app (𝟙_ Y.left.Modules)).hom ≫
      (pullbackObjUnitIso x).hom =
      (H.app U).hom ≫ (pullbackId S).hom.app U := by
    have hu := pointedFrameValue_hom L.symm u.left u.w h
    rw [pointedFrameValue_symm, Iso.symm_hom] at hu
    have hv : pointedFrameValue L u.left h u.w =
        pullbackObjUnitIso x ≪≫ (pullbackObjUnitIso (𝟙 S)).symm :=
      Iso.ext (pointedFrameValue_unit u.left h u.w)
    rw [hv, Iso.symm_hom] at hu
    rw [← Category.assoc, ← hu]
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, pullbackObjUnitIso_id]
    rfl
  have hφ : (H.app B).hom ≫ (pullbackId S).hom.app B ≫ φ =
      (pullback u.left).map ((pullback X.hom).map φ) ≫ (H.app U).hom ≫ (pullbackId S).hom.app U := by
    simpa only [Functor.id_map, Functor.comp_map, Iso.trans_hom, NatTrans.comp_app, Iso.app_hom, Category.assoc] using
      ((H ≪≫ pullbackId S).hom.naturality φ).symm
  unfold a
  simp only [Functor.map_comp, pullback_map_globalSectionsSmul, Category.assoc]
  rw [globalSectionsSmul_naturality]
  have ht := pointedFrameValue_hom e u.left h u.w
  change (D.app M).hom ≫ _ = _ ≫ (H.app B).hom at ht
  rw [← Category.assoc (D.app M).hom, ht, Category.assoc]
  simp only [← Category.assoc]
  apply congrArg (fun k => k ≫ globalSectionsSmul U (u.left.appTop r))
  simp only [Category.assoc]
  rw [hL, hφ]

/-- A scaled functional whose values agree in every fibre descends
and retains the specified values in every frame. -/
theorem seidelFunctionalDescent [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    [IsReduced (Limits.pullback f.left f.left)]
    [LocallyOfFiniteType (Limits.pullback.fst f.left f.left ≫ X.hom)]
    [M.IsQuasicoherent] {J : Type} [Fintype J]
    (i : J → (U ⟶ B)) (q : J → (B ⟶ U)) (hs : ∑ j, q j ≫ i j = 𝟙 _)
    (h : ∀ (u v : 𝟙_ (Over S) ⟶ X) (x : S ⟶ Y.left)
      (hu : u.left ≫ f.left = x) (hv : v.left ≫ f.left = x),
      (pointedFrameValue e u.left hu u.w).hom ≫ (pullbackId S).hom.app B ≫ φ ≫
        globalSectionsSmul U (u.left.appTop r) =
      (pointedFrameValue e v.left hv v.w).hom ≫ (pullbackId S).hom.app B ≫ φ ≫
        globalSectionsSmul U (v.left.appTop r)) :
    ∃ y : M ⟶ 𝟙_ Y.left.Modules, ∀ (u : 𝟙_ (Over S) ⟶ X) (x : S ⟶ Y.left)
      (hu : u.left ≫ f.left = x),
      (pullback x).map y ≫ (pullbackObjUnitIso x).hom =
      (pointedFrameValue e u.left hu u.w).hom ≫ (pullbackId S).hom.app B ≫ φ ≫
        globalSectionsSmul U (u.left.appTop r) := by
  let L := pullbackObjUnitIso f.left ≪≫ (pullbackObjUnitIso X.hom).symm
  let a := e.hom ≫ (pullback X.hom).map φ ≫ L.inv ≫ globalSectionsSmul _ r
  let T := pullback X.hom
  have ht : ∑ j, T.map (q j) ≫ T.map (i j) = 𝟙 _ := by
    simpa only [Functor.map_sum, Functor.map_comp, CategoryTheory.Functor.map_id] using congrArg T.map hs
  refine (seidelSectionDescent f M _ a
    (fun j => L.hom ≫ T.map (i j) ≫ e.inv) (fun j => e.hom ≫ T.map (q j) ≫ L.inv)
    ?_ ?_).elim ?_
  · simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc (T.map (q _)), ← Preadditive.sum_comp, ht, Category.id_comp,
      Iso.hom_inv_id]
  · intro u v x hu hv
    refine ⟨(pointedFrameValue e u.left hu u.w).hom ≫ (pullbackId S).hom.app B ≫ φ ≫
      globalSectionsSmul U (u.left.appTop r) ≫ (pullbackObjUnitIso x).inv, ?_, ?_⟩
    · rw [← cancel_mono (pullbackObjUnitIso x).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact seidelFunctionalValue f M B e φ r u x hu
    · rw [← cancel_mono (pullbackObjUnitIso x).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [h u v x hu hv]
      exact seidelFunctionalValue f M B e φ r v x hv
  · intro y hy
    refine ⟨y, ?_⟩
    intro u x hu
    let D := pullbackComp u.left f.left ≪≫ pullbackCongr hu
    rw [← cancel_epi (D.app M).hom, seidelFunctionalValue f M B e φ r u x hu]
    rw [← Category.assoc, Iso.app_hom, ← D.hom.naturality y, Category.assoc]
    change (pullback u.left).map ((pullback f.left).map y) ≫ _ = _
    rw [hy]
    rfl

end HodgeAtoms
