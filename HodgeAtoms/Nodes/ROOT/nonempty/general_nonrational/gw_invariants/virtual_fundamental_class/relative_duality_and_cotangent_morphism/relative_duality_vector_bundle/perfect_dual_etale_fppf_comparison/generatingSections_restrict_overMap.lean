module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

@[blueprint "generatingSections_restrict_overMap"]
theorem generatingSections_restrict_overMap
    (M : SheafOfModules.{u} (ringCatSheaf R))
    {X Y : C} (G : (M.over X).GeneratingSections) (f : Y ⟶ X) :
    ∃ H : (M.over Y).GeneratingSections, ∃ hI : H.I = G.I,
      (∀ i : G.I, H.s (cast hI.symm i) =
        (SheafOfModules.overSectionsEquiv M Y).symm
          (M.val.map f.op (SheafOfModules.overSectionsEquiv M X (G.s i)))) ∧
      (IsIso G.π → IsIso H.π) ∧ (G.IsFiniteType → H.IsFiniteType) := by
  -- `overMap (ringCatSheaf R) f` preserves colimits (no pullbacks on `C`).
  have hP : PreservesColimitsOfSize.{u, u}
      (SheafOfModules.pushforward.{u} (J := J.over Y) (K := J.over X)
        (F := Over.map f) (S := (ringCatSheaf R).over Y)
        (R := (ringCatSheaf R).over X) (𝟙 _)) := by
    have hPSh : PreservesColimitsOfSize.{u, u}
        (PresheafOfModules.pushforward.{u} (F := Over.map f)
          (TauCeti.SheafOfModules.pushforwardRingIso
            (J := J.over Y) (K := J.over X) (Over.map f)
            ((ringCatSheaf R).over X)).inv) := by
      constructor
      intro K _
      constructor
      intro D
      refine ⟨fun {c} hc ↦ ⟨PresheafOfModules.evaluationJointlyReflectsColimits _ _
        fun W ↦ ?_⟩⟩
      exact isColimitOfPreserves
        (PresheafOfModules.evaluation ((ringCatSheaf R).over X).obj
          ((Over.map f).op.obj W) ⋙
          ModuleCat.restrictScalars
            ((TauCeti.SheafOfModules.pushforwardRingIso
              (J := J.over Y) (K := J.over X) (Over.map f)
              ((ringCatSheaf R).over X)).inv.app W).hom) hc
    constructor
    intro K _
    constructor
    intro D
    have hL : PreservesColimitsOfShape K
        (PresheafOfModules.sheafification.{u}
          (R := (ringCatSheaf R).over X) (𝟙 ((ringCatSheaf R).over X).obj)) :=
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 ((ringCatSheaf R).over X).obj)).leftAdjoint_preservesColimits.1
    have hLP : PreservesColimitsOfShape K
        (PresheafOfModules.sheafification.{u}
            (R := (ringCatSheaf R).over X) (𝟙 ((ringCatSheaf R).over X).obj) ⋙
          SheafOfModules.pushforward.{u} (J := J.over Y) (K := J.over X)
            (F := Over.map f) (S := (ringCatSheaf R).over Y)
            (R := (ringCatSheaf R).over X) (𝟙 _)) := by
      have e := (TauCeti.SheafOfModules.pushforwardSheafificationNatIso
          (J := J.over Y) (K := J.over X) (Over.map f)
          ((ringCatSheaf R).over X)).symm
      refine @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _ e ?_
      exact @Limits.comp_preservesColimitsOfShape _ _ _ _ _ _ _ _ _ _ hPSh.1
        (PresheafOfModules.sheafificationAdjunction _).leftAdjoint_preservesColimits.1
    have : PreservesColimit
        ((D ⋙ SheafOfModules.forget ((ringCatSheaf R).over X)) ⋙
          PresheafOfModules.sheafification.{u}
            (R := (ringCatSheaf R).over X) (𝟙 ((ringCatSheaf R).over X).obj))
        (SheafOfModules.pushforward.{u} (J := J.over Y) (K := J.over X)
          (F := Over.map f) (S := (ringCatSheaf R).over Y)
          (R := (ringCatSheaf R).over X) (𝟙 _)) :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves _
          (colimit.isColimit (D ⋙ SheafOfModules.forget ((ringCatSheaf R).over X))))
        (isColimitOfPreserves
          (PresheafOfModules.sheafification.{u}
              (R := (ringCatSheaf R).over X) (𝟙 ((ringCatSheaf R).over X).obj) ⋙
            SheafOfModules.pushforward.{u} (J := J.over Y) (K := J.over X)
              (F := Over.map f) (S := (ringCatSheaf R).over Y)
              (R := (ringCatSheaf R).over X) (𝟙 _))
          (colimit.isColimit (D ⋙ SheafOfModules.forget ((ringCatSheaf R).over X))))
    let e : D ≅ (D ⋙ SheafOfModules.forget ((ringCatSheaf R).over X)) ⋙
        PresheafOfModules.sheafification.{u}
          (R := (ringCatSheaf R).over X) (𝟙 ((ringCatSheaf R).over X).obj) :=
      Functor.isoWhiskerLeft D
        (asIso (PresheafOfModules.sheafificationAdjunction
          (𝟙 ((ringCatSheaf R).over X).obj)).counit).symm
    exact preservesColimit_of_iso_diagram _ e.symm
  have hφ : (Sheaf.pushforwardOverMapIso (ringCatSheaf R) f).inv = 𝟙 _ := by
    ext1
    rfl
  let F := SheafOfModules.overMap.{u} (ringCatSheaf R) f
  have hF : PreservesColimitsOfSize.{u, u} F := by
    refine ⟨fun {K} _ => ?_⟩
    have hPShape : PreservesColimitsOfShape K
        (SheafOfModules.pushforward.{u} (J := J.over Y) (K := J.over X)
          (F := Over.map f) (S := (ringCatSheaf R).over Y)
          (R := (ringCatSheaf R).over X) (𝟙 _)) := hP.1
    exact preservesColimitsOfShape_of_natIso (SheafOfModules.pushforwardCongr hφ.symm)
  haveI : PreservesColimitsOfSize.{u, u} F := hF
  haveI : PreservesColimitsOfSize.{0, 0} F := preservesColimitsOfSize_shrink _
  let η : SheafOfModules.unit ((ringCatSheaf R).over Y) ≅
      F.obj (SheafOfModules.unit ((ringCatSheaf R).over X)) :=
    (SheafOfModules.overMapUnitIso (R := ringCatSheaf R) f).symm
  let e := (SheafOfModules.overFunctorMap (ringCatSheaf R) f).app M
  refine ⟨{ I := G.I, s := fun i ↦ SheafOfModules.sectionsMap e.hom ((G.map F η).s i), epi := ?_ },
    rfl, ?_, ?_, ?_⟩
  · -- The transported family generates: its generating morphism is `G.π` pushed forward along `F`,
    -- followed by the comparison with restriction to `Y`.
    have key : (M.over Y).freeHomEquiv.symm
        (fun (i : G.I) ↦ SheafOfModules.sectionsMap e.hom ((G.map F η).s i)) =
          (G.map F η).π ≫ e.hom :=
      (SheafOfModules.freeHomEquiv_symm_comp _ _).symm
    rw [key, SheafOfModules.GeneratingSections.map_π_eq]
    have hF0 : PreservesColimitsOfSize.{0, 0} F := preservesColimitsOfSize_shrink _
    haveI : PreservesColimitsOfShape WalkingSpan F := hF0.preservesColimitsOfShape
    haveI : F.PreservesEpimorphisms := inferInstance
    exact epi_comp _ _
  · -- Sections are the restrictions of the sections of `G` along `f`.
    intro i
    show SheafOfModules.sectionsMap e.hom ((G.map F η).s i) = _
    refine (SheafOfModules.unitHomEquiv (M.over Y)).symm.injective ?_
    rw [(SheafOfModules.unitHomEquiv_symm_comp _ _).symm]
    show ((F.obj (M.over X)).unitHomEquiv.symm ((G.map F η).s i)) ≫ e.hom = _
    rw [SheafOfModules.GeneratingSections.map_s,
      SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply, Category.assoc]
    -- Compare the two morphisms `unit (R.over Y) ⟶ M.over Y` on values.
    have hval : ∀ (W : Over Y) (r : ((ringCatSheaf R).over Y).obj.obj (op W)),
        (SheafOfModules.ιFree i ≫ (G.mapFreeHom F η ≫ e.hom)).val.app (op W) r =
          ((SheafOfModules.unitHomEquiv (M.over Y)).symm
            ((SheafOfModules.overSectionsEquiv M Y).symm
              (M.val.map f.op (SheafOfModules.overSectionsEquiv M X (G.s i))))).val.app (op W) r := by
      intro W r
      have hr (g : SheafOfModules.unit ((ringCatSheaf R).over Y) ⟶ M.over Y)
          (r : ((ringCatSheaf R).over Y).obj.obj (op W)) :
          g.val.app (op W) r = r • g.val.app (op W)
            (1 : ((ringCatSheaf R).over Y).obj.obj (op W)) := by
        calc g.val.app (op W) r = g.val.app (op W)
              (r • (1 : ((ringCatSheaf R).over Y).obj.obj (op W))) := by
              rw [smul_eq_mul, mul_one]
          _ = r • g.val.app (op W) (1 : ((ringCatSheaf R).over Y).obj.obj (op W)) :=
              map_smul (g.val.app (op W)).hom r _
      rw [hr (SheafOfModules.ιFree i ≫ (G.mapFreeHom F η ≫ e.hom)) r,
        hr ((SheafOfModules.unitHomEquiv (M.over Y)).symm
          ((SheafOfModules.overSectionsEquiv M Y).symm
            (M.val.map f.op (SheafOfModules.overSectionsEquiv M X (G.s i))))) r]
      congr 1
      -- Compare the values at `1`.
      have hf1 : (SheafOfModules.ιFree i ≫ (G.mapFreeHom F η ≫ e.hom)).val.app (op W)
            (1 : ((ringCatSheaf R).over Y).obj.obj (op W)) =
          e.hom.val.app (op W)
            ((F.map G.π).val.app (op W)
              (((SheafOfModules.mapFreeIso F G.I η).hom).val.app (op W)
                ((SheafOfModules.ιFree i).val.app (op W)
                  (1 : ((ringCatSheaf R).over Y).obj.obj (op W))))) :=
        rfl
      rw [hf1]
      -- Reduce the value at `1` along the basis map `mapFreeIso`.
      have h1 := SheafOfModules.ιFree_mapFreeIso_hom F G.I η i
      have h2 : ((SheafOfModules.mapFreeIso F G.I η).hom).val.app (op W)
            ((SheafOfModules.ιFree i).val.app (op W)
              (1 : ((ringCatSheaf R).over Y).obj.obj (op W))) =
          (F.map (SheafOfModules.ιFree i)).val.app (op W)
            ((η.hom).val.app (op W)
              (1 : ((ringCatSheaf R).over Y).obj.obj (op W))) := by
        have h3 := congrArg (fun p ↦ (p.val.app (op W)).hom) h1
        rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp] at h3
        exact congrArg (fun L ↦ L (1 : ((ringCatSheaf R).over Y).obj.obj (op W))) h3
      rw [h2]
      have hη : (η.hom).val.app (op W)
            (1 : ((ringCatSheaf R).over Y).obj.obj (op W)) =
            (1 : ((ringCatSheaf R).over Y).obj.obj (op W)) := rfl
      rw [hη]
      have h4 : (F.map (SheafOfModules.ιFree i)).val.app (op W)
            (1 : ((ringCatSheaf R).over Y).obj.obj (op W)) =
          (SheafOfModules.ιFree (R := (ringCatSheaf R).over X) i).val.app (op ((Over.map f).obj W))
            (1 : ((ringCatSheaf R).over X).obj.obj (op ((Over.map f).obj W))) := rfl
      rw [h4]
      have h5 : (SheafOfModules.ιFree (R := (ringCatSheaf R).over X) i).val.app (op ((Over.map f).obj W))
            (1 : ((ringCatSheaf R).over X).obj.obj (op ((Over.map f).obj W))) =
          (SheafOfModules.freeSection i).eval (op ((Over.map f).obj W)) := by
        have h6 : (SheafOfModules.unitHomEquiv (SheafOfModules.free (R := (ringCatSheaf R).over X) G.I)).symm
              (SheafOfModules.freeSection (R := (ringCatSheaf R).over X) i) =
              SheafOfModules.ιFree (R := (ringCatSheaf R).over X) i := by
          have h7 := SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply
            (𝟙 (SheafOfModules.free (R := (ringCatSheaf R).over X) G.I)) i
          rw [Category.comp_id] at h7
          exact h7
        rw [← h6, TauCeti.SheafOfModules.unitHomEquiv_symm_val_app, one_smul]
      rw [h5]
      have h8 : (F.map G.π).val.app (op W)
            ((SheafOfModules.freeSection i).eval (op ((Over.map f).obj W))) =
          (G.s i).val (op ((Over.map f).obj W)) := by
        have h9 : (SheafOfModules.sectionsMap G.π (SheafOfModules.freeSection i)).val (op ((Over.map f).obj W)) =
            (G.s i).val (op ((Over.map f).obj W)) := by
          rw [SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection]
        exact h9
      rw [h8]
      have h10 : (e.hom).val.app (op W)
            ((G.s i).val (op ((Over.map f).obj W))) =
          (G.s i).val (op ((Over.map f).obj W)) := rfl
      rw [h10]
      -- The transported generator evaluated at `W` is the restriction of `G.s i` along `f`.
      have h11 : (G.s i).val (op ((Over.map f).obj W)) =
          M.val.map W.hom.op (M.val.map f.op
            (SheafOfModules.overSectionsEquiv M X (G.s i))) := by
        let t : (Over.map f).obj W ⟶ Over.mk (𝟙 X) := Over.homMk (W.hom ≫ f) (by simp)
        have h := PresheafOfModules.sections_property (G.s i) t.op
        rw [show (SheafOfModules.overSectionsEquiv M X (G.s i)) =
              (G.s i).val (op (Over.mk (𝟙 X))) from
              SheafOfModules.overSectionsEquiv_apply M X (G.s i), ← h]
        have hmap : (M.over X).val.map t.op ((G.s i).val (op (Over.mk (𝟙 X)))) =
            M.val.map (W.hom ≫ f).op ((G.s i).val (op (Over.mk (𝟙 X)))) := by
          exact PresheafOfModules.pushforward_obj_map_apply (F := Over.forget X)
            _ M.val t.op _
        rw [hmap, show (W.hom ≫ f).op = f.op ≫ W.hom.op from rfl]
        exact M.val.map_comp_apply f.op W.hom.op _
      rw [h11, TauCeti.SheafOfModules.unitHomEquiv_symm_val_app, one_smul]
      exact (SheafOfModules.overSectionsEquiv_symm_apply_eval M Y _ W).symm
    -- Conclude the two morphisms are equal, hence the sections are equal.
    have hval' : (SheafOfModules.ιFree i ≫ (G.mapFreeHom F η ≫ e.hom)).val =
        ((SheafOfModules.unitHomEquiv (M.over Y)).symm
            ((SheafOfModules.overSectionsEquiv M Y).symm
              (M.val.map f.op (SheafOfModules.overSectionsEquiv M X (G.s i))))).val := by
      apply PresheafOfModules.hom_ext
      intro X'
      induction X' using Opposite.rec with | op W =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      exact hval W r
    exact SheafOfModules.hom_ext hval'
  · -- If the generating morphism of `G` is invertible, so is the one of `H`.
    intro h
    haveI := h
    show IsIso ((M.over Y).freeHomEquiv.symm
        (fun i ↦ SheafOfModules.sectionsMap e.hom ((G.map F η).s i)))
    rw [(SheafOfModules.freeHomEquiv_symm_comp _ _).symm]
    show IsIso ((G.map F η).π ≫ e.hom)
    rw [SheafOfModules.GeneratingSections.map_π_eq]
    let iABC := (SheafOfModules.mapFreeIso F G.I η)
      ≪≫ F.mapIso (asIso G.π) ≪≫ e
    exact iABC.isIso_hom
  · -- If the index type of `G` is finite, so is the one of `H`.
    intro h
    exact ⟨h.finite⟩

end HodgeAtoms
