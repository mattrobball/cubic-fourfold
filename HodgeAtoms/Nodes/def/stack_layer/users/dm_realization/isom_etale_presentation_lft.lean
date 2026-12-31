module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_lifted_iso
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step 1 of `dm_from_finite_stabilizers` (assessment #352): for an algebraic stack `X`, a
scheme `T`, arbitrary `a b : h_T ⟶ X` and an algebraic-space representation `R` of
`h_T ×_{a,X,b} h_T`, the presheaf `Isom_T(a, b) = R.isomSpace` has an étale presentation
`π : h_U ⟶ Isom_T(a, b)` whose composite morphism of schemes `U ⟶ T` is locally of finite
type. No finiteness, separatedness or decency hypothesis is used. -/
@[blueprint "def.stack_layer.users.dm_realization.isom_etale_presentation_lft"]
theorem exists_etalePresentation_isomSpace_locallyOfFiniteType
    (X : StackInGroupoids.{u}) (hX : IsAlgebraicStack X) {T : Scheme.{u}}
    (a b : StackInGroupoids.Hom (schemeStack T) X) (R : SpaceRep a b) :
    ∃ π : EtalePresentation R.isomSpace,
      LocallyOfFiniteType (yoneda.preimage (π.a ≫ R.isomToBase)) := by
  classical
  obtain ⟨A⟩ := hX.nonempty_smoothAtlas
  obtain ⟨Rb, πb, hπbSmooth, -⟩ :=
    SmoothAtlas.atlasPullback_smooth_surj_etale_presentation X A b
  obtain ⟨B, hBT⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_contains T
  obtain ⟨V, e, u, -, heEt, heSurj, φ⟩ :=
    StacksBridge.exists_etale_local_lift_atlas B A hBT a
  obtain ⟨φiso⟩ := φ
  -- the two scheme maps from the chart of `Rb.space`
  let p : πb.U ⟶ A.U := yoneda.preimage (πb.a ≫ Rb.toSource)
  let g : πb.U ⟶ T := yoneda.preimage (πb.a ≫ Rb.toBase)
  have hp : yoneda.map p = πb.a ≫ Rb.toSource := yoneda.map_preimage _
  have hg : yoneda.map g = πb.a ≫ Rb.toBase := yoneda.map_preimage _
  have hgSmooth : Smooth g := hπbSmooth
  -- left nested pullback `L = (h_V ×_{u} Rb.space) ×_{e} h_V`
  let wL : pullback (pullback.snd (yoneda.map u) Rb.toSource ≫ Rb.toBase) (yoneda.map e) ⟶
      yoneda.obj V := pullback.fst _ _ ≫ pullback.fst _ _
  let rL : pullback (pullback.snd (yoneda.map u) Rb.toSource ≫ Rb.toBase) (yoneda.map e) ⟶
      Rb.space := pullback.fst _ _ ≫ pullback.snd _ _
  let vL : pullback (pullback.snd (yoneda.map u) Rb.toSource ≫ Rb.toBase) (yoneda.map e) ⟶
      yoneda.obj V := pullback.snd _ _
  have hrL₁ : rL ≫ Rb.toSource = wL ≫ yoneda.map u := by
    simp only [rL, wL, Category.assoc, pullback.condition]
  have hrL₂ : rL ≫ Rb.toBase = vL ≫ yoneda.map e := by
    simp only [rL, vL, Category.assoc, pullback.condition]
  -- right nested pullback `Rr = (R.space ×_{e} h_V) ×_{e} h_V`
  let rR : pullback (pullback.fst R.toSource (yoneda.map e) ≫ R.toBase) (yoneda.map e) ⟶
      R.space := pullback.fst _ _ ≫ pullback.fst _ _
  let wR : pullback (pullback.fst R.toSource (yoneda.map e) ≫ R.toBase) (yoneda.map e) ⟶
      yoneda.obj V := pullback.fst _ _ ≫ pullback.snd _ _
  let vR : pullback (pullback.fst R.toSource (yoneda.map e) ≫ R.toBase) (yoneda.map e) ⟶
      yoneda.obj V := pullback.snd _ _
  have hrR₁ : rR ≫ R.toSource = wR ≫ yoneda.map e := by
    simp only [rR, wR, Category.assoc, pullback.condition]
  have hrR₂ : rR ≫ R.toBase = vR ≫ yoneda.map e := by
    simp only [rR, vR, Category.assoc, pullback.condition]
  -- the one-sided overlap isomorphism, transporting along `φ.symm` on the left and refl on right
  have hφ : Nonempty ((A.map.app (.mk (op V))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨u⟩⟩) ≅
      (a.app (.mk (op V))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V ⟶ T)) from ⟨⟨e⟩⟩)) := ⟨φiso.symm⟩
  have hψ : Nonempty ((b.app (.mk (op V))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V ⟶ T)) from ⟨⟨e⟩⟩) ≅
      (b.app (.mk (op V))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V ⟶ T)) from ⟨⟨e⟩⟩)) := ⟨Iso.refl _⟩
  obtain ⟨ι, hιw, hιv⟩ :=
    StacksBridge.nonempty_iso_lifted_overlap_general Rb R hφ.some hψ.some
  have hιw' : ι.hom ≫ wR = wL := hιw
  have hιv' : ι.hom ≫ vR = vL := hιv
  have hιwi : ι.inv ≫ wL = wR := by
    rw [← hιw', ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hιvi : ι.inv ≫ vL = vR := by
    rw [← hιv', ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  -- diagonal restrictions `DL`, `DR`: the two `h_V`-coordinates agree
  have hdiagfst : Limits.diag (yoneda.obj V) ≫ Limits.prod.fst = 𝟙 (yoneda.obj V) :=
    Limits.prod.lift_fst _ _
  have hdiagsnd : Limits.diag (yoneda.obj V) ≫ Limits.prod.snd = 𝟙 (yoneda.obj V) :=
    Limits.prod.lift_snd _ _
  let dlF : pullback (Limits.prod.lift wL vL) (Limits.diag (yoneda.obj V)) ⟶
      pullback (pullback.snd (yoneda.map u) Rb.toSource ≫ Rb.toBase) (yoneda.map e) :=
    pullback.fst _ _
  let dlS : pullback (Limits.prod.lift wL vL) (Limits.diag (yoneda.obj V)) ⟶ yoneda.obj V :=
    pullback.snd _ _
  have hdlw : dlF ≫ wL = dlS := by
    simpa using congrArg (· ≫ Limits.prod.fst)
      (pullback.condition (f := Limits.prod.lift wL vL) (g := Limits.diag (yoneda.obj V)))
  have hdlv : dlF ≫ vL = dlS := by
    simpa using congrArg (· ≫ Limits.prod.snd)
      (pullback.condition (f := Limits.prod.lift wL vL) (g := Limits.diag (yoneda.obj V)))
  let drF : pullback (Limits.prod.lift wR vR) (Limits.diag (yoneda.obj V)) ⟶
      pullback (pullback.fst R.toSource (yoneda.map e) ≫ R.toBase) (yoneda.map e) :=
    pullback.fst _ _
  let drS : pullback (Limits.prod.lift wR vR) (Limits.diag (yoneda.obj V)) ⟶ yoneda.obj V :=
    pullback.snd _ _
  have hdrw : drF ≫ wR = drS := by
    simpa using congrArg (· ≫ Limits.prod.fst)
      (pullback.condition (f := Limits.prod.lift wR vR) (g := Limits.diag (yoneda.obj V)))
  have hdrv : drF ≫ vR = drS := by
    simpa using congrArg (· ≫ Limits.prod.snd)
      (pullback.condition (f := Limits.prod.lift wR vR) (g := Limits.diag (yoneda.obj V)))
  -- the diagonal iso `DL ≅ DR` induced by `ι`
  let ιDhom : pullback (Limits.prod.lift wL vL) (Limits.diag (yoneda.obj V)) ⟶
      pullback (Limits.prod.lift wR vR) (Limits.diag (yoneda.obj V)) :=
    pullback.lift (dlF ≫ ι.hom) dlS (by
      apply Limits.prod.hom_ext <;>
        simp only [Category.assoc, Limits.prod.lift_fst, Limits.prod.lift_snd, hdiagfst,
          hdiagsnd, hιw', hιv', hdlw, hdlv, Category.comp_id])
  let ιDinv : pullback (Limits.prod.lift wR vR) (Limits.diag (yoneda.obj V)) ⟶
      pullback (Limits.prod.lift wL vL) (Limits.diag (yoneda.obj V)) :=
    pullback.lift (drF ≫ ι.inv) drS (by
      apply Limits.prod.hom_ext <;>
        simp only [Category.assoc, Limits.prod.lift_fst, Limits.prod.lift_snd, hdiagfst,
          hdiagsnd, hιwi, hιvi, hdrw, hdrv, Category.comp_id])
  have hιDhom_drF : ιDhom ≫ drF = dlF ≫ ι.hom := pullback.lift_fst _ _ _
  have hιDhom_drS : ιDhom ≫ drS = dlS := pullback.lift_snd _ _ _
  have hιDinv_dlF : ιDinv ≫ dlF = drF ≫ ι.inv := pullback.lift_fst _ _ _
  have hιDinv_dlS : ιDinv ≫ dlS = drS := pullback.lift_snd _ _ _
  let ιD : pullback (Limits.prod.lift wL vL) (Limits.diag (yoneda.obj V)) ≅
      pullback (Limits.prod.lift wR vR) (Limits.diag (yoneda.obj V)) :=
    ⟨ιDhom, ιDinv, by
      apply pullback.hom_ext <;>
        simp [ιDhom, ιDinv, drF, drS, dlF, dlS], by
      apply pullback.hom_ext <;>
        simp [ιDhom, ιDinv, drF, drS, dlF, dlS]⟩
  -- `DR ≅ pullback (yoneda.map e) R.isomToBase`: the equalizer description of `DR`
  let eqF : pullback (Limits.prod.lift wR vR) (Limits.diag (yoneda.obj V)) ⟶ R.isomSpace :=
    Limits.equalizer.lift (drF ≫ rR) (by
      simp only [Category.assoc, hrR₁, hrR₂, reassoc_of% hdrw, reassoc_of% hdrv])
  have heqF_ι : eqF ≫ Limits.equalizer.ι R.toSource R.toBase = drF ≫ rR :=
    Limits.equalizer.lift_ι _ _
  let PB : SchemePresheaf.{u} := pullback (yoneda.map e) R.isomToBase
  let pbF : PB ⟶ yoneda.obj V := pullback.fst _ _
  let pbS : PB ⟶ R.isomSpace := pullback.snd _ _
  have hPBcond : pbF ≫ yoneda.map e = pbS ≫ R.isomToBase := pullback.condition
  let isoDRhom : pullback (Limits.prod.lift wR vR) (Limits.diag (yoneda.obj V)) ⟶ PB :=
    pullback.lift (drF ≫ wR) eqF (by
      calc (drF ≫ wR) ≫ yoneda.map e
          = (eqF ≫ Limits.equalizer.ι R.toSource R.toBase) ≫ R.toBase := by
            rw [heqF_ι]
            simp only [Category.assoc, hrR₂, reassoc_of% hdrw, reassoc_of% hdrv]
        _ = eqF ≫ R.isomToBase :=
            (Category.assoc eqF _ _).trans (congrArg (eqF ≫ ·) R.isomToBase_eq).symm)
  have hisoDRhom_pbF : isoDRhom ≫ pbF = drF ≫ wR := pullback.lift_fst _ _ _
  have hisoDRhom_pbS : isoDRhom ≫ pbS = eqF := pullback.lift_snd _ _ _
  let innerPB : PB ⟶ pullback (pullback.fst R.toSource (yoneda.map e) ≫ R.toBase)
      (yoneda.map e) :=
    pullback.lift (pullback.lift (pbS ≫ Limits.equalizer.ι R.toSource R.toBase) pbF (by
      have hPB := hPBcond
      rw [R.isomToBase_eq] at hPB
      rw [← Limits.equalizer.condition R.toSource R.toBase] at hPB
      exact (Category.assoc _ _ _).trans hPB.symm)) pbF (by
      have hPB := hPBcond
      rw [R.isomToBase_eq] at hPB
      rw [← Category.assoc, pullback.lift_fst]
      exact (Category.assoc _ _ _).trans hPB.symm)
  have hinnerPB_snd : innerPB ≫ vR = pbF := by simp only [innerPB, vR, pullback.lift_snd]
  have hinnerPB_fstfst : innerPB ≫ rR = pbS ≫ Limits.equalizer.ι R.toSource R.toBase := by
    simp only [innerPB, rR, ← Category.assoc, pullback.lift_fst]
  have hinnerPB_wR : innerPB ≫ wR = pbF := by
    simp only [innerPB, wR, ← Category.assoc, pullback.lift_fst, pullback.lift_snd]
  let isoDRinv : PB ⟶ pullback (Limits.prod.lift wR vR) (Limits.diag (yoneda.obj V)) :=
    pullback.lift innerPB pbF (by
      apply Limits.prod.hom_ext <;>
        simp only [Category.assoc, Limits.prod.lift_fst, Limits.prod.lift_snd, hdiagfst,
          hdiagsnd, hinnerPB_wR, hinnerPB_snd, Category.comp_id])
  have hisoDRinv_drF : isoDRinv ≫ drF = innerPB := pullback.lift_fst _ _ _
  have hisoDRinv_drS : isoDRinv ≫ drS = pbF := pullback.lift_snd _ _ _
  have hisoDRhom_inner : isoDRhom ≫ innerPB = drF := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · have h1 : (isoDRhom ≫ innerPB) ≫ rR = drF ≫ rR :=
          calc (isoDRhom ≫ innerPB) ≫ rR = isoDRhom ≫ (pbS ≫
                Limits.equalizer.ι R.toSource R.toBase) := by
                rw [Category.assoc, hinnerPB_fstfst]
            _ = (isoDRhom ≫ pbS) ≫ Limits.equalizer.ι R.toSource R.toBase :=
                (Category.assoc _ _ _).symm
            _ = drF ≫ rR := by rw [hisoDRhom_pbS, heqF_ι]
        exact h1
      · have h2 : (isoDRhom ≫ innerPB) ≫ wR = drF ≫ wR := by
          simp only [Category.assoc, hinnerPB_wR, hisoDRhom_pbF]
        exact h2
    · have h3 : (isoDRhom ≫ innerPB) ≫ vR = drF ≫ vR := by
        simp only [Category.assoc, hinnerPB_snd, hisoDRhom_pbF, hdrw, hdrv]
      exact h3
  let isoDR : pullback (Limits.prod.lift wR vR) (Limits.diag (yoneda.obj V)) ≅ PB :=
    ⟨isoDRhom, isoDRinv, by
      apply pullback.hom_ext
      · rw [Category.id_comp, Category.assoc, hisoDRinv_drF, hisoDRhom_inner]
      · rw [Category.id_comp, Category.assoc, hisoDRinv_drS, hisoDRhom_pbF, hdrw], by
      apply pullback.hom_ext
      · rw [Category.id_comp, Category.assoc, hisoDRhom_pbF, ← Category.assoc, hisoDRinv_drF,
          hinnerPB_wR]
      · calc (isoDRinv ≫ isoDRhom) ≫ pbS = isoDRinv ≫ eqF := by
              rw [Category.assoc, hisoDRhom_pbS]
          _ = pbS := by
              apply (cancel_mono (Limits.equalizer.ι R.toSource R.toBase)).mp
              calc (isoDRinv ≫ eqF) ≫ Limits.equalizer.ι R.toSource R.toBase
                  = isoDRinv ≫ (eqF ≫ Limits.equalizer.ι R.toSource R.toBase) :=
                    Category.assoc _ _ _
                _ = isoDRinv ≫ (drF ≫ rR) := by rw [heqF_ι]
                _ = pbS ≫ Limits.equalizer.ι R.toSource R.toBase := by
                    rw [← Category.assoc, hisoDRinv_drF, hinnerPB_fstfst]
          _ = 𝟙 _ ≫ pbS := (Category.id_comp _).symm⟩
  -- the map `DL ⟶ Isom` and its base-change property
  let θDR : pullback (Limits.prod.lift wR vR) (Limits.diag (yoneda.obj V)) ⟶ R.isomSpace :=
    isoDRhom ≫ pbS
  let θDL : pullback (Limits.prod.lift wL vL) (Limits.diag (yoneda.obj V)) ⟶ R.isomSpace :=
    ιDhom ≫ θDR
  have : (MorphismProperty.presheaf @Surjective.{u}).RespectsIso :=
    MorphismProperty.relative_respectsIso _
  have : (MorphismProperty.presheaf @Etale.{u}).RespectsIso :=
    MorphismProperty.relative_respectsIso _
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have : IsIso isoDRhom := ⟨isoDRinv, isoDR.hom_inv_id, isoDR.inv_hom_id⟩
  have : IsIso ιDhom := ⟨ιDinv, ιD.hom_inv_id, ιD.inv_hom_id⟩
  have hpbSndEt : MorphismProperty.presheaf @Etale pbS :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (yoneda.map e) R.isomToBase)
      (MorphismProperty.relative_map heEt)
  have hpbSndSurj : MorphismProperty.presheaf @Surjective pbS :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (yoneda.map e) R.isomToBase)
      (MorphismProperty.relative_map heSurj)
  have hθDREt : MorphismProperty.presheaf @Etale θDR :=
    MorphismProperty.RespectsIso.precomp _ isoDRhom _ hpbSndEt
  have hθDRSurj : MorphismProperty.presheaf @Surjective θDR :=
    MorphismProperty.RespectsIso.precomp _ isoDRhom _ hpbSndSurj
  have hθDLEt : MorphismProperty.presheaf @Etale θDL :=
    MorphismProperty.RespectsIso.precomp _ ιDhom _ hθDREt
  have hθDLSurj : MorphismProperty.presheaf @Surjective θDL :=
    MorphismProperty.RespectsIso.precomp _ ιDhom _ hθDRSurj
  -- the nested scheme chart `Y` of `L`, pulled back from `πb`
  let h11 : yoneda.obj (pullback u p) ⟶ pullback (yoneda.map u) Rb.toSource :=
    pullback.lift (yoneda.map (pullback.fst u p))
      (yoneda.map (pullback.snd u p) ≫ πb.a) (by
        rw [Category.assoc, ← hp, ← yoneda.map_comp, ← yoneda.map_comp, pullback.condition])
  have hh11 : h11 ≫ pullback.snd (yoneda.map u) Rb.toSource =
      yoneda.map (pullback.snd u p) ≫ πb.a := pullback.lift_snd _ _ _
  have hA : IsPullback h11 (yoneda.map (pullback.snd u p))
      (pullback.snd (yoneda.map u) Rb.toSource) πb.a := by
    refine IsPullback.of_right ?_ hh11 (IsPullback.of_hasPullback (yoneda.map u) Rb.toSource)
    rw [pullback.lift_fst, ← hp]
    exact (IsPullback.of_hasPullback u p).map yoneda
  let cw : yoneda.obj (pullback (pullback.snd u p ≫ g) e) ⟶
      pullback (pullback.snd (yoneda.map u) Rb.toSource ≫ Rb.toBase) (yoneda.map e) :=
    pullback.lift (yoneda.map (pullback.fst (pullback.snd u p ≫ g) e) ≫ h11)
      (yoneda.map (pullback.snd (pullback.snd u p ≫ g) e)) (by
        rw [Category.assoc, reassoc_of% hh11, ← hg, ← yoneda.map_comp, ← yoneda.map_comp,
          ← yoneda.map_comp, pullback.condition])
  have hB : IsPullback cw
      (yoneda.map (pullback.fst (pullback.snd u p ≫ g) e))
      (pullback.fst (pullback.snd (yoneda.map u) Rb.toSource ≫ Rb.toBase) (yoneda.map e)) h11 := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (pullback.snd (yoneda.map u) Rb.toSource ≫ Rb.toBase)
        (yoneda.map e)).flip
    rw [pullback.lift_snd, reassoc_of% hh11, ← hg, ← yoneda.map_comp]
    exact ((IsPullback.of_hasPullback (pullback.snd u p ≫ g) e).map yoneda).flip
  have hP : IsPullback cw
      (yoneda.map (pullback.fst (pullback.snd u p ≫ g) e ≫ pullback.snd u p)) rL πb.a :=
    hB.paste_vert hA
  have hcwEt : MorphismProperty.presheaf @Etale cw :=
    MorphismProperty.of_isPullback hP.flip πb.isEtaleAtlas.etale
  have hcwSurj : MorphismProperty.presheaf @Surjective cw :=
    MorphismProperty.of_isPullback hP.flip πb.isEtaleAtlas.surjective
  let wY : pullback (pullback.snd u p ≫ g) e ⟶ V :=
    pullback.fst _ _ ≫ pullback.fst _ _
  let vY : pullback (pullback.snd u p ≫ g) e ⟶ V := pullback.snd _ _
  have hwY : cw ≫ wL = yoneda.map wY := by
    show cw ≫ wL = yoneda.map (pullback.fst (pullback.snd u p ≫ g) e ≫ pullback.fst u p)
    simp only [cw, wL, h11]
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
      ← yoneda.map_comp]
  have hvY : cw ≫ vL = yoneda.map vY := by
    simp only [cw, vL, vY, pullback.lift_snd]
  -- the absolute-product scheme pullback `W1` and its map to `Y`
  let fW : pullback (Limits.prod.lift u e) (Limits.prod.lift p g) ⟶ V := pullback.fst _ _
  let sW : pullback (Limits.prod.lift u e) (Limits.prod.lift p g) ⟶ πb.U := pullback.snd _ _
  have hfWu : fW ≫ u = sW ≫ p := by
    simpa using congrArg (· ≫ Limits.prod.fst)
      (pullback.condition (f := Limits.prod.lift u e) (g := Limits.prod.lift p g))
  have hfWe : fW ≫ e = sW ≫ g := by
    simpa using congrArg (· ≫ Limits.prod.snd)
      (pullback.condition (f := Limits.prod.lift u e) (g := Limits.prod.lift p g))
  let lift1 : pullback (Limits.prod.lift u e) (Limits.prod.lift p g) ⟶ pullback u p :=
    pullback.lift fW sW hfWu
  let liftY : pullback (Limits.prod.lift u e) (Limits.prod.lift p g) ⟶
      pullback (pullback.snd u p ≫ g) e :=
    pullback.lift lift1 fW (by
      simp only [lift1, ← Category.assoc, pullback.lift_snd]
      exact hfWe.symm)
  have hliftY_wY : liftY ≫ wY = fW := by
    simp only [liftY, lift1, wY, ← Category.assoc, pullback.lift_fst]
  have hliftY_vY : liftY ≫ vY = fW := by
    simp only [liftY, vY, pullback.lift_snd]
  have htraj : liftY ≫ (pullback.fst (pullback.snd u p ≫ g) e ≫ pullback.snd u p) = sW := by
    simp only [liftY, lift1, ← Category.assoc, pullback.lift_fst, pullback.lift_snd]
  -- the chart map `cW : h_{W1} ⟶ DL`
  let cW : yoneda.obj (pullback (Limits.prod.lift u e) (Limits.prod.lift p g)) ⟶
      pullback (Limits.prod.lift wL vL) (Limits.diag (yoneda.obj V)) :=
    pullback.lift (yoneda.map liftY ≫ cw) (yoneda.map fW) (by
      apply Limits.prod.hom_ext <;>
        simp only [Category.assoc, Limits.prod.lift_fst, Limits.prod.lift_snd, hdiagfst,
          hdiagsnd, hwY, hvY, ← yoneda.map_comp, hliftY_wY,
          hliftY_vY, Category.comp_id])
  have hcW_dlF : cW ≫ dlF = yoneda.map liftY ≫ cw := pullback.lift_fst _ _ _
  have hcW_dlS : cW ≫ dlS = yoneda.map fW := pullback.lift_snd _ _ _
  -- `h_{W1}` is the presheaf pullback of `dlF` along `cw`, via the scheme pullback `W1`
  let sqW : IsPullback (yoneda.map fW) (yoneda.map sW)
      (yoneda.map (Limits.prod.lift u e)) (yoneda.map (Limits.prod.lift p g)) :=
    (IsPullback.of_hasPullback _ _).map yoneda
  let pF : pullback dlF cw ⟶ yoneda.obj (pullback (pullback.snd u p ≫ g) e) :=
    pullback.snd _ _
  let pS : pullback dlF cw ⟶
      pullback (Limits.prod.lift wL vL) (Limits.diag (yoneda.obj V)) := pullback.fst _ _
  have hpFcond : pF ≫ cw = pS ≫ dlF :=
    (pullback.condition (f := dlF) (g := cw)).symm
  have htraj1 : liftY ≫ pullback.fst (pullback.snd u p ≫ g) e ≫ pullback.fst u p = fW := by
    simp only [liftY, lift1]
    rw [← Category.assoc, pullback.lift_fst, pullback.lift_fst]
  have he1u : (pullback.fst (pullback.snd u p ≫ g) e ≫ pullback.snd u p) ≫ p = wY ≫ u := by
    simp only [wY, Category.assoc, ← pullback.condition]
  have he1e : (pullback.fst (pullback.snd u p ≫ g) e ≫ pullback.snd u p) ≫ g = vY ≫ e := by
    simp only [vY, Category.assoc]
    simp only [← pullback.condition]
  let iInv : pullback dlF cw ⟶
      yoneda.obj (pullback (Limits.prod.lift u e) (Limits.prod.lift p g)) :=
    sqW.lift (pS ≫ dlS)
      (pF ≫ yoneda.map (pullback.fst (pullback.snd u p ≫ g) e ≫ pullback.snd u p)) (by
        apply (cancel_mono (PreservesLimitPair.iso yoneda A.U T).hom).mp
        apply Limits.prod.hom_ext
        · simp only [Category.assoc, PreservesLimitPair.iso_hom, Limits.prodComparison_fst,
            Limits.prod.lift_fst, ← yoneda.map_comp]
          rw [← Category.assoc (pullback.fst (pullback.snd u p ≫ g) e) (pullback.snd u p) p,
            he1u, yoneda.map_comp, ← hwY, ← Category.assoc pF (cw ≫ wL) (yoneda.map u),
            ← Category.assoc pF cw wL, hpFcond, Category.assoc pS dlF wL, hdlw,
            Category.assoc]
        · simp only [Category.assoc, PreservesLimitPair.iso_hom, Limits.prodComparison_snd,
            Limits.prod.lift_snd, ← yoneda.map_comp]
          rw [← Category.assoc (pullback.fst (pullback.snd u p ≫ g) e) (pullback.snd u p) g,
            he1e, yoneda.map_comp, ← hvY, ← Category.assoc pF (cw ≫ vL) (yoneda.map e),
            ← Category.assoc pF cw vL, hpFcond, Category.assoc pS dlF vL, hdlv,
            Category.assoc])
  have hiInv_fst : iInv ≫ yoneda.map fW = pS ≫ dlS := sqW.lift_fst _ _ _
  have hiInv_snd : iInv ≫ yoneda.map sW =
      pF ≫ yoneda.map (pullback.fst (pullback.snd u p ≫ g) e ≫ pullback.snd u p) :=
    sqW.lift_snd _ _ _
  let iHom : yoneda.obj (pullback (Limits.prod.lift u e) (Limits.prod.lift p g)) ⟶
      pullback dlF cw :=
    pullback.lift cW (yoneda.map liftY) (by simp only [cW, dlF, pullback.lift_fst])
  have hiHom_fst : iHom ≫ pF = yoneda.map liftY := pullback.lift_snd _ _ _
  have hiHom_snd : iHom ≫ pS = cW := pullback.lift_fst _ _ _
  have hiInv_liftY : iInv ≫ yoneda.map liftY = pF := by
    have sqY : IsPullback (yoneda.map (pullback.fst (pullback.snd u p ≫ g) e))
        (yoneda.map (pullback.snd (pullback.snd u p ≫ g) e))
        (yoneda.map (pullback.snd u p ≫ g)) (yoneda.map e) :=
      (IsPullback.of_hasPullback _ _).map yoneda
    have sqY1 : IsPullback (yoneda.map (pullback.fst u p)) (yoneda.map (pullback.snd u p))
        (yoneda.map u) (yoneda.map p) :=
      (IsPullback.of_hasPullback _ _).map yoneda
    apply sqY.hom_ext
    · apply sqY1.hom_ext
      · simp only [Category.assoc, ← yoneda.map_comp, htraj1, hiInv_fst]
        show pS ≫ dlS = pF ≫ yoneda.map wY
        rw [← hwY, ← Category.assoc, hpFcond, Category.assoc, hdlw]
      · simp only [Category.assoc, ← yoneda.map_comp, htraj, hiInv_snd]
    · simp only [Category.assoc, ← yoneda.map_comp]
      show iInv ≫ yoneda.map (liftY ≫ vY) = pF ≫ yoneda.map vY
      rw [hliftY_vY, hiInv_fst, ← hvY, ← Category.assoc, hpFcond, Category.assoc, hdlv]
  let iIso : yoneda.obj (pullback (Limits.prod.lift u e) (Limits.prod.lift p g)) ≅
      pullback dlF cw :=
    ⟨iHom, iInv, by
      apply sqW.hom_ext <;>
        simp only [Category.assoc, iHom, iInv,
          reassoc_of% hiHom_fst, reassoc_of% hiHom_snd, hiInv_fst, hiInv_snd,
          hcW_dlS, ← yoneda.map_comp, htraj, Category.id_comp], by
      apply pullback.hom_ext
      · simp only [Category.assoc, iHom, pullback.lift_fst, Category.id_comp]
        apply pullback.hom_ext
        · rw [Category.assoc, hcW_dlF, ← Category.assoc, hiInv_liftY, hpFcond]
        · rw [Category.assoc, hcW_dlS, hiInv_fst]
      · simp only [Category.assoc, iHom, pullback.lift_snd, Category.id_comp]
        exact hiInv_liftY⟩
  have hTopDiag : IsPullback (yoneda.map liftY) cW cw dlF :=
    IsPullback.of_iso_pullback ⟨by simp only [cW, dlF, pullback.lift_fst]⟩
      (iIso.trans (IsPullback.of_hasPullback dlF cw).flip.isoPullback)
      (by
        rw [Iso.trans_hom, Category.assoc,
          (IsPullback.of_hasPullback dlF cw).flip.isoPullback_hom_fst]
        exact hiHom_fst)
      (by
        rw [Iso.trans_hom, Category.assoc,
          (IsPullback.of_hasPullback dlF cw).flip.isoPullback_hom_snd]
        exact hiHom_snd)
  have hcomp : IsPullback cW (yoneda.map liftY ≫
        yoneda.map (pullback.fst (pullback.snd u p ≫ g) e ≫ pullback.snd u p))
      (dlF ≫ rL) πb.a :=
    hTopDiag.flip.paste_vert hP
  have hcomp' : IsPullback cW (yoneda.map sW) (dlF ≫ rL) πb.a := by
    have htrajmap : yoneda.map liftY ≫
        yoneda.map (pullback.fst (pullback.snd u p ≫ g) e ≫ pullback.snd u p) =
        yoneda.map sW := by
      rw [← yoneda.map_comp, htraj]
    rwa [htrajmap] at hcomp
  have hcWEt : MorphismProperty.presheaf @Etale cW :=
    MorphismProperty.of_isPullback hcomp'.flip πb.isEtaleAtlas.etale
  have hcWSurj : MorphismProperty.presheaf @Surjective cW :=
    MorphismProperty.of_isPullback hcomp'.flip πb.isEtaleAtlas.surjective
  -- the final chart and its locally finite type composite
  let k : yoneda.obj (pullback (Limits.prod.lift u e) (Limits.prod.lift p g)) ⟶ R.isomSpace :=
    cW ≫ θDL
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Surjective.{u})
  have hkbase : k ≫ R.isomToBase = yoneda.map fW ≫ yoneda.map e := by
    have hstep : θDR ≫ R.isomToBase = drF ≫ wR ≫ yoneda.map e := by
      simp only [θDR]
      rw [Category.assoc, ← hPBcond, ← Category.assoc, hisoDRhom_pbF, Category.assoc]
    calc k ≫ R.isomToBase = cW ≫ dlS ≫ yoneda.map e := by
          simp only [k, θDL, Category.assoc, hstep, reassoc_of% hιDhom_drF, reassoc_of% hιw',
            reassoc_of% hdlw]
      _ = yoneda.map fW ≫ yoneda.map e := by
          rw [← Category.assoc, hcW_dlS]
  have hpre : yoneda.preimage (k ≫ R.isomToBase) = fW ≫ e := by
    apply CategoryTheory.Functor.map_injective yoneda
    rw [yoneda.map_preimage, hkbase, ← yoneda.map_comp]
  have : Smooth g := hgSmooth
  have hprodLFT : LocallyOfFiniteType (Limits.prod.lift p g) := by
    have : LocallyOfFiniteType (Limits.prod.lift p g ≫ Limits.prod.snd) := by
      rw [Limits.prod.lift_snd]
      infer_instance
    exact locallyOfFiniteType_of_comp (Limits.prod.lift p g) Limits.prod.snd
  have : LocallyOfFiniteType fW :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback
      (Limits.prod.lift u e) (Limits.prod.lift p g)).flip hprodLFT
  have : Etale e := heEt
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  refine ⟨⟨pullback (Limits.prod.lift u e) (Limits.prod.lift p g), k,
    ⟨MorphismProperty.comp_mem _ _ _ hcWEt hθDLEt,
      MorphismProperty.comp_mem _ _ _ hcWSurj hθDLSurj⟩⟩, ?_⟩
  rw [hpre]
  infer_instance

end HodgeAtoms.Stack
