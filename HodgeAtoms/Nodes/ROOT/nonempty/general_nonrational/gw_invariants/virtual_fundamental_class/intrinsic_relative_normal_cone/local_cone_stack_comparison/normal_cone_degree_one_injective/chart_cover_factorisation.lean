module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.AlgebraicGeometry.Cover.Open
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open MonoidalCategory HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Affine points of the cone factor through associated graded charts on a cover. -/
@[blueprint "chart_cover_factorisation"]
theorem chartCoverFactorisation
    {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    {T : Over U} (c₁ c₂ : T ⟶ (Over.mk i.normalConeToBase)) :
    ∃ (𝒰 : T.left.OpenCover.{u, u}), (∀ j, IsAffine (𝒰.X j)) ∧ ∀ j,
      ∃ (W : P.affineOpens)
        (χ₁ : 𝒰.X j ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded))
        (χ₂ : 𝒰.X j ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded)),
        (𝒰.f j ≫ c₁.left ≫ (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
            pullback.fst
              (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i =
          χ₁ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W) ∧
        (𝒰.f j ≫ c₂.left ≫ (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
            pullback.fst
              (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i =
          χ₂ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W) := by
  let D := Scheme.AffineZariskiSite.relativeGluingData
    (gradedStructureMap_coequifibered i.ker)
  let f : T.left ⟶ P := T.hom ≫ i
  let ambientCover := Scheme.AffineZariskiSite.directedCover P
  let sourceCover := ambientCover.pullback₁ f
  let sourceRefinement := Scheme.OpenCover.affineRefinement sourceCover
  let refinementMap := Scheme.OpenCover.fromAffineRefinement sourceCover
  let 𝒰 := sourceRefinement.openCover
  let e : (Over.mk i.normalConeToBase : Over U) ≅ Over.mk (pullback.snd D.toBase i) :=
    Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)
  have he : e.hom.left ≫ pullback.snd D.toBase i = i.normalConeToBase := Over.w e.hom
  have hc₁ : c₁.left ≫ i.normalConeToBase = T.hom := Over.w c₁
  have hc₂ : c₂.left ≫ i.normalConeToBase = T.hom := Over.w c₂
  refine ⟨𝒰, ?_, ?_⟩
  · intro j
    change IsAffine ((sourceCover.X j.1).affineCover.X j.2)
    infer_instance
  · intro j
    let a := refinementMap.s₀ j
    let W : P.affineOpens := a
    let q : 𝒰.X j ⟶ W.1 :=
      refinementMap.h₀ j ≫ ambientCover.pullbackHom f a
    have hpb : ambientCover.pullbackHom f a ≫ ambientCover.f a = sourceCover.f a ≫ f :=
      Scheme.Cover.pullbackHom_map (𝒰 := ambientCover) (f := f) a
    have href : refinementMap.h₀ j ≫ sourceCover.f a = 𝒰.f j := by
      exact refinementMap.w₀ j
    have hq : q ≫ W.1.ι = 𝒰.f j ≫ f := by
      calc
        q ≫ W.1.ι =
            refinementMap.h₀ j ≫
              (ambientCover.pullbackHom f a ≫ ambientCover.f a) := by
                simp [q, W, ambientCover]
        _ = refinementMap.h₀ j ≫ (sourceCover.f a ≫ f) := by rw [hpb]
        _ = 𝒰.f j ≫ f := by
              calc
                refinementMap.h₀ j ≫ sourceCover.f a ≫ f =
                    (refinementMap.h₀ j ≫ sourceCover.f a) ≫ f := by
                      rw [Category.assoc]
                _ = 𝒰.f j ≫ f := by rw [href]
    let s₁ : T.left ⟶ D.glued :=
      c₁.left ≫ e.hom.left ≫ pullback.fst D.toBase i
    let s₂ : T.left ⟶ D.glued :=
      c₂.left ≫ e.hom.left ≫ pullback.fst D.toBase i
    have hs₁ : s₁ ≫ D.toBase = f := by
      calc
        s₁ ≫ D.toBase =
            (c₁.left ≫ e.hom.left ≫ pullback.snd D.toBase i) ≫ i := by
              simp [s₁, Category.assoc, pullback.condition]
        _ = T.hom ≫ i := by simp only [he, hc₁]
        _ = f := rfl
    have hs₂ : s₂ ≫ D.toBase = f := by
      calc
        s₂ ≫ D.toBase =
            (c₂.left ≫ e.hom.left ≫ pullback.snd D.toBase i) ≫ i := by
              simp [s₂, Category.assoc, pullback.condition]
        _ = T.hom ≫ i := by simp only [he, hc₂]
        _ = f := rfl
    have hcomm₁ : q ≫ W.1.ι = (𝒰.f j ≫ s₁) ≫ D.toBase := by
      calc
        q ≫ W.1.ι = 𝒰.f j ≫ f := hq
        _ = 𝒰.f j ≫ (s₁ ≫ D.toBase) := by rw [hs₁]
        _ = (𝒰.f j ≫ s₁) ≫ D.toBase := by cat_disch
    have hcomm₂ : q ≫ W.1.ι = (𝒰.f j ≫ s₂) ≫ D.toBase := by
      calc
        q ≫ W.1.ι = 𝒰.f j ≫ f := hq
        _ = 𝒰.f j ≫ (s₂ ≫ D.toBase) := by rw [hs₂]
        _ = (𝒰.f j ≫ s₂) ≫ D.toBase := by cat_disch
    let hW := Scheme.AffineZariskiSite.isPullback_relativeGluingData_cover
      (gradedStructureMap_coequifibered i.ker) W
    let χ₁ : 𝒰.X j ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded) :=
      hW.lift q (𝒰.f j ≫ s₁) hcomm₁
    let χ₂ : 𝒰.X j ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded) :=
      hW.lift q (𝒰.f j ≫ s₂) hcomm₂
    refine ⟨W, χ₁, χ₂, ?_, ?_⟩
    · exact (hW.lift_snd q (𝒰.f j ≫ s₁) hcomm₁).symm
    · exact (hW.lift_snd q (𝒰.f j ≫ s₂) hcomm₂).symm

end HodgeAtoms.Stack
