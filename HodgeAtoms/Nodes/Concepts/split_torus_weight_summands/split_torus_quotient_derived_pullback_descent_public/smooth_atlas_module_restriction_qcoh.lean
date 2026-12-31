module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothAtlasModuleRestriction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.Concepts.smooth_atlas_chart_postcomposition_cocontinuous
import StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsUnit
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SliceRestrictionColimits

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Restriction of a quasi-coherent module on the lisse-étale site to the
small étale site of a smooth Deligne–Mumford chart is quasi-coherent. -/
theorem smoothAtlasModuleRestriction_preserves_isQuasicoherent
    {X Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom X Z)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    (hM : (SheafOfModules.isQuasicoherent
      (chartStructureSheaf Z.toSchPseudofunctor @Smooth)) M) :
    (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
      ((smoothAtlasModuleRestriction q hq hX).choose.obj M) := by
  let J := etaleTopology X.toSchPseudofunctor
  let K := chartEtaleTopology Z.toSchPseudofunctor @Smooth
  let R := chartStructureSheaf Z.toSchPseudofunctor @Smooth
  let S := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  obtain ⟨c, hc, hobj, hmap, η, hη, hF, _⟩ :=
    (smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2
  have hpost : c = smoothAtlasChartPostcomp q (smoothStackEtaleChartComp q hq) := by
    refine CategoryTheory.Functor.ext hobj ?_
    intro U V f
    exact (conj_eqToHom_iff_heq _ _ (hobj U) (hobj V)).mpr (hmap U V f)
  have hco : c.IsCocontinuous J K := by
    rw [hpost]
    exact smoothAtlasChartPostcomp_isCocontinuous q _
  have hslice : ∀ U, (Over.post (X := U) c).IsContinuous (J.over U) (K.over (c.obj U)) :=
    Stacks.CategoryTheory.Functor.isContinuous_overPost J K c
  let φ : S ⟶ (c.sheafPushforwardContinuous RingCat.{u+1} J K).obj R :=
    (structureSheafComparison X).hom ≫ η
  have hφ : IsIso φ := by dsimp only [φ]; infer_instance
  have hφhom : IsIso φ.hom := (sheafToPresheaf J RingCat.{u+1}).map_isIso φ
  have hunit : (SheafOfModules.pushforward φ).obj (SheafOfModules.unit R) ≅
      SheafOfModules.unit S :=
    (SheafOfModules.fullyFaithfulForget S).preimageIso
      (@Stacks.PresheafOfModules.pushforwardUnitIso _ _ _ _ c R.obj S.obj φ.hom hφhom)
  rw [hF]
  have : M.IsQuasicoherent := hM
  refine SheafOfModules.isQuasicoherent_pushforward c φ hunit ?_
  intro U V f
  have hcomp : (Over.post (X := U) c ⋙ Over.map f).IsCocontinuous (J.over U) (K.over V) :=
    isCocontinuous_comp (G := Over.post (X := U) c) (G' := Over.map f)
      (J := J.over U) (K := K.over (c.obj U))
  exact Stacks.SheafOfModules.pushforward_preservesColimits
    (Over.post (X := U) c ⋙ Over.map f) _

end HodgeAtoms.Stack
