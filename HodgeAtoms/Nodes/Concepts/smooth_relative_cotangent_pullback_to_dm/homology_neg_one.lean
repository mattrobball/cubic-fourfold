module

public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.levelwise_smooth
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.simplicial_smooth_cotangent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

attribute [local instance] cechSiteHasDerivedCategory

/-- When `h : B ⟶ schemeStack S₀` makes `B` smooth over the scheme `S₀` and `comm` admits a
smooth atlas lift, `smoothRelativeCotangentPullbackToDm` lies in `D^{≥ 0}`. -/
theorem smoothRelativeCotangentPullbackToDm_isGE_zero
    {X B : StackInGroupoids.{u}} {S₀ : Scheme.{u}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B (schemeStack S₀))
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S₀)) (hSm : IsSmoothOver ⟨B, h⟩)
    (pG : RelativeDmCotangentPresentation g)
    (aS : SmoothAtlas (schemeStack S₀).toSchPseudofunctor)
    (k : pG.base.U ⟶ aS.U)
    (comm : SchemeMap k ≫ aS.map ≅ pG.base.map ≫ h)
    (hlift : IsSmoothAtlasLift h aS pG.base k comm)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
    (smoothRelativeCotangentPullbackToDm g h hX hB hS pG aS k comm hlift).IsGE 0 := by
  have hSeq : hS = schemeStack_isAlgebraicStack S₀ := Subsingleton.elim _ _
  subst hSeq
  unfold smoothRelativeCotangentPullbackToDm cechDerivedPullbackToDm
  rw [smoothRelativeCotangentOnCech_eq]
  dsimp only [Functor.comp_obj]
  let D := smoothAtlasSplitPair h hB (schemeStack_isAlgebraicStack S₀) aS pG.base k comm
  let t := smoothAtlasCechMap h hB (schemeStack_isAlgebraicStack S₀) aS pG.base k comm
  obtain ⟨hAug, hΩt⟩ := simplicial_smooth_cotangent_comparison t
    (smoothAtlasCechMap_smooth h hB hSm aS pG.base k comm hlift)
  obtain ⟨_, hΩp₁⟩ := simplicial_smooth_cotangent_comparison D.p₁
    (smoothAtlasSplitPair_p1_smooth h hB (schemeStack_isAlgebraicStack S₀) aS pG.base k comm hlift)
  let d := presentationCechMap hX hB pG
  let φd := SimplicialSpaceEtaleSite.ringedToposMorphism d
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
  have hPB : ((Sheaf.ringedToposTotalLeftPullback _ _ φd).obj
      (DerivedCategory.Q.obj
        (cechCotangentCochainSplit t D.p₁ D.p₂ D.d D.hd₁ D.hd₂ D.ht))).IsGE 0 :=
    cechCotangentCochainSplit_pullback_isGE_zero_of_flat t D.p₁ D.p₂ D.d D.hd₁ D.hd₂ D.ht φd
      hAug hΩt hΩp₁
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) pG.source hX
  let _ := _root_.Child1 ε
  have := hPB
  exact isGE_unboundedTotalDirectImage_obj ε _ 0

/-- When `h : B ⟶ schemeStack S₀` makes `B` smooth over the scheme `S₀` and `comm` admits a
smooth atlas lift, the degree `-1` homology of `smoothRelativeCotangentPullbackToDm` vanishes. -/
theorem smoothRelativeCotangentPullbackToDm_homologyNegOne_isZero
    {X B : StackInGroupoids.{u}} {S₀ : Scheme.{u}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B (schemeStack S₀))
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S₀)) (hSm : IsSmoothOver ⟨B, h⟩)
    (pG : RelativeDmCotangentPresentation g)
    (aS : SmoothAtlas (schemeStack S₀).toSchPseudofunctor)
    (k : pG.base.U ⟶ aS.U)
    (comm : SchemeMap k ≫ aS.map ≅ pG.base.map ≫ h)
    (hlift : IsSmoothAtlasLift h aS pG.base k comm)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
    Limits.IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj
      (smoothRelativeCotangentPullbackToDm g h hX hB hS pG aS k comm hlift)) := by
  have := smoothRelativeCotangentPullbackToDm_isGE_zero g h hX hB hS hSm pG aS k comm hlift
  exact DerivedCategory.isZero_of_isGE _ 0 (-1) (by omega)

end HodgeAtoms.Stack
