module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.normalized_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.normalized_sections.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartSmoothEnd
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartSmoothEnd
public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option backward.isDefEq.respectTransparency false in
/-- A smooth endpoint can be transported along a coefficient isomorphism. -/
theorem chartNormalized_smooth {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}} {S₀ : Sheaf K CommRingCat.{u}}
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf S₀))]
    (g : Sheaf.RingedToposMorphism R S₀)
    (L : DerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R)))
    (G : SheafOfModules.{u} (ringCatSheaf S₀)) :
    let H := DerivedCategory.homologyFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0
    let F := Sheaf.modulePullback R S₀ g
    let D := Sheaf.ringedToposTotalLeftPullback R S₀ g
    let S := DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf S₀)) 0
    ∀ (m : F.obj (H.obj L) ⟶ G) (e : D.obj L ≅ S.obj G)
      {G' : SheafOfModules.{u} (ringCatSheaf S₀)} (y : G ≅ G'),
      isChartSmoothEnd g L G m e → isChartSmoothEnd g L G' (m ≫ y.hom) (e ≪≫ S.mapIso y) := by
  intro H F D S m e G' y h
  obtain ⟨d, hd, he⟩ := h
  refine ⟨d, hd, ?_⟩
  simp only [Iso.trans_hom, Functor.mapIso_hom, he, Functor.map_comp, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transport the conormal endpoint by an isomorphism preserving the
realization of the pulled-back ideal. -/
theorem chartNormalized_closed {U P : Scheme.{u}} (i : U ⟶ P)
    [loc : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))]
    (I : RelativeDmCotangentPresentation (schemeStackMap i))
    (M : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (realization : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let D := SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))
    let τ := DerivedCategory.TStructure.t (C := D)
    ∀ (comparison : ((τ.truncGE (-1)).obj
        (@RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I loc) ≅
      ((DerivedCategory.singleFunctor D 0).obj M)⟦(1 : ℤ)⟧)),
      ∀ {M' : D} (x : M ≅ M')
        (r' : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M'),
        isChartConormalEnd i I M realization comparison →
        (∀ (V : U.Opens) (z : ((Scheme.Modules.pullback i).obj i.ker.sheaf).val.obj (op V)),
          (((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism U)).map x.hom).val.app
            (op (AsSmall.equiv.functor.obj V))).hom (realization.hom.app (op V) (ULift.up z)) =
            r'.hom.app (op V) (ULift.up z)) →
        isChartConormalEnd i I M' r' (comparison ≪≫
          (shiftFunctor _ (1 : ℤ)).mapIso ((DerivedCategory.singleFunctor D 0).mapIso x)) := by
  intro hP hU D τ comparison M' x r' hc hx
  obtain ⟨rP,k,m,c,e,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    (isChartConormalEnd_iff i I M realization comparison).mp hc
  apply (isChartConormalEnd_iff i I M' r' _).mpr
  refine ⟨rP,k,m,c ≪≫ x,e,h₁,h₂,h₃,?_,h₅,?_⟩
  · rw [Iso.trans_hom, ← Category.assoc]
    exact chartNormalized_pullback i i.ker.sheaf _ M rP realization _ M' r' x.hom h₄ hx
  · simp only [Iso.trans_hom, Functor.mapIso_hom, h₆, Functor.map_comp, Category.assoc]
    rfl

end HodgeAtoms.Stack
