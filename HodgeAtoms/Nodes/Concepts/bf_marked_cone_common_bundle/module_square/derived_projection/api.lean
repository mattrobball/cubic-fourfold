module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_descent
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_cell
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.endpoint_square
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.conormal_ext.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.endpoint_sections.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.etale_projection.api
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.etale_projection.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.projection_comparison.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.chart_single.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.chart_projection.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.derived_chart.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

open CategoryTheory.Sheaf DerivedCategory
open TauCeti.AlgebraicGeometry.Spaces
attribute [local irreducible] modulePullback ringedToposTotalLeftPullback
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem markedDerivedProjectionTransport {U P : Scheme.{0}} (i : U ⟶ P) [oi : IsClosedImmersion i]
    {X B Y Z : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (p : St X ⟶ St B) (A : RelativeDmCotangentPresentation p)
    (E : St Y ≌ St X) (g' : St Z ⟶ St X) (h : St (schemeStack P) ⟶ St B)
    (l : St (schemeStack U) ⟶ St Y) (l' : St (schemeStack U) ⟶ St Z)
    (α : l ≫ E.hom ≅ l' ≫ g') (e : l ≫ E.hom ≫ p ≅ schemeStackMap i ≫ h)
    (e' : l' ≫ g' ≫ p ≅ schemeStackMap i ≫ h)
    (he : Bicategory.whiskerRightIso α p ≪≫ ((α_ l' g' p) ≪≫ e') = (α_ l E.hom p) ≪≫ e)
    (C : RelativeDmCotangentPresentation (X := Y) (S := B) (E.hom ≫ p))
    (C' : RelativeDmCotangentPresentation (X := Z) (S := B) (g' ≫ p))

    (hl : IsRepresentableWith (HoldsViaSome @Etale) l)
    (hl' : IsRepresentableWith (HoldsViaSome @Etale) l')
    (hh : IsRepresentableWith (HoldsViaSome @Smooth) h) :
    let c : RelativeConeEmbeddingChart (E.hom ≫ p) := ⟨U,l,hl,P,h,hh,i,oi,e.symm⟩
    let c' : RelativeConeEmbeddingChart (g' ≫ p) := ⟨U,l',hl',P,h,hh,i,oi,e'.symm⟩
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let R := structureSheafCommRing (St Y)
    let S := structureSheafCommRing (St Z)
    let V : AlgebraicSpaceEtaleObject (St Y) := ⟨AlgSpace.ofScheme.obj U,l,hl⟩
    let W : AlgebraicSpaceEtaleObject (St Z) := ⟨AlgSpace.ofScheme.obj U,l',hl'⟩
    let A₀ := SheafOfModules.{1} (ringCatSheaf (R.over V))
    let B₀ := SheafOfModules.{1} (ringCatSheaf (S.over W))
    let C₀ := SheafOfModules.{1} (ringCatSheaf (EtaleRing U))
    let F := SheafOfModules.overFunctor.{1} (ringCatSheaf R) V
    let G := SheafOfModules.overFunctor.{1} (ringCatSheaf S) W
    let L : A₀ ⥤ C₀ := normalChartSliceModules hY V
    let N : B₀ ⥤ C₀ := normalChartSliceModules hZ W
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) V).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) V).1.2
    letI : F.Additive := ⟨by intros; rfl⟩
    letI := (sliceModuleRestriction_exact (ringCatSheaf S) W).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf S) W).1.2
    letI : G.Additive := ⟨by intros; rfl⟩
    let D := F.mapDerivedCategory (C₁ := SheafOfModules.{1} (ringCatSheaf R)) (C₂ := A₀)
    let D' := G.mapDerivedCategory (C₁ := SheafOfModules.{1} (ringCatSheaf S)) (C₂ := B₀)
    let r := g' ≫ E.inv
    let η := (α_ l' g' E.inv).symm ≪≫ Bicategory.whiskerRightIso α.symm E.inv ≪≫
      (α_ l E.hom E.inv) ≪≫ Bicategory.whiskerLeftIso l E.unit.symm ≪≫ (ρ_ l)
    let θ := (α_ g' E.inv E.hom) ≪≫ Bicategory.whiskerLeftIso g' E.counit ≪≫ (ρ_ g')
    let H := dmStackDerivedPullback r hY hZ
    let K := A.cotangentObject hX hB
    let T := (dmStackDerivedPullback E.hom hX hY).obj K
    let τ := (dmDerivedPullbackCompIso E.hom r hX hY hZ).inv.app K ≫
      (dmEtaleDerivedTwoMorphism hX hZ θ).hom.app K
    let z := (RelativeDmCotangentDescent hX hY hB hB p (E.hom ≫ p) E.hom (𝟙 (St B))
      (Bicategory.rightUnitor (E.hom ≫ p)).symm A C).val
    let z' := (RelativeDmCotangentDescent hX hZ hB hB p (g' ≫ p) g' (𝟙 (St B))
      (Bicategory.rightUnitor (g' ≫ p)).symm A C').val
    ∀ (M : A₀) (M' : B₀)
      (fixes : (uliftModulePresheaf.{1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U (L.obj M)) → Prop)
      (fixes' : (uliftModulePresheaf.{1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U (N.obj M')) → Prop)
      (x : D.obj (C.cotangentObject hY hB) ⟶ (singleFunctor A₀ (-1)).obj M)
      (y : D'.obj (C'.cotangentObject hZ hB) ⟶ (singleFunctor B₀ (-1)).obj M'),
    MarkedEtaleProjection hY hB C c M fixes x →
    MarkedEtaleProjection hZ hB C' c' M' fixes' y →
    let v := inducedEtaleRingedToposMorphism r hY hZ
    let k := inducedEtaleRingedToposMorphism l hY hU
    let g := inducedEtaleRingedToposMorphism l' hZ hU
    let _o := inducedEtaleRingedToposMorphism (l' ≫ r) hY hU
    let a := etaleRingedToposTwoCellIso hY hU (f := l' ≫ r) (g := l) η
    let a' := etaleRingedToposCompositionIso r l' hY hZ hU
    ∀ (p₁ : RingedToposMorphism R (R.over V)) (p₂ : RingedToposMorphism S (S.over W))
      (f : RingedToposMorphism (R.over V) (S.over W))
      (sq : RingedToposMorphism.Iso (v.comp p₂) (p₁.comp f))
      (P₀ : A₀ ⥤ B₀) (G₀ : SheafOfModules.{1} (ringCatSheaf R) ⥤ SheafOfModules.{1} (ringCatSheaf S))
      [P₀.Additive] [PreservesFiniteLimits P₀] [PreservesFiniteColimits P₀]
      [G₀.Additive] [PreservesFiniteLimits G₀] [PreservesFiniteColimits G₀]
      [(modulePullback.{1} R (R.over V) p₁).Additive] [(modulePullback.{1} S (S.over W) p₂).Additive]
      [(modulePullback.{1} (R.over V) (S.over W) f).Additive] [(modulePullback.{1} R S v).Additive]
      (ρ : modulePullback.{1} R (R.over V) p₁ ≅ F) (ρ' : modulePullback.{1} S (S.over W) p₂ ≅ G)
      (β : modulePullback.{1} (R.over V) (S.over W) f ≅ P₀) (γ : modulePullback.{1} R S v ≅ G₀)
      (E₁ : ringedToposTotalLeftPullback.{1} R (R.over V) p₁ ≅ D) (E₁' : ringedToposTotalLeftPullback.{1} S (S.over W) p₂ ≅ D')
      (δ : ringedToposTotalLeftPullback.{1} (R.over V) (S.over W) f ≅ P₀.mapDerivedCategory)
      (Δ : ringedToposTotalLeftPullback.{1} R S v ≅ G₀.mapDerivedCategory)
      (d : L ≅ P₀ ⋙ N) (j₀ : F ⋙ P₀ ≅ G₀ ⋙ G),
    (∀ X, E₁.hom.app (Q.obj X) = (ringedToposPullbackCochainComparison.{1} R (R.over V) p₁).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex ρ.hom (.up ℤ)).app X) ≫
        (Functor.mapDerivedCategoryFactors (C₂ := A₀) F).inv.app X) →
    (∀ X, E₁'.hom.app (Q.obj X) = (ringedToposPullbackCochainComparison.{1} S (S.over W) p₂).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex ρ'.hom (.up ℤ)).app X) ≫
        (Functor.mapDerivedCategoryFactors (C₂ := B₀) G).inv.app X) →
    (∀ X, δ.hom.app (Q.obj X) = (ringedToposPullbackCochainComparison.{1} (R.over V) (S.over W) f).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex β.hom (.up ℤ)).app X) ≫
        (Functor.mapDerivedCategoryFactors P₀).inv.app X) →
    (∀ X, Δ.hom.app (Q.obj X) = (ringedToposPullbackCochainComparison.{1} R S v).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex γ.hom (.up ℤ)).app X) ≫
        (Functor.mapDerivedCategoryFactors G₀).inv.app X) →

    (∀ X, ((modulePullbackCompIso p₁ f).inv ≫ (modulePullbackTwoIso sq).inv ≫
      (modulePullbackCompIso v p₂).hom).app X ≫ ρ'.hom.app ((modulePullback.{1} R S v).obj X) ≫ G.map (γ.hom.app X) =
      β.hom.app ((modulePullback.{1} R (R.over V) p₁).obj X) ≫ P₀.map (ρ.hom.app X) ≫ j₀.hom.app X) →
    (∀ (b₀ : modulePullback.{1} R (EtaleRing U) k ≅ F ⋙ L) (b₁ : modulePullback.{1} S (EtaleRing U) g ≅ G ⋙ N),
      normalChartModulePullbackComparison hY V b₀ → normalChartModulePullbackComparison hZ W b₁ →
      ∀ X, b₀.hom.app X ≫ d.hom.app (F.obj X) ≫ N.map (j₀.hom.app X) =
        (modulePullbackTwoIso a).inv.app X ≫ (modulePullbackTwoIso a').hom.app X ≫
        (modulePullbackCompIso v g).hom.app X ≫ (modulePullback.{1} S (EtaleRing U) g).map (γ.hom.app X) ≫ b₁.hom.app (G₀.obj X)) →
    ∀ q : (modulePullback.{1} (R.over V) (S.over W) f).obj M ≅ M',
    let m := d.hom.app M ≫ N.map (β.inv.app M ≫ q.hom)
    (∀ a a', fixes a → fixes' a' →
      ∀ (O : U.Opens) (s : ((Scheme.Modules.pullback i).obj i.ker.sheaf).val.obj (op O)),
        ((moduleDirectImage (etaleZariskiRingedToposMorphism U)).map m).val.app
          (op (AsSmall.equiv.functor.obj O)) (a.hom.app (op O) (ULift.up s)) =
            a'.hom.app (op O) (ULift.up s)) →
    let τ₀ := (eqToIso (dmStackDerivedPullback_eq (X := Y) (X' := Z) r hY hZ)).inv.app T ≫ τ
    (ringedToposTotalLeftPullback.{1} (R.over V) (S.over W) f).map (D.map z ≫ x) ≫
      derivedSingleCochainComparison (modulePullback.{1} _ _ f) (ringedToposTotalLeftPullback.{1} _ _ f)
        (ringedToposPullbackCochainComparison _ _ f) (-1) M ≫ (singleFunctor B₀ (-1)).map q.hom =
      ((ringedToposTotalLeftPullback.{1} _ _ f).map (E₁.inv.app T) ≫
        (ringedToposDerivedPullbackSquareIso v f p₁ p₂ sq).hom.app T ≫
        (ringedToposTotalLeftPullback.{1} _ _ p₂).map τ₀ ≫ E₁'.hom.app _) ≫ D'.map z' ≫ y := by
  refine @fun M M' fixes fixes' x y hx hy p₁ p₂ f sq P₀ G₀ _ _ _ _ _ _ _ _ _ _
    ρ ρ' β γ E₁ E₂ δ Δ d₀ j₀ h₁ h₂ hδ hΔ hsq htri q hm => ?_
  let r := g' ≫ E.inv
  let η := (α_ l' g' E.inv).symm ≪≫ Bicategory.whiskerRightIso α.symm E.inv ≪≫
    (α_ l E.hom E.inv) ≪≫ Bicategory.whiskerLeftIso l E.unit.symm ≪≫ (ρ_ l)
  let T := (dmStackDerivedPullback E.hom hX hY).obj (A.cotangentObject hX hB)
  let v := inducedEtaleRingedToposMorphism r hY hZ
  let b := (ringedToposTotalLeftPullback _ _ f).map (E₁.inv.app T) ≫
    (ringedToposDerivedPullbackSquareIso v f p₁ p₂ sq).hom.app T ≫
    E₂.hom.app ((dmStackDerivedPullback r hY hZ).obj T)
  have step := markedChartProjectionTransport i hX hB hY hZ p A E g' h l l' α e e' he C C'
    hl hl' hh M M' fixes fixes' x y hx hy f P₀ β δ d₀ q b hm hδ (by
      intro _ _ _ _ _ _ j j' hj hj'
      exact markedDerivedChartRestriction hY hZ r l l' hl hl' η p₁ p₂ f sq P₀ G₀
        ρ ρ' β γ E₁ E₂ δ Δ d₀ j₀ h₁ h₂ hδ hΔ hsq htri T j j' hj hj')
  simp only [b, Category.assoc, NatTrans.naturality_assoc] at step ⊢
  erw [show (eqToIso (dmStackDerivedPullback_eq (X := Y) (X' := Z) r hY hZ)).inv.app T =
      𝟙 ((dmStackDerivedPullback r hY hZ).obj T) from rfl, Category.id_comp]
  exact step

end HodgeAtoms.Stack
