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
/-- The marked étale projection comparison follows from the chart triangle
and preservation of the normalized native sections. -/
theorem markedChartProjectionTransport {U P : Scheme.{0}} (i : U ⟶ P) [oi : IsClosedImmersion i]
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
    ∀ (f : RingedToposMorphism (R.over V) (S.over W)) (P₀ : A₀ ⥤ B₀)
      [P₀.Additive] [PreservesFiniteLimits P₀] [PreservesFiniteColimits P₀]
      [(modulePullback.{1} (R.over V) (S.over W) f).Additive]
      (β : modulePullback.{1} (R.over V) (S.over W) f ≅ P₀) (δ : ringedToposTotalLeftPullback.{1} (R.over V) (S.over W) f ≅ P₀.mapDerivedCategory)
      (d : L ≅ P₀ ⋙ N) (q : (modulePullback.{1} (R.over V) (S.over W) f).obj M ≅ M')
      (b : (ringedToposTotalLeftPullback.{1} (R.over V) (S.over W) f).obj (D.obj T) ⟶ D'.obj (H.obj T)),
    let m := d.hom.app M ≫ N.map (β.inv.app M ≫ q.hom)
    (∀ a a', fixes a → fixes' a' →
      ∀ (O : U.Opens) (s : ((Scheme.Modules.pullback i).obj i.ker.sheaf).val.obj (op O)),
        ((moduleDirectImage (etaleZariskiRingedToposMorphism U)).map m).val.app
          (op (AsSmall.equiv.functor.obj O)) (a.hom.app (op O) (ULift.up s)) =
            a'.hom.app (op O) (ULift.up s)) →
    (∀ X, δ.hom.app (Q.obj X) = (ringedToposPullbackCochainComparison _ _ f).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex β.hom (.up ℤ)).app X) ≫
        P₀.mapDerivedCategoryFactors.inv.app X) →
    (∀ [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
      [N.Additive] [PreservesFiniteLimits N] [PreservesFiniteColimits N]
      (j : dmStackDerivedPullback l hY hU ≅ D ⋙ L.mapDerivedCategory)
      (j' : dmStackDerivedPullback l' hZ hU ≅ D' ⋙ N.mapDerivedCategory),
      normalChartDerivedPullbackComparison hY V j →
      normalChartDerivedPullbackComparison hZ W j' →
      ∃ t : L.mapDerivedCategory ≅ P₀.mapDerivedCategory ⋙ N.mapDerivedCategory,
        (∀ X, t.hom.app (Q.obj X) ≫ N.mapDerivedCategory.map (P₀.mapDerivedCategoryFactors.hom.app X) ≫
          N.mapDerivedCategoryFactors.hom.app ((P₀.mapHomologicalComplex (.up ℤ)).obj X) =
          L.mapDerivedCategoryFactors.hom.app X ≫ Q.map ((Functor.mapHomologicalComplexCompIso d.symm
            (ComplexShape.up ℤ)).inv.app X)) ∧
        j.hom.app T ≫ t.hom.app (D.obj T) ≫ N.mapDerivedCategory.map (δ.inv.app _ ≫ b) =
          (dmEtaleDerivedTwoMorphism hY hU η).inv.app T ≫
            (dmDerivedPullbackCompIso r l' hY hZ hU).hom.app T ≫ j'.hom.app (H.obj T)) →
    (ringedToposTotalLeftPullback.{1} (R.over V) (S.over W) f).map (D.map z ≫ x) ≫
      ringedToposSinglePullbackComparison f (-1) M ≫ (singleFunctor B₀ (-1)).map q.hom =
        (b ≫ D'.map τ) ≫ D'.map z' ≫ y := by
  refine @fun M M' fixes fixes' x y hx hy f P₀ _ _ _ _ β δ d q b hm hδ htri => ?_
  unfold MarkedEtaleProjection at hx hy
  obtain ⟨a,ha,lim,col,add,j,hj,closed,hc,hx⟩ := hx
  obtain ⟨a',ha',lim',col',add',j',hj',closed',hc',hy⟩ := hy
  obtain ⟨t,ht,heq⟩ := htri j j' hj hj'
  have hend := markedEndpointOfSections i hX hB hY hZ p A E.hom g' h l l' α e.symm.symm e'.symm.symm he C C'
    _ _ _ _ a a' closed closed' hc hc' _ (hm a a' ha ha')
  conv_rhs at hend =>
    arg 2
    arg 2
    rw [← Category.assoc]
  have hs := markedExactRingedSingle f P₀ β δ hδ (-1) M
  have ht₀ := markedChartSingle P₀ _ _ d t ht (-1) M
  have hN := normalChartSliceModules_isEquivalence_general hZ
    (⟨AlgSpace.ofScheme.obj U,l',hl'⟩ : AlgebraicSpaceEtaleObject (St Z))
  have hD := Stacks.Injectives.mapDerivedCategory_isEquivalence
    (normalChartSliceModules hZ (⟨AlgSpace.ofScheme.obj U,l',hl'⟩ : AlgebraicSpaceEtaleObject (St Z)))
  exact markedProjectionComparison (W := schemeStack U) hX hY hZ (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
    E g' l l' α (A.cotangentObject hX hB) (singleFunctor _ (-1)) (singleFunctor _ (-1))
    (singleFunctor _ (-1)) _ P₀ _ _ _ _ _ _ β δ d t _ _ _ _ _ j j' _ _ x y _ _ b q.hom _ ht₀ hs hx hy heq hend

end HodgeAtoms.Stack
