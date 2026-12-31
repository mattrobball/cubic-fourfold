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
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.ordinary_input.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.derived_projection.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.slice_arrow.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.chart_modules.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.exact_pullback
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
attribute [local irreducible] modulePullback moduleDirectImage modulePullbackDirectImageAdjunction ringedToposTotalLeftPullback
attribute [local instance] CategoryTheory.uliftCategory
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem markedReindexedProjection {U P : Scheme.{0}} (i : U ⟶ P) [oi : IsClosedImmersion i]
    {X B Y Z : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (p : St X ⟶ St B) (A : RelativeDmCotangentPresentation p)
    (E : St Y ≌ St X) (E' : St Z ≌ St X) (h : St (schemeStack P) ⟶ St B)
    (l : St (schemeStack U) ⟶ St Y) (l' : St (schemeStack U) ⟶ St Z)
    (α : l ≫ E.hom ≅ l' ≫ E'.hom) (e : l ≫ E.hom ≫ p ≅ schemeStackMap i ≫ h)
    (e' : l' ≫ E'.hom ≫ p ≅ schemeStackMap i ≫ h)
    (he : Bicategory.whiskerRightIso α p ≪≫ ((α_ l' E'.hom p) ≪≫ e') = (α_ l E.hom p) ≪≫ e)
    (C : RelativeDmCotangentPresentation (X := Y) (S := B) (E.hom ≫ p))
    (C' : RelativeDmCotangentPresentation (X := Z) (S := B) (E'.hom ≫ p))

    (hl : IsRepresentableWith (HoldsViaSome @Etale) l)
    (hl' : IsRepresentableWith (HoldsViaSome @Etale) l')
    (hh : IsRepresentableWith (HoldsViaSome @Smooth) h) :
    let c : RelativeConeEmbeddingChart (E.hom ≫ p) := ⟨U,l,hl,P,h,hh,i,oi,e.symm⟩
    let c' : RelativeConeEmbeddingChart (E'.hom ≫ p) := ⟨U,l',hl',P,h,hh,i,oi,e'.symm⟩
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let R := structureSheafCommRing (St Y)
    let S := structureSheafCommRing (St Z)
    let V : AlgebraicSpaceEtaleObject (St Y) := ⟨AlgSpace.ofScheme.obj U,l,hl⟩
    let W : AlgebraicSpaceEtaleObject (St Z) := ⟨AlgSpace.ofScheme.obj U,l',hl'⟩
    letI : (etaleTopology (St Y)).HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
    letI : HasWeakSheafify (etaleTopology (St Y)) AddCommGrpCat.{1} := inferInstance
    letI : (etaleTopology (St Y)).WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
    letI : (etaleTopology (St Z)).HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
    letI : HasWeakSheafify (etaleTopology (St Z)) AddCommGrpCat.{1} := inferInstance
    letI : (etaleTopology (St Z)).WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
    letI : ((etaleTopology (St Y)).over V).HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
    letI : HasWeakSheafify ((etaleTopology (St Y)).over V) AddCommGrpCat.{1} := inferInstance
    letI : ((etaleTopology (St Y)).over V).WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
    letI : ((etaleTopology (St Z)).over W).HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
    letI : HasWeakSheafify ((etaleTopology (St Z)).over W) AddCommGrpCat.{1} := inferInstance
    letI : ((etaleTopology (St Z)).over W).WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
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
    letI : Abelian A₀ := inferInstance
    letI : HasDerivedCategory.{1} A₀ := inferInstance
    letI : Abelian B₀ := inferInstance
    letI : HasDerivedCategory.{1} B₀ := inferInstance
    letI : Abelian (SheafOfModules.{1} (ringCatSheaf R)) := inferInstance
    letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)) := inferInstance
    letI : Abelian (SheafOfModules.{1} (ringCatSheaf S)) := inferInstance
    letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf S)) := inferInstance
    let D := F.mapDerivedCategory (C₁ := SheafOfModules.{1} (ringCatSheaf R)) (C₂ := A₀)
    let D' := G.mapDerivedCategory (C₁ := SheafOfModules.{1} (ringCatSheaf S)) (C₂ := B₀)
    let r := E'.hom ≫ E.inv
    let η := (α_ l' E'.hom E.inv).symm ≪≫ Bicategory.whiskerRightIso α.symm E.inv ≪≫
      (α_ l E.hom E.inv) ≪≫ Bicategory.whiskerLeftIso l E.unit.symm ≪≫ (ρ_ l)
    let θ := (α_ E'.hom E.inv E.hom) ≪≫ Bicategory.whiskerLeftIso E'.hom E.counit ≪≫ (ρ_ E'.hom)
    let K := A.cotangentObject hX hB
    let T := (dmStackDerivedPullback E.hom hX hY).obj K
    let τ := (dmDerivedPullbackCompIso E.hom r hX hY hZ).inv.app K ≫
      (dmEtaleDerivedTwoMorphism hX hZ θ).hom.app K
    let z := (RelativeDmCotangentDescent hX hY hB hB p (E.hom ≫ p) E.hom (𝟙 (St B))
      (Bicategory.rightUnitor (E.hom ≫ p)).symm A C).val
    let z' := (RelativeDmCotangentDescent hX hZ hB hB p (E'.hom ≫ p) E'.hom (𝟙 (St B))
      (Bicategory.rightUnitor (E'.hom ≫ p)).symm A C').val
    ∀ (M : A₀) (M' : B₀)
      (fixes : (uliftModulePresheaf.{1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U (L.obj M)) → Prop)
      (fixes' : (uliftModulePresheaf.{1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U (N.obj M')) → Prop)
      (x : D.obj (C.cotangentObject hY hB) ⟶ (singleFunctor A₀ (-1)).obj M)
      (y : D'.obj (C'.cotangentObject hZ hB) ⟶ (singleFunctor B₀ (-1)).obj M'),
    MarkedEtaleProjection hY hB C c M fixes x →
    MarkedEtaleProjection hZ hB C' c' M' fixes' y →
    let r₀ := E'.trans E.symm
    let v := inducedEtaleRingedToposMorphism r₀.hom hY hZ
    ∀ hr : IsRepresentableWith (HoldsViaSome @Etale) r₀.hom,
    let F₀ := etalePostcompFunctor (X := Y) (Y := Z) r₀.hom hr
    let J := etaleTopology Y.toSchPseudofunctor
    let I := etaleTopology Z.toSchPseudofunctor
    ∀ [F₀.IsContinuous I J] (σ : F₀.op ⋙ R.obj ≅ S.obj) (j : F₀.obj W ≅ V),
    let D₀ := Over.post (X := W) F₀ ⋙ Over.map j.hom
    ∀ [D₀.IsContinuous (I.over W) (J.over V)],
    let aslice : D₀.op ⋙ (R.over V).obj ≅ (S.over W).obj :=
      Functor.isoWhiskerLeft (Over.forget W).op σ
    let G₀ := SheafOfModules.pushforward.{1} (F := F₀) (R := ringCatSheaf R) (S := ringCatSheaf S)
      ⟨Functor.whiskerRight σ.inv (forget₂ CommRingCat RingCat.{1})⟩
    let P₀ := SheafOfModules.pushforward.{1} (F := D₀) (R := ringCatSheaf (R.over V))
      (S := ringCatSheaf (S.over W)) ⟨Functor.whiskerRight aslice.inv (forget₂ CommRingCat RingCat.{1})⟩
    ∀ [G₀.IsEquivalence] [P₀.IsEquivalence] (j₀ : G₀ ⋙ G ≅ F ⋙ P₀),
      (∀ M (V : Over W) m, (j₀.hom.app M).val.app (op V) m = m) →
      HEq j.hom.φ (𝟙 (AlgSpace.ofScheme.obj U)) →
      (∀ (T : Scheme.{0}ᵒᵖ) x (y : T.unop ⟶ U), HEq x y →
        HEq (j.hom.α T x).hom ((Pseudofunctor.StrongTrans.isoApp η ⟨T⟩).hom.toNatTrans.app
          (ULift.up (Discrete.mk y)))) →
    let U₀ := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{1})
    ∀ (ε : v.geometric.L ≅ F₀.sheafPushforwardContinuous (Type 1) I J)
      (γ : Sheaf.modulePullback.{1} R S v ≅ G₀)
      (p₀ : ∀ A, ((sectionPairFunctor r₀.hom hY hZ).obj (F₀.obj A)).obj.obj (op A)),
      (∀ A, etalePostcompSectionPairToHom hY hZ r₀.hom hr (p₀ A) = 𝟙 (F₀.obj A)) →
      (∀ (M : Sheaf J (Type 1)) (A : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
        (x : M.obj.obj (op (F₀.obj A))),
        (ε.inv.app M).hom.app (op A) x =
          ((v.geometric.adj.unit.app M).hom.app (op (F₀.obj A)) x).hom.app (op A) (p₀ A)) →
      (∀ (adj : Sheaf.modulePullback R S v ⊣ Sheaf.moduleDirectImage v),
        adj = Sheaf.modulePullbackDirectImageAdjunction R S v → ∀ M,
        HEq (U₀.map (adj.homEquiv M (G₀.obj M) (γ.hom.app M)) ≫
          (eqToIso (Sheaf.moduleDirectImage_comp_underlying v)).hom.app (G₀.obj M))
          (v.geometric.adj.homEquiv (U₀.obj M) _ (ε.hom.app (U₀.obj M)))) →
    (∀ W z, v.structureMap.hom.app W z =
      σ.hom.app W ((ε.hom.app ((sheafCompose J (forget CommRingCat.{1})).obj R)).hom.app W z)) →
    ∀ (p₁ : RingedToposMorphism R (R.over V)) (p₂ : RingedToposMorphism S (S.over W))
      (f : RingedToposMorphism (R.over V) (S.over W))
      (sq : RingedToposMorphism.Iso (v.comp p₂) (p₁.comp f)),
    letI : (modulePullback _ _ p₁).Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ p₁).choose
    letI : (modulePullback _ _ p₂).Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ p₂).choose
    letI : (modulePullback _ _ f).Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ f).choose
    letI : (modulePullback _ _ v).Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ v).choose
    ∀ (ρ : modulePullback.{1} R (R.over V) p₁ ≅ F) (ρ' : modulePullback.{1} S (S.over W) p₂ ≅ G)
      (β : modulePullback.{1} (R.over V) (S.over W) f ≅ P₀)
      (E₁ : ringedToposTotalLeftPullback.{1} R (R.over V) p₁ ≅ D) (E₁' : ringedToposTotalLeftPullback.{1} S (S.over W) p₂ ≅ D'),
    (∀ X, E₁.hom.app (Q.obj X) = (ringedToposPullbackCochainComparison.{1} R (R.over V) p₁).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex ρ.hom (.up ℤ)).app X) ≫
        (Functor.mapDerivedCategoryFactors (C₂ := A₀) F).inv.app X) →
    (∀ X, E₁'.hom.app (Q.obj X) = (ringedToposPullbackCochainComparison.{1} S (S.over W) p₂).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex ρ'.hom (.up ℤ)).app X) ≫
        (Functor.mapDerivedCategoryFactors (C₂ := B₀) G).inv.app X) →
    (∀ X, ((modulePullbackCompIso p₁ f).inv ≫ (modulePullbackTwoIso sq).inv ≫
      (modulePullbackCompIso v p₂).hom).app X ≫ ρ'.hom.app ((modulePullback.{1} R S v).obj X) ≫ G.map (γ.hom.app X) =
      β.hom.app ((modulePullback.{1} R (R.over V) p₁).obj X) ≫ P₀.map (ρ.hom.app X) ≫ j₀.inv.app X) →
    ∀ q : (modulePullback.{1} (R.over V) (S.over W) f).obj M ≅ M',
    (∀ (jS : sliceChartFunctor hZ W ⋙ D₀ ≅ sliceChartFunctor hY V)
        (d : L ≅ P₀ ⋙ N),
      (∀ M Q x, (d.hom.app M).val.app (op Q) x = M.val.map (jS.hom.app Q).op x) →
    let m := d.hom.app M ≫ N.map (β.inv.app M ≫ q.hom)
    (∀ a a', fixes a → fixes' a' →
      ∀ (O : U.Opens) (s : ((Scheme.Modules.pullback i).obj i.ker.sheaf).val.obj (op O)),
        ((moduleDirectImage (etaleZariskiRingedToposMorphism U)).map m).val.app
          (op (AsSmall.equiv.functor.obj O)) (a.hom.app (op O) (ULift.up s)) =
            a'.hom.app (op O) (ULift.up s))) →
    let τ₀ := (eqToIso (dmStackDerivedPullback_eq (X := Y) (X' := Z) r hY hZ)).inv.app T ≫ τ
    (ringedToposTotalLeftPullback.{1} (R.over V) (S.over W) f).map (D.map z ≫ x) ≫
      derivedSingleCochainComparison (modulePullback.{1} _ _ f) (ringedToposTotalLeftPullback.{1} _ _ f)
        (ringedToposPullbackCochainComparison _ _ f) (-1) M ≫ (singleFunctor B₀ (-1)).map q.hom =
      ((ringedToposTotalLeftPullback.{1} _ _ f).map (E₁.inv.app T) ≫
        (ringedToposDerivedPullbackSquareIso v f p₁ p₂ sq).hom.app T ≫
        (ringedToposTotalLeftPullback.{1} _ _ p₂).map τ₀ ≫ E₁'.hom.app _) ≫ D'.map z' ≫ y := by
  refine @fun M M' fixes fixes' x y hx hy hr _ σ j _ _ _ j₀ hj₀ hj hcell ε γ p₀ h₀ hε hγ hσ
    p₁ p₂ f sq ρ ρ' β E₁ E₂ h₁ h₂ hsq q hm => ?_
  let r₀ := E'.trans E.symm
  let η := (α_ l' E'.hom E.inv).symm ≪≫ Bicategory.whiskerRightIso α.symm E.inv ≪≫
    (α_ l E.hom E.inv) ≪≫ Bicategory.whiskerLeftIso l E.unit.symm ≪≫ (ρ_ l)
  simp only [Pseudofunctor.StrongTrans.isoApp_hom] at hcell
  have ha := markedSliceChartArrow hY hZ r₀.hom hr (AlgSpace.ofScheme.obj U) l l' hl hl' η j hj hcell
  refine Exists.elim ha fun jS hjS => ?_
  have hd := markedSliceChartModules hY hZ r₀.hom hr (AlgSpace.ofScheme.obj U) l l' hl hl' j jS
    (fun Q => (hjS Q).1) σ (markedEtaleRingInverse hY hZ r₀ hr p₀ h₀ ε hε σ hσ)
  refine Exists.elim hd fun d hd => ?_
  have : (modulePullback _ _ p₁).Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ p₁).choose
  have : (modulePullback _ _ p₂).Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ p₂).choose
  have : (modulePullback _ _ f).Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ f).choose
  have : (modulePullback _ _ (inducedEtaleRingedToposMorphism (E'.hom ≫ E.inv) hY hZ)).Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ (inducedEtaleRingedToposMorphism (E'.hom ≫ E.inv) hY hZ)).choose
  have delta := markedExactPullbackIso _ _ f _ β
  refine Exists.elim delta fun δ hδ => ?_
  have Delta := markedExactPullbackIso _ _ (inducedEtaleRingedToposMorphism r₀.hom hY hZ) _ γ
  refine Exists.elim Delta fun Δ hΔ => ?_
  exact markedDerivedProjectionTransport i hX hB hY hZ p A E E'.hom h l l' α e e' he C C' hl hl' hh
    M M' fixes fixes' x y hx hy p₁ p₂ f sq _ _ ρ ρ' β γ E₁ E₂ δ Δ d j₀.symm h₁ h₂ hδ hΔ hsq
    (markedOrdinaryChartInput hY hZ r₀ hr (AlgSpace.ofScheme.obj U) l l' hl hl' η σ j j₀ d jS hj₀ hd hjS
      ε γ p₀ h₀ hε hγ) q (hm jS d hd)

end HodgeAtoms.Stack
