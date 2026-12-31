module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.induced_quotient_scalar_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cone_scheme_map_id
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.shrink_homs_total_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy_public.IsDualLinearFormsMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.monoidal_stack_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
public import TauCeti.CategoryTheory.Sites.Continuous
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre

@[expose] public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack

local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)
local notation "DualTotal" W:arg => Total (FiniteLocallyFreeSheaf.dual W)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
local notation "Act" m:arg v:arg c:arg => Limits.prod.lift v c ≫ m
set_option quotPrecheck false in
local notation "RelativeLine" X:arg => Over.mk (𝔸(PUnit.{1}; X) ↘ X)
local notation "GradedChart" j:arg =>
  Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered (Scheme.Hom.ker j))
local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))


set_option quotPrecheck false in
local notation "DerivedInstance" R:arg =>
  MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso (SheafOfModules.{1} R) (ComplexShape.up ℤ))
    (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} R)))


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The geometric and quotient data characterizing one smooth ambient-cone
comparison for a specified étale chart morphism over an arbitrary base
scheme `B` (not necessarily `Spec ℂ`).

The cotangent presentations give finite locally free tangent bundles. The
conormal differentials commute with the comparison maps and determine the
tangent actions and the two quotient complexes. The tangent actions are the
arbitrary-base actions of `tangentActionOnNormalCone` (with translation
`j(a(v,c)) = δ(v) + j(c)`, the scaling identity, and compatibilities over the
same arbitrary `B`), generalizing Behrend–Fantechi, Section 3,
Proposition 3.1. The
factorization subpseudofunctors use `NormalConeFactors`; restriction of their
objects is provided by `NormalConeFactors_pullback`.  The final equalities
identify `source` and `target` with the resulting quotient pseudofunctors,
and `quotientMap` with the induced strong transformation. The presentation
records the dualized chain map and the canonical quotient inclusions used
there. -/
structure SmoothAmbientConeComparisonWitness
    {B : Scheme.{0}}
    (S : StackOver B) (hS : IsAlgebraicStack S.X)
    (P P' U U' : Over B)
    [LocallyOfFiniteType P.hom] [LocallyOfFiniteType P'.hom]
    [LocallyOfFiniteType U.hom] [LocallyOfFiniteType U'.hom]
    (p : (schemeStack P.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (p' : (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp' : IsRepresentableWith (HoldsViaSome @Smooth) p')
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q : P' ⟶ P)
    [IsClosedImmersion i.left] [IsClosedImmersion i'.left] [Etale h.left] [Smooth q.left]
    (overS :
      (show (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (schemeStackMap q.left).vcomp p) ≅ p')
    (sq : i' ≫ q = h ≫ i) (a : SmoothAtlas S.X.toSchPseudofunctor)
    (source target : LocallyDiscrete (Over U'.left)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (quotientMap : source ⟶ target)
    (presentation : SmoothAmbientConeQuotientPresentation U'.left source target) : Prop where
  /-- The quotient map is an equivalence on every object of the fppf slice. -/
  fibrewise : ∀ X, (quotientMap.app X).toFunctor.IsEquivalence
  conditions :
    let RP := ringCatSheaf (SmallRing P.left)
    let RP' := ringCatSheaf (SmallRing P'.left)
    letI := derivedSheafLocallySmall.{1} RP
    letI := derivedSheafLocallySmall.{1} RP'
    letI locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) := DerivedInstance RP
    letI locP' : HasDerivedCategory.{1} (SheafOfModules.{1} RP') := DerivedInstance RP'
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P.left)
    let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'.left)
    let hArtinP := algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P.left)
    let qStack := schemeStackMap q.left
    ∃ (atlasP : SmoothAtlas (schemeStack P.left).toSchPseudofunctor)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) qStack),
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas
      (X := schemeStack P.left) (S := S.X) (f := p) hP hS a
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas
      (X := schemeStack P'.left) (S := S.X) (f := p') hP' hS a
    let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas
      (X := schemeStack P'.left) (S := schemeStack P.left) (f := qStack) hP' hArtinP atlasP
    let L := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P.left) S.X
      p hP hS A locP
    let L' := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P'.left) S.X
      p' hP' hS A' locP'
    let Lq := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P'.left) (schemeStack P.left)
      qStack hP' hArtinP AQ locP'
    ∃ (Ω : P.left.Modules) (Ω' : P'.left.Modules) (Ωq : P'.left.Modules)
      (_ : Scheme.Modules.isFiniteLocallyFree P.left Ω)
      (_ : Scheme.Modules.isFiniteLocallyFree P'.left Ω')
      (_ : Scheme.Modules.isFiniteLocallyFree P'.left Ωq)
      (model : uliftModulePresheaf.{1} P.left.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf P.left ((DerivedCategory.homologyFunctor _ 0).obj L))
      (model' : uliftModulePresheaf.{1} P'.left.ringCatSheaf.obj Ω'.val ≅
        schemeEtaleZariskiModulePresheaf P'.left ((DerivedCategory.homologyFunctor _ 0).obj L'))
      (modelq : uliftModulePresheaf.{1} P'.left.ringCatSheaf.obj Ωq.val ≅
        schemeEtaleZariskiModulePresheaf P'.left ((DerivedCategory.homologyFunctor _ 0).obj Lq)),
    let idP' : (schemeStack P'.left).toSchPseudofunctor ⟶
        (schemeStack P'.left).toSchPseudofunctor := schemeStackMap (𝟙 P'.left)
    let idP'Iso : idP' ≅ 𝟙 (schemeStack P'.left).toSchPseudofunctor :=
      coneSchemeMapId P'.left
    -- Compare the ambient cotangent complexes over S, then change base to P.
    let μ := (@RelativeDmCotangentDescent (schemeStack P.left) S.X
      (schemeStack P'.left) S.X hP hP' hS hS p p'
      qStack (𝟙 S.X.toSchPseudofunctor) (overS ≪≫ (Bicategory.rightUnitor p').symm)
      A A' locP locP').val
    let μq := (@RelativeDmCotangentDescent (schemeStack P'.left) S.X
      (schemeStack P'.left) (schemeStack P.left) hP' hP' hS hArtinP p' qStack
      idP' p (whiskerRightIso idP'Iso p' ≪≫ (Bicategory.leftUnitor p') ≪≫ overS.symm)
      A' AQ locP' locP').val
    let Ωmap : (Scheme.Modules.pullback q.left).obj Ω ⟶ Ω' :=
      ((@flatSchemeDegreeZeroComparison P.left P'.left q.left inferInstance locP locP'
        L L' Ω Ω' model model').choose_spec.choose_spec μ).exists.choose
    let Ωmapq : (Scheme.Modules.pullback (𝟙 P'.left)).obj Ω' ⟶ Ωq :=
      ((@flatSchemeDegreeZeroComparison P'.left P'.left (𝟙 P'.left) inferInstance locP' locP'
        L' Lq Ω' Ωq model' modelq).choose_spec.choose_spec μq).exists.choose
    let Vq := (Scheme.Modules.pullback i'.left).obj Ωq
    let V := (Scheme.Modules.pullback i.left).obj Ω
    let V' := (Scheme.Modules.pullback i'.left).obj Ω'
    let C := (Over.mk i.left.normalConeToBase)
    let C' := (Over.mk i'.left.normalConeToBase)
    let D := (Over.pullback h.left).obj C
    let e := HodgeAtoms.normalConeAmbientGluingIso i.left
    let e' := HodgeAtoms.normalConeAmbientGluingIso i'.left
    ∃ (d : (Scheme.Hom.conormal i.left).obj ⟶ V) (d' : (Scheme.Hom.conormal i'.left).obj ⟶ V')
      (j : yoneda.obj C ⟶ LinearForms (Scheme.Hom.conormal i.left).obj (UnitModule U.left))
      (j' : yoneda.obj C' ⟶ LinearForms (Scheme.Hom.conormal i'.left).obj (UnitModule U'.left)),
      @IsSmoothChartConormalDifferential S.X hS P.left U.left p hP a locP i.left _ Ω model d ∧
      @IsSmoothChartConormalDifferential S.X hS P'.left U'.left p' hP' a locP' i'.left _ Ω' model' d' ∧
    ∃ (hV : Scheme.Modules.isFiniteLocallyFree U.left V)
      (hV' : Scheme.Modules.isFiniteLocallyFree U'.left V')
      (hVq : Scheme.Modules.isFiniteLocallyFree U'.left Vq),
    let W : FiniteLocallyFreeSheaf U.left := ⟨V, hV⟩
    let W' : FiniteLocallyFreeSheaf U'.left := ⟨V', hV'⟩
    let Wq : FiniteLocallyFreeSheaf U'.left := ⟨Vq, hVq⟩
    let hb := Scheme.Modules.pullback h.left
    let I : Scheme.Modules _ := (Scheme.Hom.conormal i.left).obj
    let I' : Scheme.Modules _ := (Scheme.Hom.conormal i'.left).obj
    let Ih := hb.obj I
    let Vh := hb.obj V
    let eq := congrArg Over.Hom.left sq
    let f : Ih ⟶ I' := conormalSquareMap eq
    let dq : Vh ⟶ V' :=
      (Scheme.Modules.pullbackComp h.left i.left).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr eq.symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp i'.left q.left).inv.app Ω ≫
        (Scheme.Modules.pullback i'.left).map Ωmap
    let rq : V' ⟶ Vq :=
      (Scheme.Modules.pullback i'.left).map
        ((Scheme.Modules.pullbackId P'.left).inv.app Ω' ≫ Ωmapq)
    let K := DualTotal Wq
    let E' := DualTotal W'
    let E := (Over.pullback h.left).obj (DualTotal W)
    let baseChange := Over.mapPullbackAdj h.left
    let pointD := fun (T : Over U'.left) => (baseChange.homEquiv T C).symm
    let pointE := fun (T : Over U'.left) => (baseChange.homEquiv T (DualTotal W)).symm
    let one := Over.mk (𝟙 U'.left)
    let pointToBase := fun (T : Over U'.left) => (Over.mkIdTerminal (X := U'.left)).from T
    let transport := fun (T : Over U'.left) (M : U.left.Modules)
        (x : (PB ((Over.map h.left).obj T)).obj M ⟶
          (PB ((Over.map h.left).obj T)).obj (UnitModule U.left)) =>
      (Scheme.Modules.pullbackComp T.hom h.left).hom.app M ≫ x ≫
        (Scheme.Modules.pullbackComp T.hom h.left).inv.app (UnitModule U.left) ≫
        (PB T).map (Scheme.Modules.pullbackObjUnitIso h.left).hom
    let eval := fun (T : Over U'.left) (b : T ⟶ D) =>
      transport T I (j.app (op ((Over.map h.left).obj T)) (pointD T b))
    let eval' := fun (T : Over U'.left) (c : T ⟶ C') =>
      show (PB T).obj (Scheme.Hom.conormal i'.left).obj ⟶ (PB T).obj (UnitModule U'.left) from
        j'.app (op T) c
    let tangent := fun (T : Over U'.left) (v : T ⟶ E) =>
      let T0 := (Over.map h.left).obj T
      transport T V (totalSpaceDualHomEquiv W T0 (pointE T v) ≫
        (Scheme.Modules.pullbackObjUnitIso T0.hom).inv)
    let tangent' := fun (T : Over U'.left) (v : T ⟶ E') =>
      totalSpaceDualHomEquiv W' T v ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv
    let relativeTangent := fun (T : Over U'.left) (v : T ⟶ K) =>
      totalSpaceDualHomEquiv Wq T v ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv
    let linear := fun (T : Over U'.left) (r : Γ(T.left, ⊤)) =>
      Scheme.Modules.globalSectionsSmul ((PB T).obj (UnitModule U'.left)) r
    let linePt := fun (T : Over U'.left) (r : Γ(T.left, ⊤)) =>
      (show T ⟶ RelativeLine U'.left from
        Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
          (AffineSpace.homOfVector_over _ _))
    ∃ (act : DualTotal W ⨯ C ⟶ C) (act' : E' ⨯ C' ⟶ C')
      (actD : E ⨯ D ⟶ D) (α : C' ⟶ D)
      (κ : K ⟶ E') (u : E' ⟶ E)
      (zeroE : one ⟶ E) (zeroD : one ⟶ D) (zeroC' : one ⟶ C')
      (scaleC' : RelativeLine U'.left ⨯ C' ⟶ C')
      (scaleD : RelativeLine U'.left ⨯ D ⟶ D),
      f ≫ d' = hb.map d ≫ dq ∧
      IsNormalConeTangentAction i.left e j W d act ∧
      IsNormalConeTangentAction i'.left e' j' W' d' act' ∧
      (∀ (O : P.left.affineOpens) (O' : P'.left.affineOpens)
        (le : O'.1 ≤ q.left ⁻¹ᵁ O.1),
        let φ := (q.left.app O.1 ≫ P'.left.presheaf.map (homOfLE le).op).hom
        ∃ hφ : i.left.ker.ideal O ≤ (i'.left.ker.ideal O').comap φ,
        ∀ (T : Scheme.{0}) (c : T ⟶ C'.left)
          (χ : T ⟶ Spec (CommRingCat.of (i'.left.ker.ideal O').AssociatedGraded)),
          c ≫ e'.hom.left ≫
            pullback.fst (GradedChart i'.left).toBase i'.left = χ ≫ (GradedChart i'.left).cover.f O' →
          c ≫ α.left ≫ pullback.fst C.hom h.left ≫
            e.hom.left ≫
            pullback.fst (GradedChart i.left).toBase i.left =
            χ ≫ Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map φ hφ)) ≫
              (GradedChart i.left).cover.f O) ∧
      (∀ (T : Over U'.left) (v : T ⟶ E) (c : T ⟶ D),
        pointD T (Act actD v c) = Act act (pointE T v) (pointD T c)) ∧
      (∀ (T : Over U'.left) (v : T ⟶ E') (k : T ⟶ K) (c : T ⟶ C'),
        tangent T (v ≫ u) = (PB T).map dq ≫ tangent' T v ∧
        tangent' T (k ≫ κ) = (PB T).map rq ≫ relativeTangent T k ∧
        eval T (c ≫ α) = (PB T).map f ≫ eval' T c) ∧
      (∀ (T : Over U'.left) (v : T ⟶ E') (c : T ⟶ C'),
        Act act' v c ≫ α = Act actD (v ≫ u) (c ≫ α)) ∧
      Smooth u.left ∧ Surjective u.left ∧
      totalSpaceDualHomEquiv W ((Over.map h.left).obj one) (pointE one zeroE) = 0 ∧
      IsPullback κ (pointToBase K) u zeroE ∧
      Smooth α.left ∧ Surjective α.left ∧
      IsPullback
        (Act act' (Limits.prod.fst (X := K) (Y := C') ≫ κ) Limits.prod.snd)
        Limits.prod.snd α α ∧
      eval one zeroD = 0 ∧
      eval' one zeroC' = 0 ∧
      IsPullback (Act act' κ (pointToBase K ≫ zeroC')) (pointToBase K) α zeroD ∧
      (∀ (T : Over U'.left) (r : Γ(T.left, ⊤)) (c : T ⟶ C') (b : T ⟶ D),
        eval' T (Act scaleC' (linePt T r) c) =
          eval' T c ≫ linear T r ∧
        eval T (Act scaleD (linePt T r) b) =
          eval T b ≫ linear T r ∧
        Act scaleC' (linePt T r) c ≫ α = Act scaleD (linePt T r) (c ≫ α)) ∧
      (∀ (T : Over U'.left) (r : Γ(T.left, ⊤)) (k : T ⟶ K),
        let orbit := Act act' κ (pointToBase K ≫ zeroC')
        let kScaled := (totalSpaceDualHomEquiv Wq T).symm
          (totalSpaceDualHomEquiv Wq T k ≫
            Scheme.Modules.globalSectionsSmul (UnitModule T.left) r)
        kScaled ≫ orbit = Act scaleC' (linePt T r) (k ≫ orbit)) ∧
    let J := Scheme.fppfTopology.over U'.left
    let O := UnitModule U'.left
    ∃ (A' B' A B AK : Sheaf J AddCommGrpCat.{0})
      (eA' : A'.obj ⋙ forget AddCommGrpCat ≅ LinearForms V' O)
      (eB' : B'.obj ⋙ forget AddCommGrpCat ≅ LinearForms I' O)
      (eA : A.obj ⋙ forget AddCommGrpCat ≅ LinearForms Vh O)
      (eB : B.obj ⋙ forget AddCommGrpCat ≅ LinearForms Ih O)
      (eK : AK.obj ⋙ forget AddCommGrpCat ≅ LinearForms Vq O),
      LinearFormsModelAdditive eA' ∧ LinearFormsModelAdditive eB' ∧
      LinearFormsModelAdditive eA ∧ LinearFormsModelAdditive eB ∧
      LinearFormsModelAdditive eK ∧
    ∃ (δ' : A' ⟶ B') (δ : A ⟶ B) (φ₀ : A' ⟶ A) (φ₁ : B' ⟶ B) (ν : AK ⟶ A')
      (comm : δ' ≫ φ₁ = φ₀ ≫ δ) (zero : ν ≫ φ₀ = 0),
      (ShortComplex.mk ν φ₀ zero).ShortExact ∧
      IsDualLinearFormsMap dq eA' eA φ₀ ∧
      IsDualLinearFormsMap rq eK eA' ν ∧
      IsDualLinearFormsMap f eB' eB φ₁ ∧
      IsDualLinearFormsMap d' eA' eB' δ' ∧
      IsDualLinearFormsMap (hb.map d) eA eB δ ∧
      ∃ (sheafify : ∀ T : Over U'.left, HasWeakSheafify (J.over T) (Type 0))
        (locallyBijective : ∀ T : Over U'.left, (J.over T).WEqualsLocallyBijective (Type 0)),
      let jB' := fun (T : Over U'.left) (c : T ⟶ C') => eB'.inv.app (op T) (eval' T c)
      let jB := fun (T : Over U'.left) (b : T ⟶ D) => eB.inv.app (op T) (eval T b)
      let Q' := normalConeQuotientSubstack J A' B' δ' (yoneda.obj C') jB'
      let Q := normalConeQuotientSubstack J A B δ (yoneda.obj D) jB
      let incl' : Pseudofunctor.StrongTrans Q' (abelianQuotientStack J A' B' δ') :=
        let property := normalConeObjectProperty J A' B' δ' (yoneda.obj C') jB'
        letI : property.IsClosedUnderMapObj :=
          ⟨fun {X Y x} hx m =>
            (normalConeObjectProperty_prop J A' B' δ' (yoneda.obj C') jB' _ _).mpr
              (NormalConeFactors_pullback J A' B' δ' (yoneda.obj C') jB' m.as.unop x
                ((normalConeObjectProperty_prop J A' B' δ' (yoneda.obj C') jB' _ _).mp hx))⟩
        property.ι
      let incl : Pseudofunctor.StrongTrans Q (abelianQuotientStack J A B δ) :=
        let property := normalConeObjectProperty J A B δ (yoneda.obj D) jB
        letI : property.IsClosedUnderMapObj :=
          ⟨fun {X Y x} hx m =>
            (normalConeObjectProperty_prop J A B δ (yoneda.obj D) jB _ _).mpr
              (NormalConeFactors_pullback J A B δ (yoneda.obj D) jB m.as.unop x
                ((normalConeObjectProperty_prop J A B δ (yoneda.obj D) jB _ _).mp hx))⟩
        property.ι
      letI : ∀ T : Over U'.left, HasWeakSheafify (J.over T) (Type 0) := sheafify
      letI : ∀ T : Over U'.left, (J.over T).WEqualsLocallyBijective (Type 0) := locallyBijective
      ∃ (G : QuotientObject.MonoidalStackMorphism J A' B' A B δ' δ
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' δ'))
        (Classical.choose (abelianQuotientStack_picardStructure J A B δ))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' δ')))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B δ)))),
      let push := G.trans φ₀ φ₁ comm
      ∃ (es : source = Q') (et : target = Q),
        let F : Pseudofunctor.StrongTrans Q' Q :=
          eqToHom es.symm ≫ quotientMap ≫ eqToHom et
        presentation = {
          V' := V'
          I' := I'
          V := Vh
          I := Ih
          A' := A'
          B' := B'
          A := A
          B := B
          formsA' := eA'
          formsB' := eB'
          formsA := eA
          formsB := eB
          δ' := δ'
          δ := δ
          tangent := φ₀
          conormal := φ₁
          commutes := comm
          sourceCone := yoneda.obj C'
          sourceConeMap := jB'
          sourceIsConeQuotient := es
          targetCone := yoneda.obj D
          targetConeMap := jB
          targetIsConeQuotient := et
          sourceInclusion := eqToHom es ≫ incl'
          sourceInclusionIsCanonical := rfl
          targetInclusion := eqToHom et ≫ incl
          targetInclusionIsCanonical := rfl
          sheafify := sheafify
          locallyBijective := locallyBijective
        } ∧
        F.vcomp incl = incl'.vcomp push ∧ Q'.IsStack J ∧ Q.IsStack J ∧
        ∃ (small' : ∀ T, LocallySmall.{0} (Q'.obj T))
          (small : ∀ T, LocallySmall.{0} (Q.obj T)),
        letI : ∀ T, LocallySmall.{0} (Q'.obj T) := small'
        letI : ∀ T, LocallySmall.{0} (Q.obj T) := small
        let Q₀' : LocallyDiscrete (Over U'.left)ᵒᵖ ⥤ᵖ Cat.{0, 1} := Pseudofunctor.shrinkHoms Q'
        let Q₀ : LocallyDiscrete (Over U'.left)ᵒᵖ ⥤ᵖ Cat.{0, 1} := Pseudofunctor.shrinkHoms Q
        ∃ (hG' : ∀ T : (Over U'.left)ᵒᵖ, IsGroupoid (Q₀'.obj ⟨T⟩))
          (hG : ∀ T : (Over U'.left)ᵒᵖ, IsGroupoid (Q₀.obj ⟨T⟩))
          (hQ' : Q₀'.IsStack J) (hQ : Q₀.IsStack J),
        let Z' := StackOver.ofSlice Q₀' hG' hQ'
        let Z := StackOver.ofSlice Q₀ hG hQ
        let totalCompare' := sliceExtensionTotalComparison Q₀' ⋙ shrinkHomsTotalComparison Q'
        let totalCompare := sliceExtensionTotalComparison Q₀ ⋙ shrinkHomsTotalComparison Q
        let X := schemeStack U'.left
        let πX := HodgeAtoms.schemeStackMap (𝟙 U'.left)
        let point := fun {T Y : Scheme.{0}} (c : T ⟶ Y) =>
          (show (schemeStack Y).toSchPseudofunctor.obj ⟨op T⟩ from
            (⟨⟨c⟩⟩ : ULift.{1} (Discrete (T ⟶ Y))))
        let IsGradedScaling := fun (H : Over U'.left) (vertex : one ⟶ H)
            (scale : RelativeLine U'.left ⨯ H ⟶ H)
            (action : Cones.PointedContractingA1Action X (schemeStack H.left)
              (HodgeAtoms.schemeStackMap H.hom) πX) =>
          action.zeroSection = HodgeAtoms.schemeStackMap vertex.left ∧
          ∀ (T : Over U'.left) (r : Γ(T.left, ⊤)) (c : T ⟶ H),
            (action.m T.left r).obj (point c.left) = point (Act scale (linePt T r) c).left
        IsAlgebraicStack Z'.X ∧ IsAlgebraicStack Z.X ∧
        ∃ (action' : Cones.PointedContractingA1Action X Z'.X Z'.toBase πX)
          (action : Cones.PointedContractingA1Action X Z.X Z.toBase πX)
          (scaling' : Cones.PointedContractingA1Action X (schemeStack C'.left)
            (HodgeAtoms.schemeStackMap C'.hom) πX)
          (scaling : Cones.PointedContractingA1Action X (schemeStack D.left)
            (HodgeAtoms.schemeStackMap D.hom) πX)
          (atlas' : Cones.EquivariantMorphism scaling' action')
          (atlas : Cones.EquivariantMorphism scaling action)
          (G : Cones.EquivariantMorphism action' action),
        IsGradedScaling C' zeroC' scaleC' scaling' ∧
        IsGradedScaling D zeroD scaleD scaling ∧
        IsRepresentableWith (HoldsViaSome @Smooth) atlas'.φ ∧
        IsRepresentableWith (HoldsViaSome @Surjective) atlas'.φ ∧
        IsRepresentableWith (HoldsViaSome @Smooth) atlas.φ ∧
        IsRepresentableWith (HoldsViaSome @Surjective) atlas.φ ∧
        (∃ comparison :
          totalCompare' ⋙ Pseudofunctor.CoGrothendieck.map F ≅
            Pseudofunctor.CoGrothendieck.map G.φ ⋙ totalCompare,
          ∀ x, Functor.IsHomLift (Over.forget U'.left) (𝟙 x.base) (comparison.hom.app x).base) ∧
        (∀ T : Scheme.{0}, (G.φ.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
        @IsInducedQuotientScalarAction U'.left Q' small' A' B' δ' incl' V' I' eA' eB'
          sheafify locallyBijective hG' hQ' action' ∧
        @IsInducedQuotientScalarAction U'.left Q small A B δ incl Vh Ih eA eB
          sheafify locallyBijective hG hQ action ∧
        ∀ (T : Scheme.{0}) (g : T ⟶ U'.left),
          let T₀ := Over.mk g
          let fibre' := ShrinkHoms.functor (Q'.obj ⟨op T₀⟩) ⋙ inclFibre (F := Q₀') T g
          let fibre := ShrinkHoms.functor (Q.obj ⟨op T₀⟩) ⋙ inclFibre (F := Q₀) T g
          let inclₜ' := (incl'.app ⟨op T₀⟩).toFunctor
          let inclₜ := (incl.app ⟨op T₀⟩).toFunctor
          (∀ c : T₀ ⟶ C', ∃ z : Q'.obj ⟨op T₀⟩,
            Nonempty ((atlas'.φ.app ⟨op T⟩).toFunctor.obj (point c.left) ≅ fibre'.obj z) ∧
            Nonempty (QuotientObject.Trivialization J A' B' δ' T₀ (inclₜ'.obj z) (jB' T₀ c))) ∧
          (∀ c : T₀ ⟶ D, ∃ z : Q.obj ⟨op T₀⟩,
            Nonempty ((atlas.φ.app ⟨op T⟩).toFunctor.obj (point c.left) ≅ fibre.obj z) ∧
            Nonempty (QuotientObject.Trivialization J A B δ T₀ (inclₜ.obj z) (jB T₀ c)))



end HodgeAtoms.Stack
