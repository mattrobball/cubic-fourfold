module
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.mate_equation
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.cube_value.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.reindexed_projection.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.combined_mate.api
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.combined_mate.api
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
open CategoryTheory CategoryTheory.Sheaf Limits DerivedCategory MonoidalCategory MonoidalClosed
attribute [local instance] _root_.Child1
set_option quotPrecheck false
local notation "D[" F "]" => Functor.mapDerivedCategory F
local notation "H[" F "]" => Functor.mapDerivedCategoryCompHomologyFunctorIso F 1
local notation "P[" f "]" => modulePullback _ _ f
local notation "L[" f "]" => ringedToposTotalLeftPullback _ _ f
local notation "η[" f "]" => ringedToposPullbackCochainComparison _ _ f
local notation "m[" a "]" => NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)
local notation "S[" f "," b "," c "," d "," e "]" =>
  ringedToposDerivedPullbackSquareIso f b c d e

set_option cleanup.letToHave false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false in
theorem markedProjectedCubeValue {U P : Scheme.{0}} (i : U ⟶ P) [oi : AlgebraicGeometry.IsClosedImmersion i]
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

    {D₁ D₂ : Type 1} [SmallCategory D₁] [SmallCategory D₂]
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂}
    {q₁ : D₁} {q₂ : D₂}
    {T₁ : Sheaf K₁ CommRingCat.{1}} {T₂ : Sheaf K₂ CommRingCat.{1}}
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify K₁ AddCommGrpCat.{1}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [(K₁.over q₁).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify (K₁.over q₁) AddCommGrpCat.{1}] [(K₁.over q₁).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [((SheafOfModules.overFunctor.{1} (ringCatSheaf T₁) q₁)).Additive] [PreservesFiniteLimits ((SheafOfModules.overFunctor.{1} (ringCatSheaf T₁) q₁))]
    [PreservesFiniteColimits ((SheafOfModules.overFunctor.{1} (ringCatSheaf T₁) q₁))]
    [K₂.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify K₂ AddCommGrpCat.{1}] [K₂.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [(K₂.over q₂).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify (K₂.over q₂) AddCommGrpCat.{1}] [(K₂.over q₂).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [((SheafOfModules.overFunctor.{1} (ringCatSheaf T₂) q₂)).Additive] [PreservesFiniteLimits ((SheafOfModules.overFunctor.{1} (ringCatSheaf T₂) q₂))]
    [PreservesFiniteColimits ((SheafOfModules.overFunctor.{1} (ringCatSheaf T₂) q₂))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (T₁)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (T₂)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (T₁.over q₁)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (T₂.over q₂)))]
    [∀ A₁₀ : Over q₁, HasWeakSheafify ((K₁.over q₁).over A₁₀) (Type (1))]
    [∀ A₁₀ : Over q₁, ((K₁.over q₁).over A₁₀).WEqualsLocallyBijective (Type (1))]
    [∀ A₁₀ : Over q₂, HasWeakSheafify ((K₂.over q₂).over A₁₀) (Type (1))]
    [∀ A₁₀ : Over q₂, ((K₂.over q₂).over A₁₀).WEqualsLocallyBijective (Type (1))]
    (hh : IsRepresentableWith (HoldsViaSome @Smooth) h) :
    letI : Abelian (SheafOfModules.{1} (ringCatSheaf T₁)) := inferInstance
    letI : Abelian (SheafOfModules.{1} (ringCatSheaf T₂)) := inferInstance
    letI : Abelian (SheafOfModules.{1} (ringCatSheaf (T₁.over q₁))) := inferInstance
    letI : Abelian (SheafOfModules.{1} (ringCatSheaf (T₂.over q₂))) := inferInstance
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
    let r := (E'.trans E.symm).hom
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
      (β : modulePullback.{1} (R.over V) (S.over W) f ≅ P₀),
    (∀ X, ((modulePullbackCompIso p₁ f).inv ≫ (modulePullbackTwoIso sq).inv ≫
      (modulePullbackCompIso v p₂).hom).app X ≫ ρ'.hom.app ((modulePullback.{1} R S v).obj X) ≫ G.map (γ.hom.app X) =
      β.hom.app ((modulePullback.{1} R (R.over V) p₁).obj X) ≫ P₀.map (ρ.hom.app X) ≫ j₀.inv.app X) →
    let T₃ := (dmStackDerivedPullback E'.hom hX hZ).obj K
    let τ₃ := (eqToIso (dmStackDerivedPullback_eq (X := Y) (X' := Z) r hY hZ)).symm.app T ≪≫
      ((dmDerivedPullbackCompIso E.hom r hX hY hZ).symm ≪≫ (dmEtaleDerivedTwoMorphism hX hZ θ)).app K
    ∀ (v₁ : RingedToposMorphism R T₁) (v₂ : RingedToposMorphism S T₂)
    (φ : RingedToposMorphism T₁ T₂)
    (s : RingedToposMorphism.Iso (v.comp v₂) (v₁.comp φ))
    (l₁ : RingedToposMorphism T₁ (T₁.over q₁)) (l₂ : RingedToposMorphism T₂ (T₂.over q₂))
    (w : RingedToposMorphism (R.over V) (T₁.over q₁))
    (w' : RingedToposMorphism (S.over W) (T₂.over q₂))
    (g : RingedToposMorphism (T₁.over q₁) (T₂.over q₂))
    (c₁ : RingedToposMorphism.Iso (p₁.comp w) (v₁.comp l₁))
    (c₂ : RingedToposMorphism.Iso (p₂.comp w') (v₂.comp l₂))
    (iF : RingedToposMorphism.Iso (φ.comp l₂) (l₁.comp g))
    (esq : RingedToposMorphism.Iso (w.comp g) (f.comp w'))
    (cube : ∀ T, (L[g]).map ((S[p₁,l₁,v₁,w,c₁]).inv.app T) ≫
      (S[φ,g,l₁,l₂,iF]).hom.app ((L[v₁]).obj T) ≫ (L[l₂]).map ((S[v,φ,v₁,v₂,s]).hom.app T) =
      (S[w,w',f,g,esq]).inv.app ((L[p₁]).obj T) ≫ (L[w']).map ((S[v,f,p₁,p₂,sq]).hom.app T) ≫
      (S[p₂,l₂,v₂,w',c₂]).inv.app ((L[v]).obj T))
    (σ₁ : P[l₁] ≅ (SheafOfModules.overFunctor.{1} (ringCatSheaf T₁) q₁))
    (σ₂ : P[l₂] ≅ (SheafOfModules.overFunctor.{1} (ringCatSheaf T₂) q₂))
    (F₁ : D₂ ⥤ D₁) [F₁.IsContinuous K₂ K₁] [F₁.IsCocontinuous K₂ K₁]
    [(Over.post (X := q₂) F₁).IsEquivalence]
    [(Over.post (X := q₂) F₁).IsDenseSubsite (K₂.over q₂) (K₁.over (F₁.obj q₂))]
    (k : F₁.obj q₂ ≅ q₁) (a : F₁.op ⋙ T₁.obj ≅ T₂.obj),
    let A₁ := Over.post (X := q₂) F₁ ⋙ Over.map k.hom
    ∀ [A₁.IsContinuous (K₂.over q₂) (K₁.over q₁)],
    let a₀ : A₁.op ⋙ (T₁.over q₁).obj ≅ (T₂.over q₂).obj := Functor.isoWhiskerLeft (Over.forget q₂).op a
    let G₁ := SheafOfModules.pushforward.{1} (F := F₁) (R := ringCatSheaf T₁) (S := ringCatSheaf T₂)
      ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{1})⟩
    let B₁ := SheafOfModules.pushforward.{1} (F := A₁) (R := ringCatSheaf (T₁.over q₁))
      (S := ringCatSheaf (T₂.over q₂)) ⟨Functor.whiskerRight a₀.inv (forget₂ CommRingCat RingCat.{1})⟩
    ∀ [G₁.IsEquivalence] [B₁.IsEquivalence]
      (γ₁ : P[φ] ≅ G₁) (β₁ : P[g] ≅ B₁) (d : L[φ] ≅ D[G₁])
      (j₁ : G₁ ⋙ SheafOfModules.overFunctor (ringCatSheaf T₂) q₂ ≅ SheafOfModules.overFunctor (ringCatSheaf T₁) q₁ ⋙ B₁)
      (hj : ∀ M₁ (W₀ : Over q₂) m, (j₁.hom.app M₁).val.app (op W₀) m = m)
    (hj₀ : ∀ Z₁, ((modulePullbackCompIso l₁ g).inv ≫ (modulePullbackTwoIso iF).inv ≫
      (modulePullbackCompIso φ l₂).hom).app Z₁ ≫ σ₂.hom.app ((P[φ]).obj Z₁) ≫
      ((SheafOfModules.overFunctor.{1} (ringCatSheaf T₂) q₂)).map (γ₁.hom.app Z₁) =
      β₁.hom.app ((P[l₁]).obj Z₁) ≫ B₁.map (σ₁.hom.app Z₁) ≫ j₁.inv.app Z₁),
    letI : (P[l₁]).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ l₁).choose
    letI : (P[l₂]).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ l₂).choose
    letI : (P[φ]).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
    letI : (P[g]).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose
    letI := derived_monoidal_structure T₁
    letI := (derivedSheafMonoidalClosed T₁).some
    letI := derived_monoidal_structure T₂
    letI := (derivedSheafMonoidalClosed T₂).some
    letI := derived_monoidal_structure (T₁.over q₁)
    letI := (derivedSheafMonoidalClosed (T₁.over q₁)).some
    letI := derived_monoidal_structure (T₂.over q₂)
    letI := (derivedSheafMonoidalClosed (T₂.over q₂)).some
    letI : (L[l₁]).Monoidal := (pullback_symmetric_monoidal _ _ l₁).toMonoidal
    letI : (L[l₂]).Monoidal := (pullback_symmetric_monoidal _ _ l₂).toMonoidal
    letI : (L[φ]).Monoidal := (pullback_symmetric_monoidal _ _ φ).toMonoidal
    letI : (L[g]).Monoidal := (pullback_symmetric_monoidal _ _ g).toMonoidal
    ∀ (_hd : ∀ Z₁, d.hom.app (Q.obj Z₁) = (η[φ]).app Z₁ ≫
        Q.map ((m[γ₁.hom]).app Z₁) ≫ (Functor.mapDerivedCategoryFactors G₁).inv.app Z₁)
      [(P[w]).Additive] [(P[w']).Additive] [(P[f]).Additive]
      [(P[f]).IsEquivalence]
      (M₁ : (SheafOfModules.{1} (ringCatSheaf (T₁.over q₁)))) (M₂ : (SheafOfModules.{1} (ringCatSheaf (T₂.over q₂)))) (t : B₁.obj M₁ ≅ M₂)
      (A₁₀ : (DerivedCategory ((SheafOfModules.{1} (ringCatSheaf (R)))))ᵒᵖ ⥤ DerivedCategory ((SheafOfModules.{1} (ringCatSheaf (T₁)))))
      (A₂₀ : (DerivedCategory ((SheafOfModules.{1} (ringCatSheaf (S)))))ᵒᵖ ⥤ DerivedCategory ((SheafOfModules.{1} (ringCatSheaf (T₂))))),
    let C₃ := derivedSheafMonoidalClosedData T₁
    let C₁ := derivedSheafMonoidalClosedData T₂
    let D₃ := (@MonoidalClosed.internalHom _ _ _ C₃).flip.obj (𝟙_ _)
    let D₁ := (@MonoidalClosed.internalHom _ _ _ C₁).flip.obj (𝟙_ _)
    let Z₁ := A₁₀.obj (op T)
    let Z₂ := A₂₀.obj (op T₃)
    let O := (moduleDirectImage w).obj M₁
    let O' := (moduleDirectImage w').obj M₂
    let z₀ := (homologyFunctor ((SheafOfModules.{1} (ringCatSheaf (T₁)))) 1).obj Z₁
    let z₁ := (homologyFunctor ((SheafOfModules.{1} (ringCatSheaf (T₂)))) 1).obj Z₂
    let ψ := (L[v₂]).map τ₃.inv ≫ (S[v,φ,v₁,v₂,s]).inv.app T
    ∀ (ha : A₁₀ = (L[v₁]).op ⋙ D₃) (ha' : A₂₀ = (L[v₂]).op ⋙ D₁)
      (ι : (D[G₁]).obj Z₁ ⟶ Z₂),
      ι ≫ (eqToIso ha').hom.app (op T₃) = d.inv.app Z₁ ≫ (L[φ]).map ((eqToIso ha).hom.app (op T)) ≫
        @monoidalInternalDualComparison _ _ _ _ _ _ C₃ C₁ (L[φ]) _ ((L[v₁]).obj T) ≫ D₁.map ψ.op →
    ∀ (b₁ : SheafOfModules.dual M₁ ⟶ ((SheafOfModules.overFunctor.{1} (ringCatSheaf T₁) q₁)).obj z₀)
      (b₂ : SheafOfModules.dual M₂ ⟶ ((SheafOfModules.overFunctor.{1} (ringCatSheaf T₂) q₂)).obj z₁),
    let M := O
    let M' := O'
    ∀ (fixes : (uliftModulePresheaf.{1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U (L.obj M)) → Prop)
      (fixes' : (uliftModulePresheaf.{1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U (N.obj M')) → Prop)
      (x : D.obj (C.cotangentObject hY hB) ⟶ (singleFunctor A₀ (-1)).obj M)
      (y : D'.obj (C'.cotangentObject hZ hB) ⟶ (singleFunctor B₀ (-1)).obj M'),
    MarkedEtaleProjection hY hB C c M fixes x →
    MarkedEtaleProjection hZ hB C' c' M' fixes' y →
    MarkedSectionAfterDescent V q₁ R T₁ v₁ p₁ l₁ w c₁ ρ σ₁ T z M₁ A₁₀ ha b₁ x →
    MarkedSectionAfterDescent W q₂ S T₂ v₂ p₂ l₂ w' c₂ ρ' σ₂ T₃ z' M₂ A₂₀ ha' b₂ y →
    (∀ q : (P[f]).obj O ≅ O',
        MarkedChartMateEquation w w' f g esq M₁ M₂ (β₁.app M₁ ≪≫ t) q →
    MarkedChartIdealComparison i hY hZ l l' hl hl' D₀ aslice M M'
      (markedChartComparisonMap β q) fixes fixes') →
    letI : (P[g]).Monoidal := modulePullbackMonoidal _ _ g
    let t₀ := (H[G₁]).inv.app Z₁ ≫ (homologyFunctor (SheafOfModules.{1} (ringCatSheaf T₂)) 1).map ι
    let m := monoidalInternalDualComparison (P[g]) M₁ ≫ (pre (β₁.app M₁ ≪≫ t).inv).app (𝟙_ _)
    ∀ (W₀ : Over q₂) (ξ : (SheafOfModules.dual M₁).val.obj (op (A₁.obj W₀))),
      t₀.val.app (op W₀.left) (b₁.val.app (op (A₁.obj W₀)) ξ) =
        b₂.val.app (op W₀) ((β₁.inv.app (SheafOfModules.dual M₁) ≫ m).val.app (op W₀) ξ) := by

  refine @fun hr _ σ j _ _ _ j₀ hj₀ hj hcell ε γ p₀ h₀ hε hγ hσ
    p₁ p₂ f sq ρ ρ' β hsq v₁ v₂ φ s l₁ l₂ w w' g c₁ c₂ iF esq cube σ₁ σ₂ F₁ _ _ _ _ k a _ _ _
    γ₁ β₁ d j₁ hj₁ hiF hd _ _ _ _ M₁ M₂ t A₁₀ A₂₀ ha ha' ι hι b₁ b₂ fixes fixes' x y hx hy hb hb' hm => ?_
  let R := structureSheafCommRing (St Y)
  let S := structureSheafCommRing (St Z)
  let V : AlgebraicSpaceEtaleObject (St Y) := ⟨AlgSpace.ofScheme.obj U,l,hl⟩
  let W : AlgebraicSpaceEtaleObject (St Z) := ⟨AlgSpace.ofScheme.obj U,l',hl'⟩
  let : (etaleTopology (St Y)).HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
  let : HasWeakSheafify (etaleTopology (St Y)) AddCommGrpCat.{1} := inferInstance
  let : (etaleTopology (St Y)).WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
  let : (etaleTopology (St Z)).HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
  let : HasWeakSheafify (etaleTopology (St Z)) AddCommGrpCat.{1} := inferInstance
  let : (etaleTopology (St Z)).WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
  let : ((etaleTopology (St Y)).over V).HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
  let : HasWeakSheafify ((etaleTopology (St Y)).over V) AddCommGrpCat.{1} := inferInstance
  let : ((etaleTopology (St Y)).over V).WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
  let : ((etaleTopology (St Z)).over W).HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
  let : HasWeakSheafify ((etaleTopology (St Z)).over W) AddCommGrpCat.{1} := inferInstance
  let : ((etaleTopology (St Z)).over W).WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
  let A₀ := SheafOfModules.{1} (ringCatSheaf (R.over V))
  let B₀ := SheafOfModules.{1} (ringCatSheaf (S.over W))
  let F := SheafOfModules.overFunctor.{1} (ringCatSheaf R) V
  let G := SheafOfModules.overFunctor.{1} (ringCatSheaf S) W
  let := (sliceModuleRestriction_exact (ringCatSheaf R) V).1.1
  let := (sliceModuleRestriction_exact (ringCatSheaf R) V).1.2
  let : F.Additive := ⟨by intros; rfl⟩
  let := (sliceModuleRestriction_exact (ringCatSheaf S) W).1.1
  let := (sliceModuleRestriction_exact (ringCatSheaf S) W).1.2
  let : G.Additive := ⟨by intros; rfl⟩
  let : Abelian A₀ := inferInstance
  let : HasDerivedCategory.{1} A₀ := inferInstance
  let : Abelian B₀ := inferInstance
  let : HasDerivedCategory.{1} B₀ := inferInstance
  let : Abelian (SheafOfModules.{1} (ringCatSheaf R)) := inferInstance
  let : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)) := inferInstance
  let : Abelian (SheafOfModules.{1} (ringCatSheaf S)) := inferInstance
  let : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf S)) := inferInstance
  let r := (E'.trans E.symm).hom
  let θ := (α_ E'.hom E.inv E.hom) ≪≫ Bicategory.whiskerLeftIso E'.hom E.counit ≪≫ (ρ_ E'.hom)
  let K := A.cotangentObject hX hB
  let T := (dmStackDerivedPullback E.hom hX hY).obj K
  let z := (RelativeDmCotangentDescent hX hY hB hB p (E.hom ≫ p) E.hom (𝟙 (St B))
      (Bicategory.rightUnitor (E.hom ≫ p)).symm A C).val
  let z' := (RelativeDmCotangentDescent hX hZ hB hB p (E'.hom ≫ p) E'.hom (𝟙 (St B))
      (Bicategory.rightUnitor (E'.hom ≫ p)).symm A C').val
  let T₃ := (dmStackDerivedPullback E'.hom hX hZ).obj K
  let τ₃ := (eqToIso (dmStackDerivedPullback_eq (X := Y) (X' := Z) r hY hZ)).symm.app T ≪≫
    ((dmDerivedPullbackCompIso E.hom r hX hY hZ).symm ≪≫ (dmEtaleDerivedTwoMorphism hX hZ θ)).app K
  refine markedCubeSectionValue (U := V)
      (U' := W) (V := q₁) (V' := q₂)
      (R := R) (R' := S) (T := T₁) (T' := T₂)
      v₁ v₂ (inducedEtaleRingedToposMorphism (E'.trans E.symm).hom hY hZ) φ s p₁ p₂ l₁ l₂ w w' f g c₁ c₂ sq iF esq cube ρ ρ' σ₁ σ₂ T T₃ τ₃ F₁ k a
      γ₁ β₁ d j₁ hj₁ hiF hd M₁ M₂ t A₁₀ A₂₀ ha ha' ι hι b₁ b₂ (X₀ := C.cotangentObject hY hB) (Y₀ := C'.cotangentObject hZ hB) z z' x y hb hb' ?_
  refine @fun E₁ E₂ h₁ h₂ q hq => ?_
  have hq₀ := hm q ((markedChartMateEquation_iff ..).mpr hq)
  rw [markedChartComparisonMap_eq] at hq₀
  exact markedReindexedProjection i hX hB hY hZ p A E E' h l l' α e e' he C C' hl hl' hh
    _ _ fixes fixes' x y hx hy hr σ j j₀ hj₀ hj hcell ε γ p₀ h₀ hε hγ hσ p₁ p₂ f sq ρ ρ' β
    E₁ E₂ h₁ h₂ hsq q hq₀
end HodgeAtoms.Stack
