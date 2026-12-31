module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_sheaf

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w uI vI
section Square

variable {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (hf' : IsRepresentableWith (fun _ _ _ => True) f')
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (comm : h' ≫ f ≅ f' ≫ h)
    (a : SmoothAtlas S.toSchPseudofunctor) (a' : SmoothAtlas S'.toSchPseudofunctor)
    (b : a'.U ⟶ a.U)
    (e : HodgeAtoms.Stack.ofPresheafHom (yoneda.map b) ≫ a.map ≅ a'.map ≫ h)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
set_option quotPrecheck false in
local notation "F" => (relativeCechDiagramMap f a.map
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).2.2))
set_option quotPrecheck false in
local notation "F'" => (relativeCechDiagramMap f' a'.map
  (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2)
  (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).2.2))
local notation "ε" => relativeCotangentAugmentation hS f hf a hX
local notation "ε'" => relativeCotangentAugmentation hS' f' hf' a' hX'
local notation "η" => inducedEtaleRingedToposMorphism h' hX hX'

local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom
local notation "Aug" => relativeCechSourceAugmentation hS f hf a
local notation "Aug'" => relativeCechSourceAugmentation hS' f' hf' a'
local notation "ObjectAug" => relativeCechEtaleObjectAugmentation hS f hf a
local notation "ObjectAug'" => relativeCechEtaleObjectAugmentation hS' f' hf' a'

local notation "J" => etaleTopology X.toSchPseudofunctor
local notation "J'" => etaleTopology X'.toSchPseudofunctor
local notation "Etale" => AlgebraicSpaceEtaleObject X.toSchPseudofunctor
local notation "Etale'" => AlgebraicSpaceEtaleObject X'.toSchPseudofunctor

set_option quotPrecheck false in
local notation "pasteLiftComparison(" g ", " k ", " e ", " ψ ", " w ")" =>
  (e ≪≫ whiskerLeftIso (SpaceMap (g).hom) ψ ≪≫
    (associator (SpaceMap (g).hom) (SpaceMap (k).hom) w).symm ≪≫
    whiskerRightIso
      (show SpaceMap ((g).hom ≫ (k).hom) ≅ SpaceMap (g).hom ≫ SpaceMap (k).hom from
        Pseudofunctor.ofPresheafMapComp (g).hom (k).hom).symm w)

set_option quotPrecheck false in
local notation "SquareProjection" p:arg U:arg =>
  (show (SimplicialSpaceEtaleSite.pullbackObj p U).obj.left ⟶ (U).obj.left from
    ObjectProperty.homMk (pullback.snd ((p).app (U).obj.right).hom (U).obj.hom.hom))

section AugmentationComparison

set_option quotPrecheck false in
local notation "UnprimedDiagram" => strictifyRepresentedDiagram
    (relativeCechDiagram f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)

set_option quotPrecheck false in
local notation "PrimedDiagram" => strictifyRepresentedDiagram
    (relativeCechDiagram f' a'.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2)

set_option quotPrecheck false in
local notation "DegreeAugmentationPasting(" p ", " θ ", " i ", " j ", " ρ ")" =>
  (let g := (PrimedDiagram).map (ρ)
   let k := (UnprimedDiagram).map (ρ)
   let e₁ := whiskerRightIso (relativeCechSourceAugmentationNaturality hS' f' hf' a' (ρ)).symm h' ≪≫
     associator (SpaceMap g.hom) (Aug' j) h'
   (⟨g ≫ (p).app j, pasteLiftComparison(g, (p).app j, e₁, ((θ) j).symm, (Aug j))⟩ :
      Σ φ : (PrimedDiagram).obj i ⟶ (UnprimedDiagram).obj j,
        Aug' i ≫ h' ≅ SpaceMap φ.hom ≫ Aug j) =
    ⟨(p).app i ≫ k, pasteLiftComparison((p).app i, k, ((θ) i).symm,
      (relativeCechSourceAugmentationNaturality hS f hf a (ρ)).symm, (Aug j))⟩)

set_option quotPrecheck false in
local notation "TotalSite" => SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
    (relativeCechDiagram f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))

set_option quotPrecheck false in
local notation "PrimedTotalSite" => SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
    (relativeCechDiagram f' a'.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2))

set_option quotPrecheck false in
local notation "PrimedTotalTopology" => SimplicialSpaceEtaleSite.topology
  (strictifyRepresentedDiagram
    (relativeCechDiagram f' a'.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2))

set_option quotPrecheck false in
local notation "EtaleYoneda" => yoneda ⋙ presheafToSheaf J (Type _)
set_option quotPrecheck false in
local notation "UnprimedLifts" => EtaleYoneda ⋙ (ε).geometric.L
set_option quotPrecheck false in
local notation "PrimedInverseImage" => EtaleYoneda ⋙ ((η).comp (ε')).geometric.L

set_option quotPrecheck false in
local notation "TwistedLift" W:arg target:arg =>
  (Σ φ : (W).obj.left ⟶ (target).V, ObjectAug' (W) ≫ h' ≅ SpaceMap φ.hom ≫ (target).v)

set_option quotPrecheck false in
local notation "restrictTwisted" r:arg W:arg k:arg =>
  relativeCechEtaleLiftRestrict hS' f' hf' a' (r)
    (whiskerRightIso (relativeCechEtaleAugmentationNaturality hS' f' hf' a' (r)) h' ≪≫
      associator (SpaceMap (InducedCategory.Hom.hom (r)).left.hom) (ObjectAug' (W)) h') (k)

set_option quotPrecheck false in
local notation "TwistedSections" T:arg =>
  (∀ (V : Etale) (W : PrimedTotalSite), (((T).obj V).obj.obj (op W)) ≃ TwistedLift W V)

set_option quotPrecheck false in
local notation "TwistedRestriction" T:arg i:arg =>
  (∀ (V : Etale) {W₁ W₂ : PrimedTotalSite} (r : W₁ ⟶ W₂)
    (x : ((T).obj V).obj.obj (op W₂)),
    (i) V W₁ (((T).obj V).obj.map r.op x) = restrictTwisted r W₂ ((i) V W₂ x))

set_option quotPrecheck false in
local notation "TwistedPostcomposition" T:arg i:arg =>
  (∀ {V₁ V₂ : Etale} (k : V₁ ⟶ V₂) (W : PrimedTotalSite)
    (x : ((T).obj V₁).obj.obj (op W)),
    let n := W.obj.right
    let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace ((PrimedDiagram).obj n)).toSchPseudofunctor :=
      ⟨W.obj.left, SpaceMap W.obj.hom.hom, (isEtaleSpaceHom_iff _).1 W.property⟩
    let c := associator (SpaceMap W.obj.hom.hom) (Aug' n) h'
    let y := (i) V₁ W x
    let z := (sectionPairPostcomposition (Aug' n ≫ h') k hX
      (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨y.1, y.2.symm ≪≫ c⟩
    (i) V₂ W (((T).map k).hom.app (op W) x) = ⟨z.1, c ≪≫ z.2.symm⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem twistedRestrictionApp : ∀ {W₁ W₂ : PrimedTotalSite} (r : W₁ ⟶ W₂) {V : Etale} (k : TwistedLift W₂ V)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (ofAlgSpace W₁.obj.left).toSchPseudofunctor.obj T),
    (((restrictTwisted r W₂ k).2.hom.as.app T).toNatTrans.app x) =
      (((whiskerRightIso (relativeCechEtaleAugmentationNaturality hS' f' hf' a' r) h' ≪≫
        associator (SpaceMap r.hom.left.hom) (ObjectAug' W₂) h').hom.as.app T).toNatTrans.app x) ≫
      ((k.2.hom.as.app T).toNatTrans.app (((SpaceMap r.hom.left.hom).app T).toFunctor.obj x)) := by
  intro W₁ W₂ r V k T x
  exact pasteLiftComparison_app r.hom.left k.1
    (whiskerRightIso (relativeCechEtaleAugmentationNaturality hS' f' hf' a' r) h' ≪≫
      associator (SpaceMap r.hom.left.hom) (ObjectAug' W₂) h') k.2 T x

set_option backward.isDefEq.respectTransparency false in
private theorem twistedAugmentationApp : ∀ {W₁ W₂ : PrimedTotalSite} (r : W₁ ⟶ W₂)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (ofAlgSpace W₁.obj.left).toSchPseudofunctor.obj T),
    (((whiskerRightIso (relativeCechEtaleAugmentationNaturality hS' f' hf' a' r) h' ≪≫
      associator (SpaceMap r.hom.left.hom) (ObjectAug' W₂) h').hom.as.app T).toNatTrans.app x) =
      (h'.app T).toFunctor.map
        (((relativeCechEtaleAugmentationNaturality hS' f' hf' a' r).hom.as.app T).toNatTrans.app x) := by
  intro W₁ W₂ r T x
  dsimp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom]
  erw [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.associator_hom_app]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem twistedRestrictionComp : ∀ {W₁ W₂ W₃ : PrimedTotalSite} (r : W₁ ⟶ W₂) (s : W₂ ⟶ W₃) {V : Etale}
    (k : TwistedLift W₃ V),
    restrictTwisted (r ≫ s) W₃ k = restrictTwisted r W₂ (restrictTwisted s W₃ k) := by
  intro W₁ W₂ W₃ r s V k
  refine relativeCechAugmentationSigma_ext (B₀ := fun φ : W₁.obj.left ⟶ V.V => SpaceMap φ.hom ≫ V.v) _ _ (Category.assoc r.hom.left s.hom.left k.1) ?_
  intro T x
  apply heq_of_eq
  erw [twistedRestrictionApp hS' f' hf' h' a' (r ≫ s) k T x, twistedRestrictionApp hS' f' hf' h' a' r (restrictTwisted s W₃ k) T x,
    twistedRestrictionApp hS' f' hf' h' a' s k T (((SpaceMap r.hom.left.hom).app T).toFunctor.obj x),
    twistedAugmentationApp hS' f' hf' h' a' (r ≫ s) T x, twistedAugmentationApp hS' f' hf' h' a' r T x,
    twistedAugmentationApp hS' f' hf' h' a' s T (((SpaceMap r.hom.left.hom).app T).toFunctor.obj x),
    relativeCechEtaleAugmentationNaturality_comp_app hS' f' hf' a' r s T x,
    CategoryTheory.Functor.map_comp]
  exact Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem twistedRestrictionId : ∀ (W : PrimedTotalSite) {V : Etale} (k : TwistedLift W V),
    restrictTwisted (𝟙 W) W k = k := by
  intro W V k
  have h := (twistedRestrictionComp hS' f' hf' h' a' (𝟙 W) (𝟙 W) k).symm.trans
    (congrArg (fun r : W ⟶ W => restrictTwisted r W k) (Category.id_comp _))
  refine relativeCechAugmentationSigma_ext (B₀ := fun φ : W.obj.left ⟶ V.V => SpaceMap φ.hom ≫ V.v)
    _ _ (Category.id_comp k.1) ?_
  intro T x
  apply heq_of_eq
  have he : ((restrictTwisted (𝟙 W) W (restrictTwisted (𝟙 W) W k)).2.hom.as.app T).toNatTrans.app x =
      ((restrictTwisted (𝟙 W) W k).2.hom.as.app T).toNatTrans.app x := by
    have hh := congrArg (fun t : TwistedLift W V =>
      @Sigma.mk (V.V.obj.obj T.as) (fun z => (h'.app T).toFunctor.obj ((ObjectAug' W).app T |>.toFunctor.obj x) ⟶
        (V.v.app T).toFunctor.obj ⟨⟨z⟩⟩) (t.1.hom.app T.as x.down.as)
          ((t.2.hom.as.app T).toNatTrans.app x)) h
    exact eq_of_heq (Sigma.mk.inj hh).2
  let e₀ := whiskerRightIso (relativeCechEtaleAugmentationNaturality hS' f' hf' a' (𝟙 W)) h' ≪≫
    associator (SpaceMap (InducedCategory.Hom.hom (𝟙 W)).left.hom) (ObjectAug' W) h'
  refine (cancel_epi ((e₀.hom.as.app T).toNatTrans.app x)).1 ?_
  exact (twistedRestrictionApp hS' f' hf' h' a' (𝟙 W) (restrictTwisted (𝟙 W) W k) T x).symm.trans
    (he.trans (twistedRestrictionApp hS' f' hf' h' a' (𝟙 W) k T x))

set_option quotPrecheck false in
local notation "TwPresheaf" V:arg =>
  (show PrimedTotalSiteᵒᵖ ⥤ Type _ from
    { obj := fun W => TwistedLift W.unop V
      map := fun r => TypeCat.ofHom fun k => restrictTwisted r.unop _ k
      map_id := fun W => ConcreteCategory.hom_ext _ _ fun k =>
        twistedRestrictionId hS' f' hf' h' a' W.unop k
      map_comp := fun r s => ConcreteCategory.hom_ext _ _ fun k =>
        twistedRestrictionComp hS' f' hf' h' a' s.unop r.unop k })

set_option backward.isDefEq.respectTransparency false in
include hX in
private theorem twistedSheaf : ∀ V : Etale, Presheaf.IsSheaf PrimedTotalTopology (TwPresheaf V) := by
  intro V
  let D' := strictifyRepresentedDiagram
    (relativeCechDiagram f' a'.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2)
  refine simplicialSpaceEtaleSite_isSheaf_of_degreewise D' (TwPresheaf V) (fun m => ?_)
  let ι := simplicialSpaceEtaleSite_degreeInclusion D'
  let ιObj (m : SemiSimplexCategoryᵒᵖ)
      (A : AlgebraicSpaceEtaleObject (ofAlgSpace (D'.obj m)).toSchPseudofunctor) :
      SimplicialSpaceEtaleSite D' :=
    (ι m).obj A
  let A₀ (m : SemiSimplexCategoryᵒᵖ)
      (A : AlgebraicSpaceEtaleObject (ofAlgSpace (D'.obj m)).toSchPseudofunctor) :
      AlgebraicSpaceEtaleObject (ofAlgSpace (D'.obj m)).toSchPseudofunctor :=
    ⟨A.V, HodgeAtoms.Stack.ofPresheafHom
        ((ιObj m A).obj.hom).hom,
      (isEtaleSpaceHom_iff _).1 (ιObj m A).property⟩
  have hex (m : SemiSimplexCategoryᵒᵖ)
      (A : AlgebraicSpaceEtaleObject (ofAlgSpace (D'.obj m)).toSchPseudofunctor) :
      ∃ e : A ≅ A₀ m A, EtaleSiteHom.φ e.hom = 𝟙 A.V := by
    obtain ⟨φ₀, hφ₀, e, he⟩ := (algebraicSpace_etaleSite_comparison (D'.obj m)).1 A
    have hφ : (ιObj m A).obj.hom = φ₀ := by
      apply InducedCategory.hom_ext
      ext T x
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (X := T)
        ((e.hom.iso.hom.as.app (LocallyDiscrete.mk T)).toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv T).symm x))
      rw [he] at h
      exact h
    subst hφ
    exact ⟨e, he⟩
  let eA (m : SemiSimplexCategoryᵒᵖ)
      (A : AlgebraicSpaceEtaleObject (ofAlgSpace (D'.obj m)).toSchPseudofunctor) :
      A ≅ A₀ m A :=
    (hex m A).choose
  have heA (m : SemiSimplexCategoryᵒᵖ)
      (A : AlgebraicSpaceEtaleObject (ofAlgSpace (D'.obj m)).toSchPseudofunctor) :
      EtaleSiteHom.φ (eA m A).hom = 𝟙 A.V :=
    (hex m A).choose_spec
  have heA_inv (m : SemiSimplexCategoryᵒᵖ)
      (A : AlgebraicSpaceEtaleObject (ofAlgSpace (D'.obj m)).toSchPseudofunctor) :
      EtaleSiteHom.φ (eA m A).inv = 𝟙 A.V := by
    have h := congrArg EtaleSiteHom.φ (eA m A).hom_inv_id
    change EtaleSiteHom.φ (eA m A).hom ≫ EtaleSiteHom.φ (eA m A).inv = 𝟙 A.V at h
    rw [heA m A, Category.id_comp] at h
    exact h
  have hι_w (m : SemiSimplexCategoryᵒᵖ)
      {A B : AlgebraicSpaceEtaleObject (ofAlgSpace (D'.obj m)).toSchPseudofunctor}
      (h : A ⟶ B) :
      EtaleSiteHom.φ h ≫ (ιObj m B).obj.hom = (ιObj m A).obj.hom := by
    have hw := ((ι m).map h).hom.w
    change EtaleSiteHom.φ h ≫ (ιObj m B).obj.hom = (ιObj m A).obj.hom ≫ D'.map (𝟙 m) at hw
    dsimp only [ιObj, ι, simplicialSpaceEtaleSite_degreeInclusion] at hw ⊢
    rwa [D'.map_id, Category.comp_id] at hw
  let gm := relativeCechSourceAugmentation hS' f' hf' a' m
  let gmt := gm ≫ h'
  let hDm := algebraicSpace_isDeligneMumford (D'.obj m)
  let SP := sectionPairPresheaf gmt V hX hDm
  have hSP : Presieve.IsSheaf (etaleTopology (ofAlgSpace (D'.obj m)).toSchPseudofunctor) SP :=
    (isSheaf_iff_isSheaf_of_type _ _).mp (sectionPairPresheaf_isSheaf gmt V hX hDm)
  let flipIso (A : AlgebraicSpaceEtaleObject (ofAlgSpace (D'.obj m)).toSchPseudofunctor) :
      ((ι m).op ⋙ TwPresheaf V).obj (op A) ≅ SP.obj (op (A₀ m A)) :=
    { hom := TypeCat.ofHom (fun q => ⟨q.1, q.2.symm ≪≫
        associator (SpaceMap ((ιObj m A).obj.hom).hom) gm h'⟩)
      inv := TypeCat.ofHom (fun q => ⟨q.1,
        associator (SpaceMap ((ιObj m A).obj.hom).hom) gm h' ≪≫ q.2.symm⟩)
      hom_inv_id := by
        ext ⟨φ, θ⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Iso.ext
        simp
      inv_hom_id := by
        ext ⟨φ, θ⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Iso.ext
        simp }
  have hflipInv : ∀ (A : AlgebraicSpaceEtaleObject (ofAlgSpace (D'.obj m)).toSchPseudofunctor)
      (p : TwistedLift ((ι m).obj A) V)
      (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T.as),
      ((((flipIso A).hom p).2.inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩) =
        (p.2.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ := by
    intro A p T x
    change ((associator (SpaceMap ((ιObj m A).obj.hom).hom) gm h').inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
      (p.2.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ = _
    simp
  have hnat_id_right : ∀ {A₁ A₂ : AlgebraicSpaceEtaleObject (ofAlgSpace (D'.obj m)).toSchPseudofunctor}
      (r : (ι m).obj A₁ ⟶ (ι m).obj A₂),
      r.hom.right = 𝟙 m →
      ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : A₁.V.obj.obj T.as),
        HEq (((relativeCechEtaleAugmentationNaturality hS' f' hf' a' r).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
          (((relativeCechSourceAugmentationNaturality hS' f' hf' a' (𝟙 m)).inv.as.app T).toNatTrans.app
            ⟨⟨(ιObj m A₁).obj.hom.hom.app T.as x⟩⟩) := by
    intro A₁ A₂ r hr T x
    obtain ⟨d, hd⟩ := relativeCechEtaleAugmentationNaturality_app hS' f' hf' a' r T x
    have trim : ∀ {y z : (ofAlgSpace (D'.obj m)).toSchPseudofunctor.obj T}
        (k : y ⟶ z) {b : X'.toSchPseudofunctor.obj T} (w : b ⟶ (gm.app T).toFunctor.obj y),
        HEq (w ≫ (gm.app T).toFunctor.map k) w := by
      intro y z k b w
      obtain rfl : y = z := IsDiscrete.eq_of_hom k
      rw [show k = 𝟙 y from Subsingleton.elim _ _, CategoryTheory.Functor.map_id, Category.comp_id]
    refine (heq_of_eq hd).trans ((trim d _).trans ?_)
    rw [hr]
  let natIso : (ι m).op ⋙ TwPresheaf V ≅ SP :=
    NatIso.ofComponents
      (fun A => flipIso A.unop ≪≫ SP.mapIso (eA m A.unop).op)
      (fun {A B} h => by
        let A' := A.unop
        let B' := B.unop
        let k : B' ⟶ A' := h.unop
        let k₀ : A₀ m B' ⟶ A₀ m A' := (eA m B').inv ≫ k ≫ (eA m A').hom
        have hk₀φ : EtaleSiteHom.φ k₀ = EtaleSiteHom.φ k := by
          change EtaleSiteHom.φ (eA m B').inv ≫ EtaleSiteHom.φ k ≫ EtaleSiteHom.φ (eA m A').hom = _
          rw [heA_inv m B', heA m A', Category.id_comp, Category.comp_id]
        have hright : SP.map (eA m A').hom.op ≫ SP.map k.op =
            SP.map k₀.op ≫ SP.map (eA m B').hom.op := by
          rw [← Functor.map_comp, ← Functor.map_comp]
          congr 1
          apply Quiver.Hom.unop_inj
          simp [k₀]
        change (TwPresheaf V).map ((ι m).map k).op ≫ (flipIso B').hom ≫ SP.map (eA m B').hom.op =
          ((flipIso A').hom ≫ SP.map (eA m A').hom.op) ≫ SP.map k.op
        rw [Category.assoc, hright, ← Category.assoc, ← Category.assoc]
        congr 1
        ext q
        have hsig : ∀ {φ₁ φ₂ : B'.V ⟶ V.V} (hφ : φ₁ = φ₂)
            (e₁ : SpaceMap φ₁.hom ≫ V.v ≅ (A₀ m B').v ≫ gmt)
            (e₂ : SpaceMap φ₂.hom ≫ V.v ≅ (A₀ m B').v ≫ gmt),
            (∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : B'.V.obj.obj T.as),
              HEq ((e₁.inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
                ((e₂.inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩)) →
            (⟨φ₁, e₁⟩ : SP.obj (op (A₀ m B'))) = ⟨φ₂, e₂⟩ := by
          rintro φ₁ φ₂ rfl e₁ e₂ hpt
          congr 1
          have hsymm : e₁.symm = e₂.symm := by
            apply Iso.ext
            apply Pseudofunctor.StrongTrans.homCategory.ext
            intro T
            apply Cat.Hom₂.ext
            ext x
            cases x with | up x =>
            cases x with | mk x =>
            exact eq_of_heq (hpt T x)
          exact congrArg Iso.symm hsymm
        refine hsig (congrArg (· ≫ q.1) hk₀φ.symm) _ _ (fun T x => ?_)
        have hφ_eq : (ιObj m B').obj.hom.hom.app T.as x =
            (ιObj m A').obj.hom.hom.app T.as (k.φ.hom.app T.as x) :=
          congrArg (fun φ : B'.V ⟶ D'.obj m => φ.hom.app T.as x) (hι_w m k).symm
        have hL : ((((TwPresheaf V).map ((ι m).map k).op q).2.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) =
            (((whiskerRightIso (relativeCechEtaleAugmentationNaturality hS' f' hf' a' ((ι m).map k)) h' ≪≫
              associator (SpaceMap ((ι m).map k).hom.left.hom) (ObjectAug' ((ι m).obj A')) h').hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) ≫
            ((q.2.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) :=
          twistedRestrictionApp hS' f' hf' h' a' ((ι m).map k) q T ⟨⟨x⟩⟩
        have hId_eq : (TwPresheaf V).map (𝟙 ((ι m).obj A')).op q = q := twistedRestrictionId hS' f' hf' h' a' ((ι m).obj A') q
        have hId_app : HEq
            ((((whiskerRightIso (relativeCechEtaleAugmentationNaturality hS' f' hf' a' (𝟙 ((ι m).obj A'))) h' ≪≫
              associator (SpaceMap (InducedCategory.Hom.hom (𝟙 ((ι m).obj A'))).left.hom) (ObjectAug' ((ι m).obj A')) h').hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) ≫
              (q.2.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩)
            ((q.2.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) :=
          (heq_of_eq (twistedRestrictionApp hS' f' hf' h' a' (𝟙 ((ι m).obj A')) q T
            ⟨⟨k.φ.hom.app T.as x⟩⟩).symm).trans (by
              have ev : ∀ (p q : TwistedLift ((ι m).obj A') V), p = q →
                  HEq ((p.2.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩)
                    ((q.2.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) := by
                rintro p _ rfl
                rfl
              exact ev _ _ hId_eq)
        have hnat_eq : HEq
            (((relativeCechEtaleAugmentationNaturality hS' f' hf' a' ((ι m).map k)).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
            (((relativeCechEtaleAugmentationNaturality hS' f' hf' a' (𝟙 ((ι m).obj A'))).hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) := by
          have h1 := hnat_id_right ((ι m).map k) rfl T x
          have h2 := hnat_id_right (𝟙 ((ι m).obj A')) rfl T (k.φ.hom.app T.as x)
          refine h1.trans (HEq.trans ?_ h2.symm)
          rw [hφ_eq]
        have he_tw_heq : HEq
            (((whiskerRightIso (relativeCechEtaleAugmentationNaturality hS' f' hf' a' ((ι m).map k)) h' ≪≫
              associator (SpaceMap ((ι m).map k).hom.left.hom) (ObjectAug' ((ι m).obj A')) h').hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
            (((whiskerRightIso (relativeCechEtaleAugmentationNaturality hS' f' hf' a' (𝟙 ((ι m).obj A'))) h' ≪≫
              associator (SpaceMap (InducedCategory.Hom.hom (𝟙 ((ι m).obj A'))).left.hom) (ObjectAug' ((ι m).obj A')) h').hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) := by
          rw [twistedAugmentationApp hS' f' hf' h' a' ((ι m).map k) T ⟨⟨x⟩⟩, twistedAugmentationApp hS' f' hf' h' a' (𝟙 ((ι m).obj A')) T ⟨⟨k.φ.hom.app T.as x⟩⟩]
          have hmap_heq : ∀ {a₁ a₂ b₁ b₂ : (X'.toSchPseudofunctor.obj T : Type (u + 1))}
              (f : a₁ ⟶ b₁) (f' : a₂ ⟶ b₂), a₁ = a₂ → b₁ = b₂ → HEq f f' →
              HEq ((h'.app T).toFunctor.map f) ((h'.app T).toFunctor.map f') := by
            rintro a₁ a₂ b₁ b₂ f f' rfl rfl h
            rw [eq_of_heq h]
          have hdom' : ((relativeCechEtaleObjectAugmentation hS' f' hf' a' ((ι m).obj B')).app T).toFunctor.obj ⟨⟨x⟩⟩ =
              ((relativeCechEtaleObjectAugmentation hS' f' hf' a' ((ι m).obj A')).app T).toFunctor.obj ⟨⟨k.φ.hom.app T.as x⟩⟩ :=
            congrArg (fun z => (gm.app T).toFunctor.obj ⟨⟨z⟩⟩) hφ_eq
          have hcod' : (((HodgeAtoms.Stack.ofPresheafHom ((ι m).map k).hom.left.hom) ≫
                relativeCechEtaleObjectAugmentation hS' f' hf' a' ((ι m).obj A')).app T).toFunctor.obj ⟨⟨x⟩⟩ =
              (((HodgeAtoms.Stack.ofPresheafHom (InducedCategory.Hom.hom (𝟙 ((ι m).obj A'))).left.hom) ≫
                relativeCechEtaleObjectAugmentation hS' f' hf' a' ((ι m).obj A')).app T).toFunctor.obj ⟨⟨k.φ.hom.app T.as x⟩⟩ := rfl
          exact hmap_heq _ _ hdom' hcod' hnat_eq
        have hL_heq : HEq
            ((((flipIso B').hom ((TwPresheaf V).map ((ι m).map k).op q)).2.inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
            ((q.2.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) := by
          have hcomp_heq : ∀ {x₁ x₁' x₂ x₃ : (X.toSchPseudofunctor.obj T : Type (u + 1))}
              (u : x₁ ⟶ x₂) (u' : x₁' ⟶ x₂) (v : x₂ ⟶ x₃),
              x₁ = x₁' → HEq u u' → HEq (u ≫ v) (u' ≫ v) := by
            rintro x₁ x₁' x₂ x₃ u u' v rfl hu
            rw [eq_of_heq hu]
          have hdom : ((h'.app T).toFunctor.obj ((gm.app T).toFunctor.obj ⟨⟨(ιObj m B').obj.hom.hom.app T.as x⟩⟩)) =
              ((h'.app T).toFunctor.obj ((gm.app T).toFunctor.obj ⟨⟨(ιObj m A').obj.hom.hom.app T.as (k.φ.hom.app T.as x)⟩⟩)) :=
            congrArg (fun z => (h'.app T).toFunctor.obj ((gm.app T).toFunctor.obj ⟨⟨z⟩⟩)) hφ_eq
          rw [hflipInv B' ((TwPresheaf V).map ((ι m).map k).op q) T x, hL]
          exact (hcomp_heq _ _ _ hdom he_tw_heq).trans hId_app
        have hR_heq : HEq
            ((((SP.map k₀.op ((flipIso A').hom q)).2.inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩))
            ((q.2.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) := by
          have hid_comp_heq : ∀ {x₁ x₂ x₃ : (X.toSchPseudofunctor.obj T : Type (u + 1))}
              (u : x₁ ⟶ x₂) (v : x₂ ⟶ x₃), x₁ = x₂ → HEq u (𝟙 x₁) → HEq (u ≫ v) v := by
            rintro x₁ x₂ x₃ u v rfl hu
            rw [eq_of_heq hu, Category.id_comp]
          have hdom2 : ((gmt.app T).toFunctor.obj (ULift.up (Discrete.mk ((ιObj m B').obj.hom.hom.app T.as x)))) =
              ((gmt.app T).toFunctor.obj (ULift.up (Discrete.mk ((ιObj m A').obj.hom.hom.app T.as (k₀.φ.hom.app T.as x))))) := by
            rw [hk₀φ]
            exact congrArg (fun z => (gmt.app T).toFunctor.obj (ULift.up (Discrete.mk z))) hφ_eq
          have hα_disc : HEq ((gmt.app T).toFunctor.map (k₀.α T.as x).hom)
              (𝟙 ((gmt.app T).toFunctor.obj (ULift.up (Discrete.mk ((ιObj m B').obj.hom.hom.app T.as x))))) := by
            have hgen : ∀ {a b : (ofAlgSpace (D'.obj m)).toSchPseudofunctor.obj T}
                (α : a ⟶ b), HEq ((gmt.app T).toFunctor.map α)
                  (𝟙 ((gmt.app T).toFunctor.obj a)) := by
              intro a b α
              obtain rfl : a = b := IsDiscrete.eq_of_hom α
              rw [show α = 𝟙 a from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
            exact hgen (k₀.α T.as x).hom
          have h1 : (((SP.map k₀.op ((flipIso A').hom q)).2.inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩) =
              ((gmt.app T).toFunctor.map (k₀.α T.as x).hom) ≫
                (((flipIso A').hom q).2.inv.as.app T).toNatTrans.app ⟨⟨k₀.φ.hom.app T.as x⟩⟩ := rfl
          rw [hflipInv A' q T (k₀.φ.hom.app T.as x)] at h1
          refine (heq_of_eq h1).trans ?_
          refine (hid_comp_heq _ _ hdom2 hα_disc).trans ?_
          rw [hk₀φ]
        exact hL_heq.trans hR_heq.symm)
  exact Presieve.isSheaf_iso (etaleTopology (ofAlgSpace (D'.obj m)).toSchPseudofunctor) natIso.symm hSP

set_option backward.isDefEq.respectTransparency false in
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.0.HodgeAtoms.Stack.relativeCechTwistedLiftSheaves"]
theorem relativeCechTwistedLiftSheaves :
    ∃ (T : Etale ⥤ Sheaf PrimedTotalTopology (Type (u + 1))) (i : TwistedSections T),
      TwistedRestriction T i ∧ TwistedPostcomposition T i := by
  let postTw : ∀ {V₁ V₂ : Etale}, (V₁ ⟶ V₂) → ∀ (W : PrimedTotalSite),
      TwistedLift W V₁ → TwistedLift W V₂ := fun {V₁ V₂} t W y =>
    let n := W.obj.right
    let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace ((PrimedDiagram).obj n)).toSchPseudofunctor :=
      ⟨W.obj.left, SpaceMap W.obj.hom.hom, (isEtaleSpaceHom_iff _).1 W.property⟩
    let c := associator (SpaceMap W.obj.hom.hom) (Aug' n) h'
    let z := (sectionPairPostcomposition (Aug' n ≫ h') t hX
      (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨y.1, y.2.symm ≪≫ c⟩
    ⟨z.1, c ≪≫ z.2.symm⟩
  have hPostApp : ∀ {V₁ V₂ : Etale} (t : V₁ ⟶ V₂) (W : PrimedTotalSite) (y : TwistedLift W V₁)
      (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (ofAlgSpace W.obj.left).toSchPseudofunctor.obj T),
      (((postTw t W y).2.hom.as.app T).toNatTrans.app x) =
        (y.2.hom.as.app T).toNatTrans.app x ≫ (t.α T.as (y.1.hom.app T.as x.down.as)).hom := by
    intro V₁ V₂ t W y T x
    let n := W.obj.right
    let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace ((PrimedDiagram).obj n)).toSchPseudofunctor :=
      ⟨W.obj.left, SpaceMap W.obj.hom.hom, (isEtaleSpaceHom_iff _).1 W.property⟩
    let c := associator (SpaceMap W.obj.hom.hom) (Aug' n) h'
    have hz : ∀ (q : (sectionPairPresheaf (Aug' n ≫ h') V₁ hX
          (algebraicSpace_isDeligneMumford _)).obj (op U₀))
        (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (ofAlgSpace W.obj.left).toSchPseudofunctor.obj T),
        ((((sectionPairPostcomposition (Aug' n ≫ h') t hX
            (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) q).2.inv.as.app T).toNatTrans.app x) =
          (q.2.inv.as.app T).toNatTrans.app x ≫
            (t.α T.as (q.1.hom.app T.as x.down.as)).hom := fun _ _ _ => rfl
    change ((c.hom.as.app T).toNatTrans.app x ≫
      (((sectionPairPostcomposition (Aug' n ≫ h') t hX
        (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨y.1, y.2.symm ≪≫ c⟩).2.inv.as.app T).toNatTrans.app x) = _
    rw [hz]
    simp only [Iso.trans_inv, Iso.symm_inv]
    have hc : (c.hom.as.app T).toNatTrans.app x ≫ (c.inv.as.app T).toNatTrans.app x = 𝟙 _ :=
      congrArg (fun j => (j.as.app T).toNatTrans.app x) c.hom_inv_id
    simp [Category.assoc]
    rw [← Category.assoc, hc]
    exact Category.id_comp _
  have hPostNat : ∀ {V₁ V₂ : Etale} (t : V₁ ⟶ V₂) {W₁ W₂ : PrimedTotalSite} (r : W₁ ⟶ W₂)
      (y : TwistedLift W₂ V₁),
      postTw t W₁ (restrictTwisted r W₂ y) = restrictTwisted r W₂ (postTw t W₂ y) := by
    intro V₁ V₂ t W₁ W₂ r y
    refine relativeCechAugmentationSigma_ext (B₀ := fun φ : W₁.obj.left ⟶ V₂.V => SpaceMap φ.hom ≫ V₂.v) _ _ (Category.assoc r.hom.left y.1 t.φ) ?_
    intro T x
    apply heq_of_eq
    erw [hPostApp t W₁ (restrictTwisted r W₂ y) T x, twistedRestrictionApp hS' f' hf' h' a' r (postTw t W₂ y) T x,
      hPostApp t W₂ y T (((SpaceMap r.hom.left.hom).app T).toFunctor.obj x),
      twistedRestrictionApp hS' f' hf' h' a' r y T x]
    exact Category.assoc _ _ _
  have hPostId : ∀ (V : Etale) (W : PrimedTotalSite) (y : TwistedLift W V),
      postTw (𝟙 V) W y = y := by
    intro V W y
    obtain ⟨φ, θ⟩ := y
    let n := W.obj.right
    let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace ((PrimedDiagram).obj n)).toSchPseudofunctor :=
      ⟨W.obj.left, SpaceMap W.obj.hom.hom, (isEtaleSpaceHom_iff _).1 W.property⟩
    let c := associator (SpaceMap W.obj.hom.hom) (Aug' n) h'
    have happ : (sectionPairPostcomposition (Aug' n ≫ h') (𝟙 V) hX
        (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨φ, θ.symm ≪≫ c⟩ =
        ⟨φ, θ.symm ≪≫ c⟩ :=
      ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
          ((sectionPairPostcomposition_laws (Aug' n ≫ h') hX
            (algebraicSpace_isDeligneMumford _)).1 V)) (op U₀))
        ⟨φ, θ.symm ≪≫ c⟩
    refine (congrArg (fun q => (⟨q.1, c ≪≫ q.2.symm⟩ : TwistedLift W V)) happ).trans ?_
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply Iso.ext
    simp
  have hPostComp : ∀ {V₁ V₂ V₃ : Etale} (t₁ : V₁ ⟶ V₂) (t₂ : V₂ ⟶ V₃) (W : PrimedTotalSite)
      (y : TwistedLift W V₁), postTw (t₁ ≫ t₂) W y = postTw t₂ W (postTw t₁ W y) := by
    intro V₁ V₂ V₃ t₁ t₂ W y
    let n := W.obj.right
    let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace ((PrimedDiagram).obj n)).toSchPseudofunctor :=
      ⟨W.obj.left, SpaceMap W.obj.hom.hom, (isEtaleSpaceHom_iff _).1 W.property⟩
    let c := associator (SpaceMap W.obj.hom.hom) (Aug' n) h'
    have happ : (sectionPairPostcomposition (Aug' n ≫ h') (t₁ ≫ t₂) hX
        (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨y.1, y.2.symm ≪≫ c⟩ =
        (sectionPairPostcomposition (Aug' n ≫ h') t₂ hX
          (algebraicSpace_isDeligneMumford _)).hom.app (op U₀)
          ((sectionPairPostcomposition (Aug' n ≫ h') t₁ hX
            (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨y.1, y.2.symm ≪≫ c⟩) :=
      ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
          ((sectionPairPostcomposition_laws (Aug' n ≫ h') hX
            (algebraicSpace_isDeligneMumford _)).2 t₁ t₂)) (op U₀))
        ⟨y.1, y.2.symm ≪≫ c⟩
    have hFFinv : ∀ (q : (sectionPairPresheaf (Aug' n ≫ h') V₂ hX
        (algebraicSpace_isDeligneMumford _)).obj (op U₀)),
        (⟨(⟨q.1, c ≪≫ q.2.symm⟩ : TwistedLift W V₂).1,
          (⟨q.1, c ≪≫ q.2.symm⟩ : TwistedLift W V₂).2.symm ≪≫ c⟩ :
          (sectionPairPresheaf (Aug' n ≫ h') V₂ hX
            (algebraicSpace_isDeligneMumford _)).obj (op U₀)) = q := by
      intro q
      obtain ⟨φ, θ⟩ := q
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply Iso.ext
      simp
    refine (congrArg (fun q => (⟨q.1, c ≪≫ q.2.symm⟩ : TwistedLift W V₃)) happ).trans ?_
    exact congrArg (fun q => (⟨q.1, c ≪≫ q.2.symm⟩ : TwistedLift W V₃))
      (congrArg ((sectionPairPostcomposition (Aug' n ≫ h') t₂ hX
        (algebraicSpace_isDeligneMumford _)).hom.app (op U₀))
        (hFFinv ((sectionPairPostcomposition (Aug' n ≫ h') t₁ hX
          (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨y.1, y.2.symm ≪≫ c⟩)).symm)
  refine ⟨{ obj := fun V => ⟨TwPresheaf V, twistedSheaf hX hS' f' hf' h' a' V⟩
            map := fun {V₁ V₂} t => ObjectProperty.homMk
              { app := fun W => TypeCat.ofHom (postTw t W.unop)
                naturality := fun W₁ W₂ r => ConcreteCategory.hom_ext _ _ fun y =>
                  hPostNat t r.unop y }
            map_id := fun V => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun W =>
              ConcreteCategory.hom_ext _ _ fun y => hPostId V W.unop y
            map_comp := fun {V₁ V₂ V₃} t₁ t₂ => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun W =>
              ConcreteCategory.hom_ext _ _ fun y => hPostComp t₁ t₂ W.unop y },
          fun V W => Equiv.refl _, ?_, ?_⟩
  · intro V W₁ W₂ r x
    rfl
  · intro V₁ V₂ k W x
    rfl



end AugmentationComparison
end Square

end HodgeAtoms.Stack
