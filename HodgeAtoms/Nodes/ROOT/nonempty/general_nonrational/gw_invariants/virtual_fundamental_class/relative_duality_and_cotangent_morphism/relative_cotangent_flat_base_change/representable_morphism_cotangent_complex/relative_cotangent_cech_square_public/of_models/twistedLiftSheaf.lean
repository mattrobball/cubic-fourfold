module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.twistedLiftPresheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareTwistedSheaves

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w uI vI

attribute [local instance] CategoryTheory.uliftCategory

section ArbitrarySource

variable {X X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {U' : SchPseudofunctor.{u}} (t' : U' ⟶ S'.toSchPseudofunctor)
    (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (eAm : ∀ n : SemiSimplexCategoryᵒᵖ,
      Bicategory.Equivalence
        ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' t').obj ⟨n⟩)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (Spaces.AlgSpace.toPresheaf.obj (Am n))))

local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom
set_option quotPrecheck false in
local notation "Aug" => relativeCechSourceAugmentation hS f hf a
set_option hygiene false in
set_option quotPrecheck false in
local notation "ObjectAug" W:arg => relativeCechEtaleObjectAugmentation hS f hf a W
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

local notation "Etale" => AlgebraicSpaceEtaleObject X.toSchPseudofunctor
local notation "J" => etaleTopology X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
set_option quotPrecheck false in
local notation "ε" => relativeCotangentAugmentation hS f hf a hX

set_option hygiene false in
set_option quotPrecheck false in
local notation "DM" => strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' t') Am eAm
set_option hygiene false in
set_option quotPrecheck false in
local notation "DA" => strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
set_option hygiene false in
set_option quotPrecheck false in
local notation "TotalSite" => SimplicialSpaceEtaleSite DA
set_option hygiene false in
set_option quotPrecheck false in
local notation "AugAm" => relativeCechSourceAugmentation_ofModels f' t' Am eAm
set_option hygiene false in
set_option quotPrecheck false in
local notation "ObjectAugAm" W:arg => relativeCechEtaleObjectAugmentation_ofModels f' t' Am eAm W
set_option hygiene false in
set_option quotPrecheck false in
local notation "DMTotalSite" => SimplicialSpaceEtaleSite DM
set_option hygiene false in
set_option quotPrecheck false in
local notation "DMTotalTopology" => SimplicialSpaceEtaleSite.topology DM

set_option backward.isDefEq.respectTransparency false in

/-- The presheaf of twisted lifts on the arbitrary represented source total
site. -/
def TwPresheafAm (V : Etale) : DMTotalSiteᵒᵖ ⥤ Type (u + 1) :=
  { obj := fun W => TwistedLiftAm f' h' t' Am eAm W.unop V
    map := fun r => TypeCat.ofHom fun k => restrictTwistedAm f' h' t' Am eAm r.unop k
    map_id := fun W => ConcreteCategory.hom_ext _ _ fun k =>
      twistedRestrictionId_am f' h' t' Am eAm W.unop k
    map_comp := fun r s => ConcreteCategory.hom_ext _ _ fun k =>
      twistedRestrictionComp_am f' h' t' Am eAm s.unop r.unop k }

set_option quotPrecheck false in
local notation "TwistedSectionsAm" T:arg =>
  (∀ (V : Etale) (W : DMTotalSite), (((T).obj V).obj.obj (op W)) ≃ TwistedLiftAm f' h' t' Am eAm W V)

set_option quotPrecheck false in
local notation "TwistedRestrictionAm" T:arg i:arg =>
  (∀ (V : Etale) {W₁ W₂ : DMTotalSite} (r : W₁ ⟶ W₂)
    (x : ((T).obj V).obj.obj (op W₂)),
    (i) V W₁ (((T).obj V).obj.map r.op x) = restrictTwistedAm f' h' t' Am eAm r ((i) V W₂ x))

set_option quotPrecheck false in
local notation "TwistedPostcompositionAm" T:arg i:arg =>
  (∀ {V₁ V₂ : Etale} (k : V₁ ⟶ V₂) (W : DMTotalSite)
    (x : ((T).obj V₁).obj.obj (op W)),
    let n := W.obj.right
    let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace ((DM).obj n)).toSchPseudofunctor :=
      ⟨W.obj.left, SpaceMap W.obj.hom.hom, (isEtaleSpaceHom_iff _).1 W.property⟩
    let c := associator (SpaceMap W.obj.hom.hom) (AugAm n) h'
    let y := (i) V₁ W x
    let z := (sectionPairPostcomposition (AugAm n ≫ h') k hX
      (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨y.1, y.2.symm ≪≫ c⟩
    (i) V₂ W (((T).map k).hom.app (op W) x) = ⟨z.1, c ≪≫ z.2.symm⟩)

include hX in
set_option backward.isDefEq.respectTransparency false in
private theorem twistedSheafAm : ∀ V : Etale, Presheaf.IsSheaf DMTotalTopology (TwPresheafAm f' h' t' Am eAm V) := by
  intro V
  let D' := DM
  refine simplicialSpaceEtaleSite_isSheaf_of_degreewise D' (TwPresheafAm f' h' t' Am eAm V) (fun m => ?_)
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
  let gm := relativeCechSourceAugmentation_ofModels f' t' Am eAm m
  let gmt := gm ≫ h'
  let hDm := algebraicSpace_isDeligneMumford (D'.obj m)
  let SP := sectionPairPresheaf gmt V hX hDm
  have hSP : Presieve.IsSheaf (etaleTopology (ofAlgSpace (D'.obj m)).toSchPseudofunctor) SP :=
    (isSheaf_iff_isSheaf_of_type _ _).mp (sectionPairPresheaf_isSheaf gmt V hX hDm)
  let flipIso (A : AlgebraicSpaceEtaleObject (ofAlgSpace (D'.obj m)).toSchPseudofunctor) :
      ((ι m).op ⋙ TwPresheafAm f' h' t' Am eAm V).obj (op A) ≅ SP.obj (op (A₀ m A)) :=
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
      (p : TwistedLiftAm f' h' t' Am eAm ((ι m).obj A) V)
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
        HEq (((relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm r).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
          (((relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm (𝟙 m)).inv.as.app T).toNatTrans.app
            ⟨⟨(ιObj m A₁).obj.hom.hom.app T.as x⟩⟩) := by
    intro A₁ A₂ r hr T x
    obtain ⟨d, hd⟩ := relativeCechEtaleAugmentationNaturality_ofModels_app f' t' Am eAm r T x
    have trim : ∀ {y z : (ofAlgSpace (D'.obj m)).toSchPseudofunctor.obj T}
        (k : y ⟶ z) {b : X'.toSchPseudofunctor.obj T} (w : b ⟶ (gm.app T).toFunctor.obj y),
        HEq (w ≫ (gm.app T).toFunctor.map k) w := by
      intro y z k b w
      obtain rfl : y = z := IsDiscrete.eq_of_hom k
      rw [show k = 𝟙 y from Subsingleton.elim _ _, CategoryTheory.Functor.map_id, Category.comp_id]
    refine (heq_of_eq hd).trans ((trim d _).trans ?_)
    rw [hr]
  let natIso : (ι m).op ⋙ TwPresheafAm f' h' t' Am eAm V ≅ SP :=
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
        change (TwPresheafAm f' h' t' Am eAm V).map ((ι m).map k).op ≫ (flipIso B').hom ≫ SP.map (eA m B').hom.op =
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
        have hL : ((((TwPresheafAm f' h' t' Am eAm V).map ((ι m).map k).op q).2.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) =
            (((whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm ((ι m).map k)) h' ≪≫
              associator (SpaceMap ((ι m).map k).hom.left.hom) (ObjectAugAm ((ι m).obj A')) h').hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) ≫
            ((q.2.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) :=
          twistedRestrictionApp_am f' h' t' Am eAm ((ι m).map k) q T ⟨⟨x⟩⟩
        have hId_eq : (TwPresheafAm f' h' t' Am eAm V).map (𝟙 ((ι m).obj A')).op q = q := twistedRestrictionId_am f' h' t' Am eAm ((ι m).obj A') q
        have hId_app : HEq
            ((((whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm (𝟙 ((ι m).obj A'))) h' ≪≫
              associator (SpaceMap (InducedCategory.Hom.hom (𝟙 ((ι m).obj A'))).left.hom) (ObjectAugAm ((ι m).obj A')) h').hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) ≫
              (q.2.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩)
            ((q.2.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) :=
          (heq_of_eq (twistedRestrictionApp_am f' h' t' Am eAm (𝟙 ((ι m).obj A')) q T
            ⟨⟨k.φ.hom.app T.as x⟩⟩).symm).trans (by
              have ev : ∀ (p q : TwistedLiftAm f' h' t' Am eAm ((ι m).obj A') V), p = q →
                  HEq ((p.2.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩)
                    ((q.2.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) := by
                rintro p _ rfl
                rfl
              exact ev _ _ hId_eq)
        have hnat_eq : HEq
            (((relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm ((ι m).map k)).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
            (((relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm (𝟙 ((ι m).obj A'))).hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) := by
          have h1 := hnat_id_right ((ι m).map k) rfl T x
          have h2 := hnat_id_right (𝟙 ((ι m).obj A')) rfl T (k.φ.hom.app T.as x)
          refine h1.trans (HEq.trans ?_ h2.symm)
          rw [hφ_eq]
        have he_tw_heq : HEq
            (((whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm ((ι m).map k)) h' ≪≫
              associator (SpaceMap ((ι m).map k).hom.left.hom) (ObjectAugAm ((ι m).obj A')) h').hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
            (((whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm (𝟙 ((ι m).obj A'))) h' ≪≫
              associator (SpaceMap (InducedCategory.Hom.hom (𝟙 ((ι m).obj A'))).left.hom) (ObjectAugAm ((ι m).obj A')) h').hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) := by
          rw [twistedAugmentationApp_am f' h' t' Am eAm ((ι m).map k) T ⟨⟨x⟩⟩, twistedAugmentationApp_am f' h' t' Am eAm (𝟙 ((ι m).obj A')) T ⟨⟨k.φ.hom.app T.as x⟩⟩]
          have hmap_heq : ∀ {a₁ a₂ b₁ b₂ : (X'.toSchPseudofunctor.obj T : Type (u + 1))}
              (f : a₁ ⟶ b₁) (f' : a₂ ⟶ b₂), a₁ = a₂ → b₁ = b₂ → HEq f f' →
              HEq ((h'.app T).toFunctor.map f) ((h'.app T).toFunctor.map f') := by
            rintro a₁ a₂ b₁ b₂ f f' rfl rfl h
            rw [eq_of_heq h]
          have hdom' : ((relativeCechEtaleObjectAugmentation_ofModels f' t' Am eAm ((ι m).obj B')).app T).toFunctor.obj ⟨⟨x⟩⟩ =
              ((relativeCechEtaleObjectAugmentation_ofModels f' t' Am eAm ((ι m).obj A')).app T).toFunctor.obj ⟨⟨k.φ.hom.app T.as x⟩⟩ :=
            congrArg (fun z => (gm.app T).toFunctor.obj ⟨⟨z⟩⟩) hφ_eq
          have hcod' : (((HodgeAtoms.Stack.ofPresheafHom ((ι m).map k).hom.left.hom) ≫
                relativeCechEtaleObjectAugmentation_ofModels f' t' Am eAm ((ι m).obj A')).app T).toFunctor.obj ⟨⟨x⟩⟩ =
              (((HodgeAtoms.Stack.ofPresheafHom (InducedCategory.Hom.hom (𝟙 ((ι m).obj A'))).left.hom) ≫
                relativeCechEtaleObjectAugmentation_ofModels f' t' Am eAm ((ι m).obj A')).app T).toFunctor.obj ⟨⟨k.φ.hom.app T.as x⟩⟩ := rfl
          exact hmap_heq _ _ hdom' hcod' hnat_eq
        have hL_heq : HEq
            ((((flipIso B').hom ((TwPresheafAm f' h' t' Am eAm V).map ((ι m).map k).op q)).2.inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
            ((q.2.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) := by
          have hcomp_heq : ∀ {x₁ x₁' x₂ x₃ : (X.toSchPseudofunctor.obj T : Type (u + 1))}
              (u : x₁ ⟶ x₂) (u' : x₁' ⟶ x₂) (v : x₂ ⟶ x₃),
              x₁ = x₁' → HEq u u' → HEq (u ≫ v) (u' ≫ v) := by
            rintro x₁ x₁' x₂ x₃ u u' v rfl hu
            rw [eq_of_heq hu]
          have hdom : ((h'.app T).toFunctor.obj ((gm.app T).toFunctor.obj ⟨⟨(ιObj m B').obj.hom.hom.app T.as x⟩⟩)) =
              ((h'.app T).toFunctor.obj ((gm.app T).toFunctor.obj ⟨⟨(ιObj m A').obj.hom.hom.app T.as (k.φ.hom.app T.as x)⟩⟩)) :=
            congrArg (fun z => (h'.app T).toFunctor.obj ((gm.app T).toFunctor.obj ⟨⟨z⟩⟩)) hφ_eq
          rw [hflipInv B' ((TwPresheafAm f' h' t' Am eAm V).map ((ι m).map k).op q) T x, hL]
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
theorem relativeCechTwistedLiftSheavesAm :
    ∃ (T : Etale ⥤ Sheaf DMTotalTopology (Type (u + 1))) (i : TwistedSectionsAm T),
      TwistedRestrictionAm T i ∧ TwistedPostcompositionAm T i := by
  let postTw : ∀ {V₁ V₂ : Etale}, (V₁ ⟶ V₂) → ∀ (W : DMTotalSite),
      TwistedLiftAm f' h' t' Am eAm W V₁ → TwistedLiftAm f' h' t' Am eAm W V₂ := fun {V₁ V₂} t W y =>
    let n := W.obj.right
    let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace ((DM).obj n)).toSchPseudofunctor :=
      ⟨W.obj.left, SpaceMap W.obj.hom.hom, (isEtaleSpaceHom_iff _).1 W.property⟩
    let c := associator (SpaceMap W.obj.hom.hom) (AugAm n) h'
    let z := (sectionPairPostcomposition (AugAm n ≫ h') t hX
      (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨y.1, y.2.symm ≪≫ c⟩
    ⟨z.1, c ≪≫ z.2.symm⟩
  have hPostApp : ∀ {V₁ V₂ : Etale} (t : V₁ ⟶ V₂) (W : DMTotalSite) (y : TwistedLiftAm f' h' t' Am eAm W V₁)
      (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (ofAlgSpace W.obj.left).toSchPseudofunctor.obj T),
      (((postTw t W y).2.hom.as.app T).toNatTrans.app x) =
        (y.2.hom.as.app T).toNatTrans.app x ≫ (t.α T.as (y.1.hom.app T.as x.down.as)).hom := by
    intro V₁ V₂ t W y T x
    let n := W.obj.right
    let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace ((DM).obj n)).toSchPseudofunctor :=
      ⟨W.obj.left, SpaceMap W.obj.hom.hom, (isEtaleSpaceHom_iff _).1 W.property⟩
    let c := associator (SpaceMap W.obj.hom.hom) (AugAm n) h'
    have hz : ∀ (q : (sectionPairPresheaf (AugAm n ≫ h') V₁ hX
          (algebraicSpace_isDeligneMumford _)).obj (op U₀))
        (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (ofAlgSpace W.obj.left).toSchPseudofunctor.obj T),
        ((((sectionPairPostcomposition (AugAm n ≫ h') t hX
            (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) q).2.inv.as.app T).toNatTrans.app x) =
          (q.2.inv.as.app T).toNatTrans.app x ≫
            (t.α T.as (q.1.hom.app T.as x.down.as)).hom := fun _ _ _ => rfl
    change ((c.hom.as.app T).toNatTrans.app x ≫
      (((sectionPairPostcomposition (AugAm n ≫ h') t hX
        (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨y.1, y.2.symm ≪≫ c⟩).2.inv.as.app T).toNatTrans.app x) = _
    rw [hz]
    simp only [Iso.trans_inv, Iso.symm_inv]
    have hc : (c.hom.as.app T).toNatTrans.app x ≫ (c.inv.as.app T).toNatTrans.app x = 𝟙 _ :=
      congrArg (fun j => (j.as.app T).toNatTrans.app x) c.hom_inv_id
    simp [Category.assoc]
    rw [← Category.assoc, hc]
    exact Category.id_comp _
  have hPostNat : ∀ {V₁ V₂ : Etale} (t : V₁ ⟶ V₂) {W₁ W₂ : DMTotalSite} (r : W₁ ⟶ W₂)
      (y : TwistedLiftAm f' h' t' Am eAm W₂ V₁),
      postTw t W₁ (restrictTwistedAm f' h' t' Am eAm r y) = restrictTwistedAm f' h' t' Am eAm r (postTw t W₂ y) := by
    intro V₁ V₂ t W₁ W₂ r y
    refine relativeCechAugmentationSigma_ext (B₀ := fun φ : W₁.obj.left ⟶ V₂.V => SpaceMap φ.hom ≫ V₂.v) _ _ (Category.assoc r.hom.left y.1 t.φ) ?_
    intro T x
    apply heq_of_eq
    erw [hPostApp t W₁ (restrictTwistedAm f' h' t' Am eAm r y) T x, twistedRestrictionApp_am f' h' t' Am eAm r (postTw t W₂ y) T x,
      hPostApp t W₂ y T (((SpaceMap r.hom.left.hom).app T).toFunctor.obj x),
      twistedRestrictionApp_am f' h' t' Am eAm r y T x]
    exact Category.assoc _ _ _
  have hPostId : ∀ (V : Etale) (W : DMTotalSite) (y : TwistedLiftAm f' h' t' Am eAm W V),
      postTw (𝟙 V) W y = y := by
    intro V W y
    obtain ⟨φ, θ⟩ := y
    let n := W.obj.right
    let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace ((DM).obj n)).toSchPseudofunctor :=
      ⟨W.obj.left, SpaceMap W.obj.hom.hom, (isEtaleSpaceHom_iff _).1 W.property⟩
    let c := associator (SpaceMap W.obj.hom.hom) (AugAm n) h'
    have happ : (sectionPairPostcomposition (AugAm n ≫ h') (𝟙 V) hX
        (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨φ, θ.symm ≪≫ c⟩ =
        ⟨φ, θ.symm ≪≫ c⟩ :=
      ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
          ((sectionPairPostcomposition_laws (AugAm n ≫ h') hX
            (algebraicSpace_isDeligneMumford _)).1 V)) (op U₀))
        ⟨φ, θ.symm ≪≫ c⟩
    refine (congrArg (fun q => (⟨q.1, c ≪≫ q.2.symm⟩ : TwistedLiftAm f' h' t' Am eAm W V)) happ).trans ?_
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply Iso.ext
    simp
  have hPostComp : ∀ {V₁ V₂ V₃ : Etale} (t₁ : V₁ ⟶ V₂) (t₂ : V₂ ⟶ V₃) (W : DMTotalSite)
      (y : TwistedLiftAm f' h' t' Am eAm W V₁), postTw (t₁ ≫ t₂) W y = postTw t₂ W (postTw t₁ W y) := by
    intro V₁ V₂ V₃ t₁ t₂ W y
    let n := W.obj.right
    let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace ((DM).obj n)).toSchPseudofunctor :=
      ⟨W.obj.left, SpaceMap W.obj.hom.hom, (isEtaleSpaceHom_iff _).1 W.property⟩
    let c := associator (SpaceMap W.obj.hom.hom) (AugAm n) h'
    have happ : (sectionPairPostcomposition (AugAm n ≫ h') (t₁ ≫ t₂) hX
        (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨y.1, y.2.symm ≪≫ c⟩ =
        (sectionPairPostcomposition (AugAm n ≫ h') t₂ hX
          (algebraicSpace_isDeligneMumford _)).hom.app (op U₀)
          ((sectionPairPostcomposition (AugAm n ≫ h') t₁ hX
            (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨y.1, y.2.symm ≪≫ c⟩) :=
      ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
          ((sectionPairPostcomposition_laws (AugAm n ≫ h') hX
            (algebraicSpace_isDeligneMumford _)).2 t₁ t₂)) (op U₀))
        ⟨y.1, y.2.symm ≪≫ c⟩
    have hFFinv : ∀ (q : (sectionPairPresheaf (AugAm n ≫ h') V₂ hX
        (algebraicSpace_isDeligneMumford _)).obj (op U₀)),
        (⟨(⟨q.1, c ≪≫ q.2.symm⟩ : TwistedLiftAm f' h' t' Am eAm W V₂).1,
          (⟨q.1, c ≪≫ q.2.symm⟩ : TwistedLiftAm f' h' t' Am eAm W V₂).2.symm ≪≫ c⟩ :
          (sectionPairPresheaf (AugAm n ≫ h') V₂ hX
            (algebraicSpace_isDeligneMumford _)).obj (op U₀)) = q := by
      intro q
      obtain ⟨φ, θ⟩ := q
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply Iso.ext
      simp
    refine (congrArg (fun q => (⟨q.1, c ≪≫ q.2.symm⟩ : TwistedLiftAm f' h' t' Am eAm W V₃)) happ).trans ?_
    exact congrArg (fun q => (⟨q.1, c ≪≫ q.2.symm⟩ : TwistedLiftAm f' h' t' Am eAm W V₃))
      (congrArg ((sectionPairPostcomposition (AugAm n ≫ h') t₂ hX
        (algebraicSpace_isDeligneMumford _)).hom.app (op U₀))
        (hFFinv ((sectionPairPostcomposition (AugAm n ≫ h') t₁ hX
          (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨y.1, y.2.symm ≪≫ c⟩)).symm)
  refine ⟨{ obj := fun V => ⟨TwPresheafAm f' h' t' Am eAm V, twistedSheafAm hX f' h' t' Am eAm V⟩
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

end ArbitrarySource

end HodgeAtoms.Stack
