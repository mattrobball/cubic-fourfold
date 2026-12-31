module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointFibre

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

local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom
local notation "Aug" => relativeCechSourceAugmentation hS f hf a
local notation "Aug'" => relativeCechSourceAugmentation hS' f' hf' a'
local notation "ObjectAug" => relativeCechEtaleObjectAugmentation hS f hf a
local notation "ObjectAug'" => relativeCechEtaleObjectAugmentation hS' f' hf' a'

local notation "J" => etaleTopology X.toSchPseudofunctor
local notation "J'" => etaleTopology X'.toSchPseudofunctor
local notation "Etale" => AlgebraicSpaceEtaleObject X.toSchPseudofunctor
local notation "Etale'" => AlgebraicSpaceEtaleObject X'.toSchPseudofunctor

/-- Pure bicategorical pasting cancellation used to match a lifted 2-fibre-product
comparison with the composed étale lift 2-cell. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.0.HodgeAtoms.Stack.bicat_paste_cancel"]
private theorem bicat_paste_cancel {B : Type*} [Bicategory B]
    {W P Q U V X' X : B}
    (L : W ⟶ P) (E : Bicategory.Equivalence Q P)
    (fstP : P ⟶ V) (sndP : P ⟶ U)
    (vv : V ⟶ X) (p₀ : U ⟶ X') (h' : X' ⟶ X)
    (commP : fstP ≫ vv ≅ sndP ≫ (p₀ ≫ h'))
    (m : W ⟶ Q) (rBase : Q ⟶ U) (l₁ : Q ⟶ V)
    (Amap : W ⟶ V) (Bmap : W ⟶ U)
    (hm : m ≅ L ≫ E.inv)
    (hRbase : rBase ≅ E.hom ≫ sndP)
    (hl₁ : l₁ ≅ E.hom ≫ fstP)
    (eA : L ≫ fstP ≅ Amap) (eB : L ≫ sndP ≅ Bmap)
    (θ : Amap ≫ vv ≅ Bmap ≫ (p₀ ≫ h'))
    (hPasting : eA.hom ▷ vv ≫ θ.hom =
      (α_ L fstP vv).hom ≫ L ◁ commP.hom ≫ (α_ L sndP (p₀ ≫ h')).inv ≫ eB.hom ▷ (p₀ ≫ h')) :
    let eM_fst : m ≫ l₁ ≅ Amap :=
      whiskerLeftIso m hl₁ ≪≫ whiskerRightIso hm (E.hom ≫ fstP) ≪≫
      associator L E.inv (E.hom ≫ fstP) ≪≫
      whiskerLeftIso L ((associator E.inv E.hom fstP).symm ≪≫
        whiskerRightIso E.counit fstP ≪≫ leftUnitor fstP) ≪≫ eA
    let eM_snd : m ≫ rBase ≅ Bmap :=
      whiskerLeftIso m hRbase ≪≫ whiskerRightIso hm (E.hom ≫ sndP) ≪≫
      associator L E.inv (E.hom ≫ sndP) ≪≫
      whiskerLeftIso L ((associator E.inv E.hom sndP).symm ≪≫
        whiskerRightIso E.counit sndP ≪≫ leftUnitor sndP) ≪≫ eB
    let l₂ : l₁ ≫ vv ≅ (rBase ≫ p₀) ≫ h' :=
      whiskerRightIso hl₁ vv ≪≫ associator E.hom fstP vv ≪≫
      whiskerLeftIso E.hom commP ≪≫ (associator E.hom sndP (p₀ ≫ h')).symm ≪≫
      whiskerRightIso hRbase.symm (p₀ ≫ h') ≪≫ (associator rBase p₀ h').symm
    whiskerRight (whiskerRight eM_snd.inv p₀ ≫ (associator m rBase p₀).hom) h' ≫
      (associator m (rBase ≫ p₀) h').hom ≫
      whiskerLeft m l₂.inv ≫
      (associator m l₁ vv).inv ≫
      whiskerRight eM_fst.hom vv =
      (associator Bmap p₀ h').hom ≫ θ.inv := by
  intro eM_fst eM_snd l₂
  have hPasting' :
      (associator L sndP (p₀ ≫ h')).hom ≫
        whiskerLeft L commP.inv ≫
        (associator L fstP vv).inv ≫
        whiskerRight eA.hom vv =
      whiskerRight eB.hom (p₀ ≫ h') ≫ θ.inv := by
    have hp := congrArg (fun z => (associator L sndP (p₀ ≫ h')).hom ≫
        whiskerLeft L commP.inv ≫ (associator L fstP vv).inv ≫ z ≫ θ.inv) hPasting
    simpa [Category.assoc] using hp
  have hStep1 :
      whiskerRight (whiskerRight eM_snd.inv p₀) h' ≫
        whiskerRight (associator m rBase p₀).hom h' ≫
        (associator m (rBase ≫ p₀) h').hom ≫
        whiskerLeft m (associator rBase p₀ h').hom =
      (associator Bmap p₀ h').hom ≫ whiskerRight eM_snd.inv (p₀ ≫ h') ≫
        (associator m rBase (p₀ ≫ h')).hom := by
    rw [← Bicategory.associator_naturality_left_assoc]
    congr 1
    rw [Bicategory.pentagon]
  have hR1 :
      whiskerRight (whiskerLeft m hRbase.inv) (p₀ ≫ h') ≫
        (associator m rBase (p₀ ≫ h')).hom ≫
        whiskerLeft m (whiskerRight hRbase.hom (p₀ ≫ h')) =
      (associator m (E.hom ≫ sndP) (p₀ ≫ h')).hom := by
    rw [Bicategory.associator_naturality_middle_assoc, ← Bicategory.whiskerLeft_comp,
      ← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.comp_id]
  have hL1 :
      whiskerLeft m (whiskerRight hl₁.inv vv) ≫
        (associator m l₁ vv).inv ≫
        whiskerRight (whiskerLeft m hl₁.hom) vv =
      (associator m (E.hom ≫ fstP) vv).inv := by
    rw [← Bicategory.associator_inv_naturality_middle, ← Bicategory.whiskerLeft_comp_assoc,
      ← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.id_comp]
  have hSlide (α : E.hom ≫ sndP ≫ (p₀ ≫ h') ⟶ E.hom ≫ fstP ≫ vv) :
      whiskerRight (whiskerRight hm.inv (E.hom ≫ sndP)) (p₀ ≫ h') ≫
        (associator m (E.hom ≫ sndP) (p₀ ≫ h')).hom ≫
        whiskerLeft m ((associator E.hom sndP (p₀ ≫ h')).hom ≫ α ≫ (associator E.hom fstP vv).inv) ≫
        (associator m (E.hom ≫ fstP) vv).inv ≫
        whiskerRight (whiskerRight hm.hom (E.hom ≫ fstP)) vv =
      (associator (L ≫ E.inv) (E.hom ≫ sndP) (p₀ ≫ h')).hom ≫
        whiskerLeft (L ≫ E.inv) ((associator E.hom sndP (p₀ ≫ h')).hom ≫ α ≫ (associator E.hom fstP vv).inv) ≫
        (associator (L ≫ E.inv) (E.hom ≫ fstP) vv).inv := by
    rw [Bicategory.associator_naturality_left_assoc, ← Bicategory.whisker_exchange_assoc,
      ← Bicategory.associator_inv_naturality_left, ← Bicategory.comp_whiskerRight_assoc,
      Iso.inv_hom_id, Bicategory.id_whiskerRight, Category.id_comp]
  have hInner :
      whiskerRight ((leftUnitor sndP).inv ≫ whiskerRight E.counit.inv sndP ≫
        (associator E.inv E.hom sndP).hom) (p₀ ≫ h') ≫
      (associator E.inv (E.hom ≫ sndP) (p₀ ≫ h')).hom ≫
      whiskerLeft E.inv ((associator E.hom sndP (p₀ ≫ h')).hom ≫
        whiskerLeft E.hom commP.inv ≫ (associator E.hom fstP vv).inv) ≫
      (associator E.inv (E.hom ≫ fstP) vv).inv ≫
      whiskerRight ((associator E.inv E.hom fstP).inv ≫
        whiskerRight E.counit.hom fstP ≫ (leftUnitor fstP).hom) vv =
      commP.inv := by
    have hPent1 :
        whiskerRight (associator E.inv E.hom sndP).hom (p₀ ≫ h') ≫
          (associator E.inv (E.hom ≫ sndP) (p₀ ≫ h')).hom ≫
          whiskerLeft E.inv (associator E.hom sndP (p₀ ≫ h')).hom =
        (associator (E.inv ≫ E.hom) sndP (p₀ ≫ h')).hom ≫
          (associator E.inv E.hom (sndP ≫ (p₀ ≫ h'))).hom := by
      rw [Bicategory.pentagon]
    have hPent2 :
        whiskerLeft E.inv (associator E.hom fstP vv).inv ≫
          (associator E.inv (E.hom ≫ fstP) vv).inv ≫
          whiskerRight (associator E.inv E.hom fstP).inv vv =
        (associator E.inv E.hom (fstP ≫ vv)).inv ≫
          (associator (E.inv ≫ E.hom) fstP vv).inv := by
      rw [← Bicategory.pentagon_inv]
    have hMid :
        (associator E.inv E.hom (sndP ≫ (p₀ ≫ h'))).hom ≫
          whiskerLeft E.inv (whiskerLeft E.hom commP.inv) ≫
          (associator E.inv E.hom (fstP ≫ vv)).inv =
        whiskerLeft (E.inv ≫ E.hom) commP.inv := by
      rw [← Category.assoc, ← Bicategory.associator_naturality_right, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hId (f : sndP ≫ (p₀ ≫ h') ⟶ fstP ≫ vv) :
        whiskerRight (leftUnitor sndP).inv (p₀ ≫ h') ≫
          (associator (𝟙 _) sndP (p₀ ≫ h')).hom ≫
          whiskerLeft (𝟙 _) f ≫
          (associator (𝟙 _) fstP vv).inv ≫
          whiskerRight (leftUnitor fstP).hom vv = f := by
      have h1 : whiskerRight (leftUnitor sndP).inv (p₀ ≫ h') ≫
          (associator (𝟙 _) sndP (p₀ ≫ h')).hom = (leftUnitor (sndP ≫ (p₀ ≫ h'))).inv := by
        have h2' : (associator (𝟙 _) sndP (p₀ ≫ h')).inv ≫
            whiskerRight (leftUnitor sndP).hom (p₀ ≫ h') =
            (leftUnitor (sndP ≫ (p₀ ≫ h'))).hom := by
          rw [Bicategory.leftUnitor_comp]
        rw [← cancel_mono (leftUnitor (sndP ≫ (p₀ ≫ h'))).hom, Iso.inv_hom_id, ← h2',
          Category.assoc, Iso.hom_inv_id_assoc, ← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
          Bicategory.id_whiskerRight]
      have h2 : (associator (𝟙 _) fstP vv).inv ≫ whiskerRight (leftUnitor fstP).hom vv =
          (leftUnitor (fstP ≫ vv)).hom := by
        rw [Bicategory.leftUnitor_comp]
      rw [reassoc_of% h1, h2, Bicategory.leftUnitor_naturality, Iso.inv_hom_id_assoc]
    simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% hPent1, reassoc_of% hPent2, reassoc_of% hMid,
      Bicategory.associator_naturality_left_assoc, ← Bicategory.whisker_exchange_assoc,
      ← Bicategory.associator_inv_naturality_left_assoc, ← Bicategory.comp_whiskerRight_assoc,
      Iso.inv_hom_id, Bicategory.id_whiskerRight, Category.id_comp]
    exact hId commP.inv
  have hOuter :
      whiskerRight (whiskerLeft L (leftUnitor sndP).inv) (p₀ ≫ h') ≫
      whiskerRight (whiskerLeft L (whiskerRight E.counit.inv sndP)) (p₀ ≫ h') ≫
      whiskerRight (whiskerLeft L (associator E.inv E.hom sndP).hom) (p₀ ≫ h') ≫
      whiskerRight (associator L E.inv (E.hom ≫ sndP)).inv (p₀ ≫ h') ≫
      (associator (L ≫ E.inv) (E.hom ≫ sndP) (p₀ ≫ h')).hom ≫
      whiskerLeft (L ≫ E.inv) (associator E.hom sndP (p₀ ≫ h')).hom ≫
      whiskerLeft (L ≫ E.inv) (whiskerLeft E.hom commP.inv) ≫
      whiskerLeft (L ≫ E.inv) (associator E.hom fstP vv).inv ≫
      (associator (L ≫ E.inv) (E.hom ≫ fstP) vv).inv ≫
      whiskerRight (associator L E.inv (E.hom ≫ fstP)).hom vv ≫
      whiskerRight (whiskerLeft L (associator E.inv E.hom fstP).inv) vv ≫
      whiskerRight (whiskerLeft L (whiskerRight E.counit.hom fstP)) vv ≫
      whiskerRight (whiskerLeft L (leftUnitor fstP).hom) vv =
      (associator L sndP (p₀ ≫ h')).hom ≫
        whiskerLeft L commP.inv ≫ (associator L fstP vv).inv := by
    have h1 :
        whiskerRight (whiskerLeft L (leftUnitor sndP).inv) (p₀ ≫ h') ≫
        whiskerRight (whiskerLeft L (whiskerRight E.counit.inv sndP)) (p₀ ≫ h') ≫
        whiskerRight (whiskerLeft L (associator E.inv E.hom sndP).hom) (p₀ ≫ h') =
        whiskerRight (whiskerLeft L ((leftUnitor sndP).inv ≫
          whiskerRight E.counit.inv sndP ≫ (associator E.inv E.hom sndP).hom)) (p₀ ≫ h') := by
      simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight]
    have h2 :
        whiskerRight (whiskerLeft L (associator E.inv E.hom fstP).inv) vv ≫
        whiskerRight (whiskerLeft L (whiskerRight E.counit.hom fstP)) vv ≫
        whiskerRight (whiskerLeft L (leftUnitor fstP).hom) vv =
        whiskerRight (whiskerLeft L ((associator E.inv E.hom fstP).inv ≫
          whiskerRight E.counit.hom fstP ≫ (leftUnitor fstP).hom)) vv := by
      simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight]
    have h3 :
        whiskerLeft (L ≫ E.inv) (associator E.hom sndP (p₀ ≫ h')).hom ≫
        whiskerLeft (L ≫ E.inv) (whiskerLeft E.hom commP.inv) ≫
        whiskerLeft (L ≫ E.inv) (associator E.hom fstP vv).inv =
        whiskerLeft (L ≫ E.inv) ((associator E.hom sndP (p₀ ≫ h')).hom ≫
          whiskerLeft E.hom commP.inv ≫ (associator E.hom fstP vv).inv) := by
      simp only [Bicategory.whiskerLeft_comp]
    rw [reassoc_of% h1, reassoc_of% h3, h2]
    let mid : (E.hom ≫ sndP) ≫ (p₀ ≫ h') ⟶ (E.hom ≫ fstP) ≫ vv :=
      (associator E.hom sndP (p₀ ≫ h')).hom ≫
        whiskerLeft E.hom commP.inv ≫ (associator E.hom fstP vv).inv
    change whiskerRight (whiskerLeft L ((leftUnitor sndP).inv ≫
        whiskerRight E.counit.inv sndP ≫ (associator E.inv E.hom sndP).hom)) (p₀ ≫ h') ≫
      whiskerRight (associator L E.inv (E.hom ≫ sndP)).inv (p₀ ≫ h') ≫
      (associator (L ≫ E.inv) (E.hom ≫ sndP) (p₀ ≫ h')).hom ≫
      whiskerLeft (L ≫ E.inv) mid ≫
      (associator (L ≫ E.inv) (E.hom ≫ fstP) vv).inv ≫
      whiskerRight (associator L E.inv (E.hom ≫ fstP)).hom vv ≫
      whiskerRight (whiskerLeft L ((associator E.inv E.hom fstP).inv ≫
        whiskerRight E.counit.hom fstP ≫ (leftUnitor fstP).hom)) vv =
      (associator L sndP (p₀ ≫ h')).hom ≫
        whiskerLeft L commP.inv ≫ (associator L fstP vv).inv
    have hInner' :
        whiskerRight ((leftUnitor sndP).inv ≫
          whiskerRight E.counit.inv sndP ≫ (associator E.inv E.hom sndP).hom) (p₀ ≫ h') ≫
        (associator E.inv (E.hom ≫ sndP) (p₀ ≫ h')).hom ≫
        whiskerLeft E.inv mid ≫
        (associator E.inv (E.hom ≫ fstP) vv).inv ≫
        whiskerRight ((associator E.inv E.hom fstP).inv ≫
          whiskerRight E.counit.hom fstP ≫ (leftUnitor fstP).hom) vv =
        commP.inv := by
      simpa only [mid, Bicategory.whiskerLeft_comp, Category.assoc] using hInner
    rw [← hInner']
    generalize mid = M
    -- Push `(associator L sndP (p₀ ≫ h')).hom` to the left and `(associator L fstP vv).inv` to the right.
    symm
    simp only [Bicategory.whiskerLeft_comp, Category.assoc]
    rw [← Bicategory.associator_naturality_middle_assoc,
      ← Bicategory.pentagon_inv_hom_hom_hom_hom_assoc,
      ← Bicategory.associator_naturality_right_assoc,
      ← Bicategory.pentagon_inv_hom_hom_hom_inv_assoc,
      ← Bicategory.associator_naturality_middle_assoc,
      Iso.hom_inv_id, Category.comp_id]
    simp only [Bicategory.whiskerLeft_comp]
  have hGoal :
      whiskerRight eM_snd.inv (p₀ ≫ h') ≫
        (associator m rBase (p₀ ≫ h')).hom ≫
        whiskerLeft m (whiskerRight hRbase.hom (p₀ ≫ h')) ≫
        whiskerLeft m (associator E.hom sndP (p₀ ≫ h')).hom ≫
        whiskerLeft m (whiskerLeft E.hom commP.inv) ≫
        whiskerLeft m (associator E.hom fstP vv).inv ≫
        whiskerLeft m (whiskerRight hl₁.inv vv) ≫
        (associator m l₁ vv).inv ≫
        whiskerRight eM_fst.hom vv =
      whiskerRight eB.inv (p₀ ≫ h') ≫
        (associator L sndP (p₀ ≫ h')).hom ≫
        whiskerLeft L commP.inv ≫
        (associator L fstP vv).inv ≫
        whiskerRight eA.hom vv := by
    simp only [eM_snd, eM_fst, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
      Bicategory.whiskerRightIso_inv, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% hR1]
    have hL1' := reassoc_of% hL1
    have hSlide' := hSlide (whiskerLeft E.hom commP.inv)
    simp only [Bicategory.whiskerLeft_comp, Category.assoc] at hSlide'
    rw [hL1', reassoc_of% hSlide', reassoc_of% hOuter]
  simp only [l₂, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerRightIso_inv,
    Bicategory.whiskerLeftIso_inv, Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hStep1, hGoal, hPasting', ← Bicategory.comp_whiskerRight_assoc,
    Iso.inv_hom_id, Bicategory.id_whiskerRight, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Helper closing the sigma equality of `relativeCechEtaleLift` from the bicategorical
pasting cancellation identity. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.0.HodgeAtoms.Stack.relativeCechSquareLift_eq_of_paste"]
private theorem relativeCechSquareLift_eq_of_paste
    {D' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (W : SimplicialSpaceEtaleSite D')
    (augW : (ofAlgSpace W.obj.left).toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
    (V : Etale) (V' : Etale')
    (pl : Σ u : W.obj.left ⟶ V.V, augW ≫ h' ≅ SpaceMap u.hom ≫ V.v)
    (m : W.obj.left ⟶ V'.V)
    (l₁ : V'.V ⟶ V.V)
    (l₂ : SpaceMap l₁.hom ≫ V.v ≅ V'.v ≫ h')
    (kcomp : augW ≅ SpaceMap m.hom ≫ V'.v)
    (eM_fst : SpaceMap m.hom ≫ SpaceMap l₁.hom ≅ SpaceMap pl.1.hom)
    (hmain :
      (whiskerRightIso kcomp h' ≪≫
        associator (SpaceMap m.hom) V'.v h' ≪≫
        whiskerLeftIso (SpaceMap m.hom) l₂.symm ≪≫
        (associator (SpaceMap m.hom) (SpaceMap l₁.hom) V.v).symm).hom ≫
        whiskerRight eM_fst.hom V.v = pl.2.hom) :
    pl =
      ⟨m ≫ l₁,
        whiskerRightIso kcomp h' ≪≫
          associator (SpaceMap m.hom) V'.v h' ≪≫
          whiskerLeftIso (SpaceMap m.hom) l₂.symm ≪≫
          (associator (SpaceMap m.hom) (SpaceMap l₁.hom) V.v).symm ≪≫
          whiskerRightIso (show SpaceMap (m.hom ≫ l₁.hom) ≅ SpaceMap m.hom ≫ SpaceMap l₁.hom from
            CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} m.hom l₁.hom).symm V.v⟩ := by
  have hmap_eq : m ≫ l₁ = pl.1 := by
    apply ObjectProperty.hom_ext
    ext T y
    have eComp : SpaceMap (m.hom ≫ l₁.hom) ≅ SpaceMap pl.1.hom :=
      (show SpaceMap (m.hom ≫ l₁.hom) ≅ SpaceMap m.hom ≫ SpaceMap l₁.hom from
        CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} m.hom l₁.hom) ≪≫ eM_fst
    exact Pseudofunctor.ofPresheaf.eq_of_hom (X := T)
      ((eComp.hom.as.app ⟨T⟩).toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv T).symm y))
  have hIsoEq :
      (show SpaceMap (m.hom ≫ l₁.hom) ≅ SpaceMap m.hom ≫ SpaceMap l₁.hom from
        CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} m.hom l₁.hom) ≪≫ eM_fst =
      eqToIso (congrArg (fun u : W.obj.left ⟶ V.V => SpaceMap u.hom) hmap_eq) := by
    apply Iso.ext
    ext T y
    exact Subsingleton.elim _ _
  have hCancel :
      whiskerRight (eqToIso (congrArg (fun u : W.obj.left ⟶ V.V => SpaceMap u.hom) hmap_eq.symm)).hom V.v =
        whiskerRight eM_fst.inv V.v ≫
        whiskerRight (show SpaceMap (m.hom ≫ l₁.hom) ≅ SpaceMap m.hom ≫ SpaceMap l₁.hom from
          CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} m.hom l₁.hom).inv V.v := by
    have h1 := congrArg (fun i => whiskerRight i.inv V.v) hIsoEq
    have h2 : (eqToIso (congrArg (fun u : W.obj.left ⟶ V.V => SpaceMap u.hom) hmap_eq)).inv =
        (eqToIso (congrArg (fun u : W.obj.left ⟶ V.V => SpaceMap u.hom) hmap_eq.symm)).hom := rfl
    rw [h2, Iso.trans_inv, Bicategory.comp_whiskerRight] at h1
    exact h1.symm
  have hcell :
      (whiskerRightIso kcomp h' ≪≫
        associator (SpaceMap m.hom) V'.v h' ≪≫
        whiskerLeftIso (SpaceMap m.hom) l₂.symm ≪≫
        (associator (SpaceMap m.hom) (SpaceMap l₁.hom) V.v).symm ≪≫
        whiskerRightIso (show SpaceMap (m.hom ≫ l₁.hom) ≅ SpaceMap m.hom ≫ SpaceMap l₁.hom from
          CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} m.hom l₁.hom).symm V.v).hom =
      pl.2.hom ≫ whiskerRight (eqToIso (congrArg (fun u : W.obj.left ⟶ V.V => SpaceMap u.hom) hmap_eq.symm)).hom V.v := by
    rw [hCancel, ← hmain]
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, Category.assoc, ← Bicategory.comp_whiskerRight_assoc,
      Iso.hom_inv_id, Bicategory.id_whiskerRight, Category.id_comp]
  have hEq : ∀ (u₁ u₂ : W.obj.left ⟶ V.V) (hu : u₁ = u₂)
      (α₁ : augW ≫ h' ≅ SpaceMap u₁.hom ≫ V.v)
      (α₂ : augW ≫ h' ≅ SpaceMap u₂.hom ≫ V.v),
      α₂.hom = α₁.hom ≫ whiskerRight (eqToIso (congrArg (fun u : W.obj.left ⟶ V.V => SpaceMap u.hom) hu)).hom V.v →
      (⟨u₁, α₁⟩ : Σ u : W.obj.left ⟶ V.V, augW ≫ h' ≅ SpaceMap u.hom ≫ V.v) = ⟨u₂, α₂⟩ := by
    rintro u₁ _ rfl α₁ α₂ h
    simp only [eqToIso_refl, Iso.refl_hom, Bicategory.id_whiskerRight, Category.comp_id] at h
    exact congrArg (Sigma.mk u₁) (Iso.ext h.symm)
  exact hEq pl.1 (m ≫ l₁) hmap_eq.symm pl.2 _ hcell

set_option backward.isDefEq.respectTransparency false in
/-- On a degree-`n` étale cover of an object `W₀` of the primed total site, the
restriction of any twisted lift over `W₀` factors as
`relativeCechSquareComposeLift` through the 2-fibre product of an étale atlas
of `X'` with `V` over `X`. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.0.HodgeAtoms.Stack.relativeCechSquareTwistedLift_locally_factor"]
theorem relativeCechSquareTwistedLift_locally_factor
    (W₀ : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f' a'.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2)))
    (V : Etale)
    (t : Σ φ : W₀.obj.left ⟶ V.V, ObjectAug' W₀ ≫ h' ≅ SpaceMap φ.hom ≫ V.v) :
    let D' := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' a'.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2)
    let n := W₀.obj.right
    let W₀' : AlgebraicSpaceEtaleObject (ofAlgSpace (D'.obj n)).toSchPseudofunctor :=
      ⟨W₀.obj.left, SpaceMap W₀.obj.hom.hom, (isEtaleSpaceHom_iff _).1 W₀.property⟩
    ∃ (W₁ : AlgebraicSpaceEtaleObject (ofAlgSpace (D'.obj n)).toSchPseudofunctor)
      (f₁ : W₁ ⟶ W₀')
      (eW₀ : (SimplicialSpaceEtaleSite.degreeInclusion D' n).obj W₀' ≅ W₀)
      (V' : Etale')
      (k' : relativeCechEtaleLift hS' f' hf' a'
        ((SimplicialSpaceEtaleSite.degreeInclusion D' n).obj W₁) V')
      (l : ((sectionPairFunctor h' hX hX').obj V).obj.obj (op V')),
      Sieve.ofArrows (fun _ : Unit => W₁) (fun _ => f₁) ∈
        etaleTopology (ofAlgSpace (D'.obj n)).toSchPseudofunctor W₀' ∧
      let W := (SimplicialSpaceEtaleSite.degreeInclusion D' n).obj W₁
      let r : W ⟶ W₀ := (SimplicialSpaceEtaleSite.degreeInclusion D' n).map f₁ ≫ eW₀.hom
      relativeCechEtaleLiftRestrict hS' f' hf' a' r
          (whiskerRightIso (relativeCechEtaleAugmentationNaturality hS' f' hf' a' r) h' ≪≫
            associator (SpaceMap r.hom.left.hom) (ObjectAug' W₀) h')
          t =
        relativeCechSquareComposeLift hX hX' hS' f' hf' h' a' W V V' k' l := by
  intro D' n W₀'
  let hDn' := algebraicSpace_isDeligneMumford (D'.obj n)
  let g_n := relativeCechSourceAugmentation hS' f' hf' a' n
  obtain ⟨U₀, p₀, hp₀Et, _, π₀, R₀, hW₁, f₁, _, hcov, _, s₀, _, _⟩ :=
    sectionPairLocalCoverLifting g_n hX' hDn' W₀'
  let V₀ : Etale' := ⟨AlgSpace.ofScheme.obj U₀, p₀, hp₀Et⟩
  let W₁ : AlgebraicSpaceEtaleObject (ofAlgSpace (D'.obj n)).toSchPseudofunctor :=
    ⟨⟨R₀.space, R₀.isAlgebraicSpace⟩,
      Pseudofunctor.StrongTrans.vcomp
        (show StackInGroupoids.Hom (ofAlgSpace ⟨R₀.space, R₀.isAlgebraicSpace⟩) (ofAlgSpace W₀'.V) from
          SpaceMap (R₀.toBase ≫ π₀.a))
        W₀'.v, hW₁⟩
  have hW₀_eq : (SimplicialSpaceEtaleSite.degreeInclusion D' n).obj W₀' = W₀ := by
    have hgen : ∀ (Z : SimplicialSpaceEtaleSite D'),
        (SimplicialSpaceEtaleSite.degreeInclusion D' Z.obj.right).obj
          ⟨Z.obj.left, SpaceMap Z.obj.hom.hom, (isEtaleSpaceHom_iff _).1 Z.property⟩ = Z := by
      rintro ⟨⟨left, right, hom⟩, prop⟩
      apply ObjectProperty.FullSubcategory.ext
      dsimp only [SimplicialSpaceEtaleSite.degreeInclusion, simplicialSpaceEtaleSite_degreeInclusion]
      congr 1
    exact hgen W₀
  let eW₀ : (SimplicialSpaceEtaleSite.degreeInclusion D' n).obj W₀' ≅ W₀ := eqToIso hW₀_eq
  let W : SimplicialSpaceEtaleSite D' := (SimplicialSpaceEtaleSite.degreeInclusion D' n).obj W₁
  let r : W ⟶ W₀ := (SimplicialSpaceEtaleSite.degreeInclusion D' n).map f₁ ≫ eW₀.hom
  have hW₁_iso : ∃ eW₁ : W₁ ≅ ⟨W.obj.left, SpaceMap W.obj.hom.hom,
      (isEtaleSpaceHom_iff _).1 W.property⟩, EtaleSiteHom.φ eW₁.hom = 𝟙 W₁.V := by
    obtain ⟨φw, hφw, ew, hew⟩ := (algebraicSpace_etaleSite_comparison (D'.obj n)).1 W₁
    have hφ : W.obj.hom = φw := by
      apply ObjectProperty.hom_ext
      ext T y
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (X := T)
        ((ew.hom.iso.hom.as.app (LocallyDiscrete.mk T)).toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv T).symm y))
      rw [hew] at h
      exact h
    subst hφ
    exact ⟨ew, hew⟩
  obtain ⟨eW₁, heW₁⟩ := hW₁_iso
  have hW₁_v : SpaceMap W.obj.hom.hom ≅ W₁.v := by
    have h1 : SpaceMap (EtaleSiteHom.φ eW₁.hom).hom ≫ SpaceMap W.obj.hom.hom ≅ W₁.v :=
      eW₁.hom.iso.symm
    have hid : 𝟙 (ofAlgSpace W₁.V).toSchPseudofunctor ≅ SpaceMap (EtaleSiteHom.φ eW₁.hom).hom :=
      (CategoryTheory.Pseudofunctor.ofPresheafMapId.{u + 1} W₁.V.obj).symm ≪≫
        eqToIso (congrArg (fun u : W₁.V ⟶ W₁.V => SpaceMap u.hom) heW₁.symm)
    exact (leftUnitor (SpaceMap W.obj.hom.hom)).symm ≪≫
      whiskerRightIso hid (SpaceMap W.obj.hom.hom) ≪≫ h1
  let k₀ : relativeCechEtaleLift hS' f' hf' a' W V₀ :=
    ⟨s₀.1, whiskerRightIso hW₁_v g_n ≪≫ s₀.2.symm⟩
  let pl := relativeCechEtaleLiftRestrict hS' f' hf' a' r
    (whiskerRightIso (relativeCechEtaleAugmentationNaturality hS' f' hf' a' r) h' ≪≫
      associator (SpaceMap r.hom.left.hom) (ObjectAug' W₀) h')
    t
  obtain ⟨R, hR⟩ := V.isEtale.2.2 U₀ (p₀ ≫ h')
  let V'Space : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
  have hR_et : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale)
      (show StackInGroupoids.Hom (ofAlgSpace V'Space) (ofAlgSpace V₀.V) from
        SpaceMap R.toBase) := by
    have h1 := isEtaleSpaceHom_comp_etaleAtlas (S := V'Space) (C := V₀.V)
      R.toBase hR (𝟙 (yoneda.obj U₀)) (EtaleAtlas.of_isIso (𝟙 (yoneda.obj U₀)))
    rw [Category.comp_id] at h1
    exact (isEtaleSpaceHom_iff _).1 h1
  let V' : Etale' :=
    ⟨V'Space, SpaceMap R.toBase ≫ p₀, compositionRepresentableEtale _ p₀ hR_et hp₀Et⟩
  let E : Bicategory.Equivalence (ofAlgSpace V'Space).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} V.v (p₀ ≫ h')) :=
    R.bicategoricalEquivalence
  let fstP := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.v (p₀ ≫ h')
  let sndP := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} V.v (p₀ ≫ h')
  let l₁ : V'.V ⟶ V.V := ObjectProperty.homMk (homOfStrongTrans (E.hom ≫ fstP))
  have hl₁ : SpaceMap l₁.hom ≅ E.hom ≫ fstP :=
    mapNatTransHomOfStrongTransIso (E.hom ≫ fstP)
  have hRbase : SpaceMap R.toBase ≅ E.hom ≫ sndP := by
    have hEq : R.toBase = homOfStrongTrans (E.hom ≫ sndP) := by ext T y; rfl
    exact eqToIso (congrArg (fun m => SpaceMap m) hEq) ≪≫
      mapNatTransHomOfStrongTransIso (E.hom ≫ sndP)
  let l₂ : SpaceMap l₁.hom ≫ V.v ≅ V'.v ≫ h' :=
    whiskerRightIso hl₁ V.v ≪≫
    associator E.hom fstP V.v ≪≫
    whiskerLeftIso E.hom (twoFibreProductComm.{u, u + 1} V.v (p₀ ≫ h')) ≪≫
    (associator E.hom sndP (p₀ ≫ h')).symm ≪≫
    whiskerRightIso hRbase.symm (p₀ ≫ h') ≪≫
    (associator (SpaceMap R.toBase) p₀ h').symm
  let l : ((sectionPairFunctor h' hX hX').obj V).obj.obj (op V') := ⟨l₁, l₂⟩
  let Amap : (ofAlgSpace W.obj.left).toSchPseudofunctor ⟶ (ofAlgSpace V.V).toSchPseudofunctor :=
    SpaceMap pl.1.hom
  let Bmap : (ofAlgSpace W.obj.left).toSchPseudofunctor ⟶ (schemeStack U₀).toSchPseudofunctor :=
    SpaceMap k₀.liftedMap.hom
  let θ : Amap ≫ V.v ≅ Bmap ≫ (p₀ ≫ h') :=
    pl.2.symm ≪≫ whiskerRightIso k₀.comparison h' ≪≫ associator Bmap p₀ h'
  obtain ⟨L, eA, eB, hPasting⟩ := (twoFibreProduct_universal.{u, u + 1, u, u + 1} V.v (p₀ ≫ h')
    (ofAlgSpace W.obj.left).toSchPseudofunctor).1 Amap Bmap θ
  let m : W.obj.left ⟶ V'.V := ObjectProperty.homMk (homOfStrongTrans (L ≫ E.inv))
  have hm : SpaceMap m.hom ≅ L ≫ E.inv :=
    mapNatTransHomOfStrongTransIso (L ≫ E.inv)
  let eM_fst : SpaceMap m.hom ≫ SpaceMap l₁.hom ≅ Amap :=
    whiskerLeftIso (SpaceMap m.hom) hl₁ ≪≫
    whiskerRightIso hm (E.hom ≫ fstP) ≪≫
    associator L E.inv (E.hom ≫ fstP) ≪≫
    whiskerLeftIso L ((associator E.inv E.hom fstP).symm ≪≫
      whiskerRightIso E.counit fstP ≪≫ leftUnitor fstP) ≪≫ eA
  let eM_snd : SpaceMap m.hom ≫ SpaceMap R.toBase ≅ Bmap :=
    whiskerLeftIso (SpaceMap m.hom) hRbase ≪≫
    whiskerRightIso hm (E.hom ≫ sndP) ≪≫
    associator L E.inv (E.hom ≫ sndP) ≪≫
    whiskerLeftIso L ((associator E.inv E.hom sndP).symm ≪≫
      whiskerRightIso E.counit sndP ≪≫ leftUnitor sndP) ≪≫ eB
  let k' : relativeCechEtaleLift hS' f' hf' a' W V' :=
    ⟨m, k₀.comparison ≪≫ whiskerRightIso eM_snd.symm p₀ ≪≫
      associator (SpaceMap m.hom) (SpaceMap R.toBase) p₀⟩
  refine ⟨W₁, f₁, eW₀, V', k', l, hcov, ?_⟩
  dsimp only
  rw [relativeCechSquareComposeLift_def]
  have hPaste_eq := bicat_paste_cancel L E fstP sndP V.v p₀ h'
    (twoFibreProductComm.{u, u + 1} V.v (p₀ ≫ h'))
    (SpaceMap m.hom) (SpaceMap R.toBase) (SpaceMap l₁.hom) Amap Bmap
    hm hRbase hl₁ eA eB θ hPasting
  have hθinv : whiskerRight k₀.comparison.hom h' ≫ (associator Bmap p₀ h').hom ≫ θ.inv =
      pl.2.hom := by
    dsimp [θ]
    simp [Category.assoc]
  have hmain :
      (whiskerRightIso k'.comparison h' ≪≫
        associator (SpaceMap m.hom) V'.v h' ≪≫
        whiskerLeftIso (SpaceMap m.hom) l₂.symm ≪≫
        (associator (SpaceMap m.hom) (SpaceMap l₁.hom) V.v).symm).hom ≫
        whiskerRight eM_fst.hom V.v = pl.2.hom := by
    rw [← hθinv]
    have h1 : whiskerRight k'.comparison.hom h' =
        whiskerRight k₀.comparison.hom h' ≫
          whiskerRight (whiskerRight eM_snd.inv p₀ ≫
            (associator (SpaceMap m.hom) (SpaceMap R.toBase) p₀).hom) h' :=
      Bicategory.comp_whiskerRight k₀.comparison.hom
        (whiskerRight eM_snd.inv p₀ ≫ (associator (SpaceMap m.hom) (SpaceMap R.toBase) p₀).hom) h'
    change (whiskerRight k'.comparison.hom h' ≫
        (associator (SpaceMap m.hom) (SpaceMap R.toBase ≫ p₀) h').hom ≫
        whiskerLeft (SpaceMap m.hom) l₂.inv ≫
        (associator (SpaceMap m.hom) (SpaceMap l₁.hom) V.v).inv) ≫
        whiskerRight eM_fst.hom V.v = _
    rw [h1]
    simp only [Category.assoc]
    exact congrArg (whiskerRight k₀.comparison.hom h' ≫ ·) hPaste_eq
  exact relativeCechSquareLift_eq_of_paste h' W (ObjectAug' W) V V' pl m l₁ l₂ k'.comparison eM_fst hmain

end Square

end HodgeAtoms.Stack
