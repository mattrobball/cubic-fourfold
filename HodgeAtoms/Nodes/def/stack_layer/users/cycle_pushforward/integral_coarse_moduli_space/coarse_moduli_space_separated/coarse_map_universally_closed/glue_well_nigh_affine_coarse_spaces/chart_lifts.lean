module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- A chart object that exists after an étale surjective base change descends to the original
scheme. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_chart_lifts"]
theorem glue_wellNighAffine_coarseSpaces_chartLifts (X : StackInGroupoids.{u})
    {I : Type u}
    (W : I → StackInGroupoids.{u})
    (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (hf_et : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (f i))
    (hf_sep : ∀ i, IsRepresentableWith IsSeparatedHom (f i))
    (hf_stab : ∀ i, IsStabilizerPreserving (f i))
    (U : I → Scheme.{u})
    (w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i)))
    (hCompare : ∀ (i : I) (T : Scheme.{u})
      (z z' : (W i).toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj z) =
          pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj z') →
      ∀ (e : ((f i).app ⟨op T⟩).toFunctor.obj z ≅
          ((f i).app ⟨op T⟩).toFunctor.obj z'),
        ∃! d : z ≅ z',
          (((f i).app ⟨op T⟩).toFunctor.map d.hom) = e.hom)
    (M' : AlgSpace.{u})
    (g : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ M')
    (hGlue : ∀ (i j : I) (T : Scheme.{u}) (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩)
      (uⱼ : T ⟶ U j),
      (g i).hom.app (op T) (pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ)) =
          (g j).hom.app (op T) uⱼ ↔
        ∃ (zⱼ : (W j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((f i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((f j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ)
    (π' : StackInGroupoids.Hom X (ofAlgSpace M'))
    (hcomm : ∀ i,
      let gSt : StackInGroupoids.Hom (schemeStack (U i)) (ofAlgSpace M') :=
        HodgeAtoms.Stack.ofPresheafHom (g i).hom
      letI : Category (StackInGroupoids.Hom (W i) (ofAlgSpace M')) :=
        Pseudofunctor.StrongTrans.homCategory
      Nonempty ((f i).vcomp π' ≅ (w i).vcomp gSt))
    (hLocal : ∀ (i : I) (L : Scheme.{u}) (y : X.toSchPseudofunctor.obj ⟨op L⟩) (uᵢ : L ⟶ U i),
      pt M'.obj ((π'.app ⟨op L⟩).toFunctor.obj y) = (g i).hom.app (op L) uᵢ →
      ∃ (V : Scheme.{u}) (p : V ⟶ L) (_ : Etale p) (_ : Surjective p)
        (z : (W i).toSchPseudofunctor.obj ⟨op V⟩),
        Nonempty (((f i).app ⟨op V⟩).toFunctor.obj z ≅
            (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y) ∧
          pt (yoneda.obj (U i)) (((w i).app ⟨op V⟩).toFunctor.obj z) = p ≫ uᵢ) :
    ∀ (i : I) (L : Scheme.{u}) (y : X.toSchPseudofunctor.obj ⟨op L⟩) (uᵢ : L ⟶ U i),
      pt M'.obj ((π'.app ⟨op L⟩).toFunctor.obj y) = (g i).hom.app (op L) uᵢ →
      ∃ z : (W i).toSchPseudofunctor.obj ⟨op L⟩,
        ∃ _e : ((f i).app ⟨op L⟩).toFunctor.obj z ≅ y,
          pt (yoneda.obj (U i)) (((w i).app ⟨op L⟩).toFunctor.obj z) = uᵢ := by
  classical
  intro i L y uᵢ hpt
  obtain ⟨V, p, hpEt, hpSurj, z, ⟨e_z⟩, hzpt⟩ := hLocal i L y uᵢ hpt
  -- The canonical identification of the image of a pullback of `z` with a pullback of `y`.
  let κ : ∀ {S : Scheme.{u}} (a : S ⟶ V),
      ((X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj
          (((f i).app ⟨op V⟩).toFunctor.obj z)) ≅
        ((X.toSchPseudofunctor.map (a ≫ p).op.toLoc).toFunctor.obj y) :=
    fun {S} a => ((X.toSchPseudofunctor.map a.op.toLoc).toFunctor).mapIso e_z ≪≫
      (X.toSchPseudofunctor.compIso p.op a.op (a ≫ p).op op_comp.symm y).symm
  have hκhom_eq : ∀ {S : Scheme.{u}} (a : S ⟶ V), (κ a).hom =
      ((X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map e_z.hom) ≫
        (X.toSchPseudofunctor.compIso p.op a.op (a ≫ p).op op_comp.symm y).inv :=
    fun {S} a => rfl
  have hκinv_eq : ∀ {S : Scheme.{u}} (a : S ⟶ V), (κ a).inv =
      (X.toSchPseudofunctor.compIso p.op a.op (a ≫ p).op op_comp.symm y).hom ≫
        ((X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map e_z.inv) :=
    fun {S} a => rfl
  -- The canonical isomorphism between images of two pullbacks of `z` in `X`.
  let eX : ∀ {S : Scheme.{u}} (q : S ⟶ L) (a b : S ⟶ V)
      (hf₁ : a ≫ p = q) (hf₂ : b ≫ p = q),
      ((f i).app ⟨op S⟩).toFunctor.obj
          (((W i).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj z) ≅
        ((f i).app ⟨op S⟩).toFunctor.obj
          (((W i).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj z) :=
    fun {S} q a b hf₁ hf₂ => ((f i).naturalityObjIso a.op.toLoc z) ≪≫ (κ a) ≪≫
      eqToIso (congrArg (fun t : S ⟶ L => ((X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj y))
        (hf₁.trans hf₂.symm)) ≪≫ (κ b).symm ≪≫ ((f i).naturalityObjIso b.op.toLoc z).symm
  have eXhom_eq : ∀ {S : Scheme.{u}} (q : S ⟶ L) (a b : S ⟶ V)
      (hf₁ : a ≫ p = q) (hf₂ : b ≫ p = q), (eX q a b hf₁ hf₂).hom =
      ((f i).naturalityObjIso a.op.toLoc z).hom ≫ (κ a).hom ≫
        eqToHom (congrArg (fun t : S ⟶ L => ((X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj y))
          (hf₁.trans hf₂.symm)) ≫ (κ b).inv ≫
          ((f i).naturalityObjIso b.op.toLoc z).inv :=
    fun {S} q a b hf₁ hf₂ => rfl
  have eXself : ∀ {S : Scheme.{u}} (q : S ⟶ L) (a : S ⟶ V) (hf : a ≫ p = q),
      eX q a a hf hf = Iso.refl _ := by
    intro S q a hf
    ext
    have hcast : eqToHom (congrArg
        (fun t : S ⟶ L => ((X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj y))
        (hf.trans hf.symm)) = 𝟙 _ := by
      subst hf
      rfl
    rw [eXhom_eq q a a hf hf, hcast]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp, Iso.refl_hom]
  have eXcomp : ∀ {S : Scheme.{u}} (q : S ⟶ L) (a b c : S ⟶ V)
      (hf₁ : a ≫ p = q) (hf₂ : b ≫ p = q) (hf₃ : c ≫ p = q),
      eX q a b hf₁ hf₂ ≪≫ eX q b c hf₂ hf₃ = eX q a c hf₁ hf₃ := by
    intro S q a b c hf₁ hf₂ hf₃
    ext
    simp only [eXhom_eq q a b hf₁ hf₂, eXhom_eq q b c hf₂ hf₃, eXhom_eq q a c hf₁ hf₃,
      Iso.trans_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Category.comp_id,
      Category.id_comp, eqToHom_trans_assoc, eqToHom_trans]
  -- The `w`-point of a pullback of `z` is the pulled-back map to `U i`.
  have wptPull : ∀ {S : Scheme.{u}} (a : S ⟶ V),
      pt (yoneda.obj (U i)) (((w i).app ⟨op S⟩).toFunctor.obj
        (((W i).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj z)) = a ≫ (p ≫ uᵢ) := by
    intro S a
    have h1 : pt (yoneda.obj (U i)) (((w i).app ⟨op S⟩).toFunctor.obj
        (((W i).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj z)) =
        pt (yoneda.obj (U i)) (((schemeStack (U i)).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj
          (((w i).app ⟨op V⟩).toFunctor.obj z)) :=
      hom_eq (yoneda.obj (U i)) ((w i).naturalityObjIso a.op.toLoc z).hom
    have h2 : pt (yoneda.obj (U i)) (((schemeStack (U i)).toSchPseudofunctor.map
        a.op.toLoc).toFunctor.obj (((w i).app ⟨op V⟩).toFunctor.obj z)) =
        a ≫ pt (yoneda.obj (U i)) (((w i).app ⟨op V⟩).toFunctor.obj z) :=
      pt_map (yoneda.obj (U i)) a _
    rw [h1, h2, hzpt]
  -- Full faithfulness gives a unique isomorphism between any two pullbacks of `z`.
  have key : ∀ {S : Scheme.{u}} (q : S ⟶ L) (a b : S ⟶ V)
      (hf₁ : a ≫ p = q) (hf₂ : b ≫ p = q),
      ∃! d : ((W i).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj z ≅
          ((W i).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj z,
        ((f i).app ⟨op S⟩).toFunctor.map d.hom = (eX q a b hf₁ hf₂).hom :=
    fun {S} q a b hf₁ hf₂ => hCompare i S _ _ (by
      rw [wptPull a, wptPull b, ← Category.assoc, ← Category.assoc, hf₁, hf₂]) (eX q a b hf₁ hf₂)
  let homWiso : ∀ {S : Scheme.{u}} (q : S ⟶ L) (a b : S ⟶ V)
      (hf₁ : a ≫ p = q) (hf₂ : b ≫ p = q),
      ((W i).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj z ≅
        ((W i).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj z :=
    fun {S} q a b hf₁ hf₂ => (key q a b hf₁ hf₂).exists.choose
  let homW : ∀ {S : Scheme.{u}} (q : S ⟶ L) (a b : S ⟶ V)
      (hf₁ : a ≫ p = q) (hf₂ : b ≫ p = q),
      ((W i).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj z ⟶
        ((W i).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj z :=
    fun {S} q a b hf₁ hf₂ => (homWiso q a b hf₁ hf₂).hom
  have homWiso_spec : ∀ {S : Scheme.{u}} (q : S ⟶ L) (a b : S ⟶ V)
      (hf₁ : a ≫ p = q) (hf₂ : b ≫ p = q),
      ((f i).app ⟨op S⟩).toFunctor.map (homWiso q a b hf₁ hf₂).hom = (eX q a b hf₁ hf₂).hom :=
    fun {S} q a b hf₁ hf₂ => (key q a b hf₁ hf₂).exists.choose_spec
  have homWspec : ∀ {S : Scheme.{u}} (q : S ⟶ L) (a b : S ⟶ V)
      (hf₁ : a ≫ p = q) (hf₂ : b ≫ p = q),
      ((f i).app ⟨op S⟩).toFunctor.map (homW q a b hf₁ hf₂) = (eX q a b hf₁ hf₂).hom :=
    fun {S} q a b hf₁ hf₂ => homWiso_spec q a b hf₁ hf₂
  have homWuniq : ∀ {S : Scheme.{u}} (q : S ⟶ L) (a b : S ⟶ V)
      (hf₁ : a ≫ p = q) (hf₂ : b ≫ p = q)
      (d : ((W i).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj z ≅
        ((W i).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj z),
      ((f i).app ⟨op S⟩).toFunctor.map d.hom = (eX q a b hf₁ hf₂).hom →
      d.hom = homW q a b hf₁ hf₂ :=
    fun {S} q a b hf₁ hf₂ d hd =>
      congrArg Iso.hom ((key q a b hf₁ hf₂).unique hd (homWspec q a b hf₁ hf₂))
  -- The image under `f i` of a morphism between pullbacks, conjugated by naturality.
  have hκhom : ∀ {S : Scheme.{u}} (q : S ⟶ L) (a b : S ⟶ V)
      (hf₁ : a ≫ p = q) (hf₂ : b ≫ p = q)
      (φ : ((W i).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj z ⟶
        ((W i).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj z),
      ((f i).app ⟨op S⟩).toFunctor.map φ = (eX q a b hf₁ hf₂).hom →
      (Pseudofunctor.StrongTrans.mapPullHom (f i)) φ = (κ a).hom ≫
        eqToHom (congrArg (fun t : S ⟶ L => ((X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj y))
          (hf₁.trans hf₂.symm)) ≫ (κ b).inv := by
    intro S q a b hf₁ hf₂ φ hφ
    rw [(f i).mapPullHom_eq_map_iff, hφ, eXhom_eq q a b hf₁ hf₂]
    simp [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_inv, Category.assoc]
  -- Pullbacks of `κ` along a morphism are `κ` of the composite.
  have hκpull : ∀ {S S' : Scheme.{u}} (g : S' ⟶ S) (a : S ⟶ V),
      pullHom (κ a).hom g (g ≫ a) ((g ≫ a) ≫ p) rfl (Category.assoc g a p).symm =
        (κ (g ≫ a)).hom := by
    intro S S' g a
    simp only [hκhom_eq, Pseudofunctor.compIso_inv,
      Pseudofunctor.pullHom_comp _ _ g (g ≫ a) (g ≫ a) ((g ≫ a) ≫ p) rfl rfl
        (Category.assoc g a p).symm,
      Pseudofunctor.pullHom_map, Pseudofunctor.pullHom_mapComp'_inv]
  have hκinvpull : ∀ {S S' : Scheme.{u}} (g : S' ⟶ S) (a : S ⟶ V),
      pullHom (κ a).inv g ((g ≫ a) ≫ p) (g ≫ a) (Category.assoc g a p).symm rfl =
        (κ (g ≫ a)).inv := by
    intro S S' g a
    simp only [hκinv_eq, Pseudofunctor.compIso_hom]
    rw [Pseudofunctor.pullHom_comp _ _ g ((g ≫ a) ≫ p) (g ≫ a) (g ≫ a)
        (Category.assoc g a p).symm rfl rfl,
      Pseudofunctor.pullHom_mapComp'_hom, Pseudofunctor.pullHom_map]
    simp only [hκinv_eq, Pseudofunctor.compIso_hom]
  -- Pullbacks of casting identities are casting identities.
  have hcastpull : ∀ {S S' : Scheme.{u}} (g : S' ⟶ S) {t₁ t₂ : S ⟶ L} (h : t₁ = t₂)
      {gf₁ gf₂ : S' ⟶ L} (h1 : g ≫ t₁ = gf₁) (h2 : g ≫ t₂ = gf₂),
      pullHom (eqToHom (congrArg
        (fun t : S ⟶ L => ((X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj y)) h))
        g gf₁ gf₂ h1 h2 =
      eqToHom (congrArg (fun t : S' ⟶ L => ((X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj y))
        ((h1.symm.trans (congrArg (fun t => g ≫ t) h)).trans h2)) := by
    intro S S' g t₁ t₂ h gf₁ gf₂ h1 h2
    subst h h1 h2
    simp only [show eqToHom (congrArg
        (fun t : S ⟶ L => ((X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj y)) (rfl : t₁ = t₁)) =
        𝟙 _ from rfl, Pseudofunctor.pullHom_id_self, eqToHom_refl]
  -- The canonical isomorphism `eX` is compatible with pullback.
  have hCORE : ∀ {S S' : Scheme.{u}} (q : S ⟶ L) (a b : S ⟶ V)
      (hf₁ : a ≫ p = q) (hf₂ : b ≫ p = q)
      (g : S' ⟶ S) (gf₁ gf₂ : S' ⟶ V) (hgf₁ : g ≫ a = gf₁) (hgf₂ : g ≫ b = gf₂)
      (φ : ((W i).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj z ⟶
        ((W i).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj z),
      ((f i).app ⟨op S⟩).toFunctor.map φ = (eX q a b hf₁ hf₂).hom →
      ((f i).app ⟨op S'⟩).toFunctor.map (pullHom φ g gf₁ gf₂ hgf₁ hgf₂) =
        (eX (g ≫ q) gf₁ gf₂ (by rw [← hgf₁, Category.assoc, hf₁])
          (by rw [← hgf₂, Category.assoc, hf₂])).hom := by
    intro S S' q a b hf₁ hf₂ g gf₁ gf₂ hgf₁ hgf₂ φ hφ
    subst hgf₁ hgf₂
    have step1 : (Pseudofunctor.StrongTrans.mapPullHom (f i)) (pullHom φ g (g ≫ a) (g ≫ b) rfl rfl) =
        (κ (g ≫ a)).hom ≫
          eqToHom (congrArg (fun t : S' ⟶ L => ((X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj y))
            (((Category.assoc g a p).trans (congrArg (fun t => g ≫ t) (hf₁.trans hf₂.symm))).trans
              (Category.assoc g b p).symm)) ≫ (κ (g ≫ b)).inv := by
      rw [(f i).mapPullHom_pullHom, hκhom q a b hf₁ hf₂ φ hφ,
        Pseudofunctor.pullHom_comp _ _ g (g ≫ a) ((g ≫ a) ≫ p) (g ≫ b) rfl
          (Category.assoc g a p).symm rfl,
        Pseudofunctor.pullHom_comp _ _ g ((g ≫ a) ≫ p) ((g ≫ b) ≫ p) (g ≫ b)
          (Category.assoc g a p).symm (Category.assoc g b p).symm rfl,
        hκpull g a, hκinvpull g b,
        hcastpull g (hf₁.trans hf₂.symm) (Category.assoc g a p).symm (Category.assoc g b p).symm]
    have step2 : ((f i).app ⟨op S'⟩).toFunctor.map (pullHom φ g (g ≫ a) (g ≫ b) rfl rfl) =
        ((f i).naturalityObjIso (g ≫ a).op.toLoc z).hom ≫
          (Pseudofunctor.StrongTrans.mapPullHom (f i)) (pullHom φ g (g ≫ a) (g ≫ b) rfl rfl) ≫
          ((f i).naturalityObjIso (g ≫ b).op.toLoc z).inv := by
      rw [(f i).mapPullHom_def]
      simp [Category.assoc]
    rw [step2, step1, eXhom_eq (g ≫ q) (g ≫ a) (g ≫ b) (by rw [Category.assoc, hf₁])
      (by rw [Category.assoc, hf₂])]
    simp [Category.assoc]
  -- The étale surjective map `p` is an fppf covering.
  have hmem : Presieve.ofArrows (fun _ : Unit => V) (fun _ => p) ∈ Scheme.fppfPrecoverage L := by
    show Presieve.ofArrows (fun _ : Unit => V) (fun _ => p) ∈
      Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) L
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun t => ?_, fun _ => ⟨?_, ?_⟩⟩
    · obtain ⟨x, hx⟩ := hpSurj.surj t
      exact ⟨(), x, hx⟩
    · exact (Etale.iff_flat_and_formallyUnramified).1 hpEt |>.1
    · exact (Etale.iff_flat_and_formallyUnramified).1 hpEt |>.2.2
  have hcov : Sieve.ofArrows (fun _ : Unit => V) (fun _ => p) ∈ Scheme.fppfTopology L :=
    Precoverage.generate_mem_toGrothendieck hmem
  -- The descent datum for `W i` along `p` given by `z` and `homW`.
  have hEqW := Pseudofunctor.isEquivalence_toDescentData (F := (W i).toSchPseudofunctor)
    (f := fun _ : Unit => p) hcov
  have hessW : ((W i).toSchPseudofunctor.toDescentData (fun _ : Unit => p)).EssSurj := by
    have := hEqW
    infer_instance
  let D : (W i).toSchPseudofunctor.DescentData (fun _ : Unit => p) :=
    { obj := fun _ => z
      hom := fun Y q _ _ a b hf₁ hf₂ => homW q a b hf₁ hf₂
      pullHom_hom := by
        intro Y' Y g q q' hq i₁ i₂ a b hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
        haveI : IsIso (homW q a b hf₁ hf₂) := Iso.isIso_hom (homWiso q a b hf₁ hf₂)
        haveI : IsIso (pullHom (homW q a b hf₁ hf₂) g gf₁ gf₂ hgf₁ hgf₂) := by
          rw [Pseudofunctor.pullHom_eq_compIso]
          infer_instance
        have h := homWuniq q' gf₁ gf₂ (by rw [← hgf₁, Category.assoc, hf₁, hq])
          (by rw [← hgf₂, Category.assoc, hf₂, hq])
          (asIso (pullHom (homW q a b hf₁ hf₂) g gf₁ gf₂ hgf₁ hgf₂)) (by
            rw [CategoryTheory.asIso_hom]
            exact hCORE q a b hf₁ hf₂ g gf₁ gf₂ hgf₁ hgf₂ (homW q a b hf₁ hf₂)
              (homWspec q a b hf₁ hf₂))
        exact h
      hom_self := by
        intro Y q i₁ a ha
        have h := homWuniq q a a ha ha (Iso.refl _) (by rw [eXself q a ha]; simp)
        exact h.symm
      hom_comp := by
        intro Y q i₁ i₂ i₃ a b c hf₁ hf₂ hf₃
        have h := homWuniq q a c hf₁ hf₃ (homWiso q a b hf₁ hf₂ ≪≫ homWiso q b c hf₂ hf₃) (by
          rw [Iso.trans_hom, Functor.map_comp, homWiso_spec q a b hf₁ hf₂,
            homWiso_spec q b c hf₂ hf₃, ← Iso.trans_hom, eXcomp q a b c hf₁ hf₂ hf₃])
        exact h }
  obtain ⟨z0, ⟨α⟩⟩ := hessW.mem_essImage D
  let β : ((W i).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z0 ≅ z :=
    ⟨α.hom.hom (), α.inv.hom (), congrArg (fun φ => φ.hom ()) α.hom_inv_id,
      congrArg (fun φ => φ.hom ()) α.inv_hom_id⟩
  have hαcomm : ∀ {S : Scheme.{u}} (q : S ⟶ L) (a b : S ⟶ V)
      (hf₁ : a ≫ p = q) (hf₂ : b ≫ p = q),
      ((W i).toSchPseudofunctor.map a.op.toLoc).toFunctor.map β.hom ≫ homW q a b hf₁ hf₂ =
        ((W i).toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁])).inv.toNatTrans.app z0 ≫
        ((W i).toSchPseudofunctor.mapComp' p.op.toLoc b.op.toLoc q.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₂])).hom.toNatTrans.app z0 ≫
        ((W i).toSchPseudofunctor.map b.op.toLoc).toFunctor.map β.hom := by
    intro S q a b hf₁ hf₂
    have hβhom : β.hom = α.hom.hom () := rfl
    have hDhom : D.hom (i₁ := ()) (i₂ := ()) q a b hf₁ hf₂ = homW q a b hf₁ hf₂ := rfl
    rw [hβhom, ← hDhom]
    have htoDesc : ((Pseudofunctor.toDescentData (W i).toSchPseudofunctor
        (fun _ : Unit => p)).obj z0).hom (i₁ := ()) (i₂ := ()) q a b hf₁ hf₂ =
        ((W i).toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁])).inv.toNatTrans.app z0 ≫
        ((W i).toSchPseudofunctor.mapComp' p.op.toLoc b.op.toLoc q.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₂])).hom.toNatTrans.app z0 := rfl
    simp only [← Category.assoc]
    rw [← htoDesc]
    exact α.hom.comm (i₁ := ()) (i₂ := ()) q a b hf₁ hf₂
  -- The isomorphism between the pullbacks of `f i z0` and `y` along `p`.
  set φpIso : ((X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
        (((f i).app ⟨op L⟩).toFunctor.obj z0)) ≅
      ((X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y) :=
    ((f i).naturalityObjIso p.op.toLoc z0).symm ≪≫
      ((f i).app ⟨op V⟩).toFunctor.mapIso β ≪≫ e_z with hφpIsoDef
  -- Changing the factorization in a composition comparison along an equality.
  have hψcast : ∀ {S : Scheme.{u}} (a : S ⟶ V) {t : S ⟶ L} (h : a ≫ p = t),
      ((X.toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc (a ≫ p).op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).inv.toNatTrans.app y) ≫
        eqToHom (congrArg (fun t : S ⟶ L => ((X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj y)) h) =
      ((X.toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc t.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h])).inv.toNatTrans.app y) := by
    intro S a t h
    subst h
    rw [show eqToHom (congrArg
        (fun t : S ⟶ L => ((X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj y)) rfl) = 𝟙 _
        from rfl, Category.comp_id]
  -- The two ways to compare `f i z0` pulled back along `q` with `y` pulled back along `q` agree.
  have hδa : ∀ {S : Scheme.{u}} (q : S ⟶ L) (a : S ⟶ V) (hf : a ≫ p = q),
      ((f i).app ⟨op S⟩).toFunctor.map
        (((W i).toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf])).hom.toNatTrans.app z0 ≫
          ((W i).toSchPseudofunctor.map a.op.toLoc).toFunctor.map β.hom) ≫
        (((f i).naturalityObjIso a.op.toLoc z).hom ≫ (κ a).hom) ≫
          eqToHom (congrArg (fun t : S ⟶ L => ((X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj y))
            hf) =
      (((f i).naturalityObjIso q.op.toLoc z0).hom ≫
        ((X.toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf])).hom.toNatTrans.app
          (((f i).app ⟨op L⟩).toFunctor.obj z0)) ≫
        ((X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φpIso.hom) ≫
        ((X.toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf])).inv.toNatTrans.app y)) := by
    intro S q a hf
    have hc := (f i).naturalityObjIso_hom_comp' p.op.toLoc a.op.toLoc q.op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf]) z0
    have hc2 : ((f i).naturalityObjIso q.op.toLoc z0).hom ≫
        ((X.toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf])).hom.toNatTrans.app
          (((f i).app ⟨op L⟩).toFunctor.obj z0)) =
        ((f i).app ⟨op S⟩).toFunctor.map
          (((W i).toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf])).hom.toNatTrans.app z0) ≫
        ((f i).naturalityObjIso a.op.toLoc (((W i).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z0)).hom ≫
        ((X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map
          (((f i).naturalityObjIso p.op.toLoc z0).hom)) := by
      rw [hc]
      simp [Category.assoc]
    simp only [← Category.assoc]
    rw [hc2]
    simp only [Functor.map_comp, Category.assoc,
      Pseudofunctor.StrongTrans.naturalityObjIso_hom_naturality_assoc, hκhom_eq,
      Pseudofunctor.compIso_inv]
    have hmid : ((X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map
          (((f i).app ⟨op V⟩).toFunctor.map β.hom)) ≫
          ((X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map e_z.hom) =
        ((X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map
          (((f i).naturalityObjIso p.op.toLoc z0).hom)) ≫
          ((X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map
            (((f i).naturalityObjIso p.op.toLoc z0).inv ≫
              ((f i).app ⟨op V⟩).toFunctor.map β.hom ≫ e_z.hom)) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      simp [Category.assoc]
    rw [hψcast a hf, hφpIsoDef]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    rw [← Category.assoc ((X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map
          (((f i).app ⟨op V⟩).toFunctor.map β.hom))
        ((X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map e_z.hom)
        ((X.toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf])).inv.toNatTrans.app y), hmid]
    simp only [Category.assoc]
  have hδeq : ∀ {S : Scheme.{u}} (q : S ⟶ L) (a b : S ⟶ V)
      (hf₁ : a ≫ p = q) (hf₂ : b ≫ p = q),
      ((f i).app ⟨op S⟩).toFunctor.map
        (((W i).toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁])).hom.toNatTrans.app z0 ≫
          ((W i).toSchPseudofunctor.map a.op.toLoc).toFunctor.map β.hom) ≫
        (((f i).naturalityObjIso a.op.toLoc z).hom ≫ (κ a).hom) ≫
          eqToHom (congrArg (fun t : S ⟶ L => ((X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj y))
            hf₁) =
      ((f i).app ⟨op S⟩).toFunctor.map
        (((W i).toSchPseudofunctor.mapComp' p.op.toLoc b.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₂])).hom.toNatTrans.app z0 ≫
          ((W i).toSchPseudofunctor.map b.op.toLoc).toFunctor.map β.hom) ≫
        (((f i).naturalityObjIso b.op.toLoc z).hom ≫ (κ b).hom) ≫
          eqToHom (congrArg (fun t : S ⟶ L => ((X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj y))
            hf₂) := by
    intro S q a b hf₁ hf₂
    have hβ : ((((W i).toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁])).hom.toNatTrans.app z0 ≫
        ((W i).toSchPseudofunctor.map a.op.toLoc).toFunctor.map β.hom) ≫ homW q a b hf₁ hf₂) =
      (((W i).toSchPseudofunctor.mapComp' p.op.toLoc b.op.toLoc q.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₂])).hom.toNatTrans.app z0 ≫
        ((W i).toSchPseudofunctor.map b.op.toLoc).toFunctor.map β.hom) := by
      rw [Category.assoc, hαcomm q a b hf₁ hf₂]
      simp [Category.assoc]
    simp only [Functor.map_comp]
    have hF := congrArg ((f i).app ⟨op S⟩).toFunctor.map hβ
    simp only [Functor.map_comp, homWspec] at hF
    rw [← hF, eXhom_eq q a b hf₁ hf₂]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Category.comp_id,
      Category.id_comp, eqToHom_trans_assoc, eqToHom_trans]
  -- Descend the isomorphism `φpIso` to `X` along `p` using that `X` is a stack.
  have hEqX := Pseudofunctor.isEquivalence_toDescentData (F := X.toSchPseudofunctor)
    (f := fun _ : Unit => p) hcov
  have hfullX : (X.toSchPseudofunctor.toDescentData (fun _ : Unit => p)).Full := hEqX.full
  have hfaithX : (X.toSchPseudofunctor.toDescentData (fun _ : Unit => p)).Faithful :=
    hEqX.faithful
  have Ψiso : (X.toSchPseudofunctor.toDescentData (fun _ : Unit => p)).obj
        (((f i).app ⟨op L⟩).toFunctor.obj z0) ≅
      (X.toSchPseudofunctor.toDescentData (fun _ : Unit => p)).obj y :=
    Pseudofunctor.DescentData.isoMk (fun _ => φpIso) (by
      intro S q i₁ i₂ a b hf₁ hf₂
      show ((X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φpIso.hom) ≫
          (((X.toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁])).inv.toNatTrans.app y) ≫
            ((X.toSchPseudofunctor.mapComp' p.op.toLoc b.op.toLoc q.op.toLoc
              (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₂])).hom.toNatTrans.app y)) =
        ((((X.toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁])).inv.toNatTrans.app
          (((f i).app ⟨op L⟩).toFunctor.obj z0)) ≫
          ((X.toSchPseudofunctor.mapComp' p.op.toLoc b.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₂])).hom.toNatTrans.app
          (((f i).app ⟨op L⟩).toFunctor.obj z0))) ≫
          ((X.toSchPseudofunctor.map b.op.toLoc).toFunctor.map φpIso.hom))
      have h3 : (((f i).naturalityObjIso q.op.toLoc z0).hom ≫
          ((X.toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁])).hom.toNatTrans.app
            (((f i).app ⟨op L⟩).toFunctor.obj z0)) ≫
          ((X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φpIso.hom) ≫
          ((X.toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁])).inv.toNatTrans.app y)) =
        (((f i).naturalityObjIso q.op.toLoc z0).hom ≫
          ((X.toSchPseudofunctor.mapComp' p.op.toLoc b.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₂])).hom.toNatTrans.app
            (((f i).app ⟨op L⟩).toFunctor.obj z0)) ≫
          ((X.toSchPseudofunctor.map b.op.toLoc).toFunctor.map φpIso.hom) ≫
          ((X.toSchPseudofunctor.mapComp' p.op.toLoc b.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₂])).inv.toNatTrans.app y)) :=
        (hδa q a hf₁).symm.trans ((hδeq q a b hf₁ hf₂).trans (hδa q b hf₂))
      have h4 := (cancel_epi (((f i).naturalityObjIso q.op.toLoc z0).hom)).mp h3
      calc ((X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φpIso.hom) ≫
            (((X.toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
              (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁])).inv.toNatTrans.app y) ≫
              ((X.toSchPseudofunctor.mapComp' p.op.toLoc b.op.toLoc q.op.toLoc
                (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₂])).hom.toNatTrans.app y))
          = ((X.toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
              (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁])).inv.toNatTrans.app
              (((f i).app ⟨op L⟩).toFunctor.obj z0)) ≫
            ((((X.toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
              (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁])).hom.toNatTrans.app
              (((f i).app ⟨op L⟩).toFunctor.obj z0)) ≫
              (((X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φpIso.hom) ≫
                ((X.toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
                  (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁])).inv.toNatTrans.app y))) ≫
              ((X.toSchPseudofunctor.mapComp' p.op.toLoc b.op.toLoc q.op.toLoc
                (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₂])).hom.toNatTrans.app y)) := by
            simp [Category.assoc]
        _ = ((((X.toSchPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
              (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁])).inv.toNatTrans.app
              (((f i).app ⟨op L⟩).toFunctor.obj z0)) ≫
              ((X.toSchPseudofunctor.mapComp' p.op.toLoc b.op.toLoc q.op.toLoc
                (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₂])).hom.toNatTrans.app
                (((f i).app ⟨op L⟩).toFunctor.obj z0))) ≫
              ((X.toSchPseudofunctor.map b.op.toLoc).toFunctor.map φpIso.hom)) := by
            rw [h4]
            simp [Category.assoc])
  obtain ⟨e0hom, he0hom⟩ := hfullX.map_surjective Ψiso.hom
  obtain ⟨e0inv, he0inv⟩ := hfullX.map_surjective Ψiso.inv
  have e0 : ((f i).app ⟨op L⟩).toFunctor.obj z0 ≅ y := ⟨e0hom, e0inv,
    hfaithX.map_injective (by simp [he0hom, he0inv]),
    hfaithX.map_injective (by simp [he0inv, he0hom])⟩
  refine ⟨z0, e0, ?_⟩
  -- The point of `z0` in `U i` is `uᵢ`, by uniqueness of amalgamation for the yoneda sheaf.
  have hppull : p ≫ pt (yoneda.obj (U i)) (((w i).app ⟨op L⟩).toFunctor.obj z0) = p ≫ uᵢ := by
    have stepA : p ≫ pt (yoneda.obj (U i)) (((w i).app ⟨op L⟩).toFunctor.obj z0) =
        pt (yoneda.obj (U i)) (((w i).app ⟨op V⟩).toFunctor.obj
          (((W i).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z0)) := by
      have h1 : pt (yoneda.obj (U i)) (((w i).app ⟨op V⟩).toFunctor.obj
          (((W i).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z0)) =
          pt (yoneda.obj (U i)) (((schemeStack (U i)).toSchPseudofunctor.map
            p.op.toLoc).toFunctor.obj (((w i).app ⟨op L⟩).toFunctor.obj z0)) :=
        hom_eq (yoneda.obj (U i)) ((w i).naturalityObjIso p.op.toLoc z0).hom
      have h2 : pt (yoneda.obj (U i)) (((schemeStack (U i)).toSchPseudofunctor.map
          p.op.toLoc).toFunctor.obj (((w i).app ⟨op L⟩).toFunctor.obj z0)) =
          p ≫ pt (yoneda.obj (U i)) (((w i).app ⟨op L⟩).toFunctor.obj z0) :=
        pt_map (yoneda.obj (U i)) p _
      rw [h1, h2]
    rw [stepA, hom_eq (yoneda.obj (U i)) (((w i).app ⟨op V⟩).toFunctor.map β.hom), hzpt]
  have hSheaf : Presieve.IsSheafFor (yoneda.obj (U i))
      (Presieve.ofArrows (fun _ : Unit => V) (fun _ => p)) := by
    have hsh : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj (U i)) :=
      GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
    exact hsh.isSheafFor_of_mem_precoverage hmem
  have hcomp : Presieve.Arrows.Compatible (P := yoneda.obj (U i))
      (π := fun _ : Unit => p) (fun _ => p ≫ uᵢ) := by
    intro j₁ j₂ S f₁ f₂ h
    show f₁ ≫ (p ≫ uᵢ) = f₂ ≫ (p ≫ uᵢ)
    rw [← Category.assoc, ← Category.assoc, h]
  obtain ⟨t, -, htUniq⟩ := hSheaf hcomp.familyOfElements hcomp.familyOfElements_compatible
  have hAmal0 : hcomp.familyOfElements.IsAmalgamation
      (pt (yoneda.obj (U i)) (((w i).app ⟨op L⟩).toFunctor.obj z0)) :=
    (Presieve.FamilyOfElements.isAmalgamation_iff_ofArrows (P := yoneda.obj (U i))
      (π := fun _ : Unit => p) (x := hcomp.familyOfElements)
      (t := pt (yoneda.obj (U i)) (((w i).app ⟨op L⟩).toFunctor.obj z0))).2
      (fun j => hppull.trans (hcomp.familyOfElements_ofArrows_mk j).symm)
  have hAmal2 : hcomp.familyOfElements.IsAmalgamation uᵢ :=
    (Presieve.FamilyOfElements.isAmalgamation_iff_ofArrows (P := yoneda.obj (U i))
      (π := fun _ : Unit => p) (x := hcomp.familyOfElements) (t := uᵢ)).2
      (fun j => (hcomp.familyOfElements_ofArrows_mk j).symm)
  exact (htUniq _ hAmal0).trans (htUniq _ hAmal2).symm

end HodgeAtoms.Stack
