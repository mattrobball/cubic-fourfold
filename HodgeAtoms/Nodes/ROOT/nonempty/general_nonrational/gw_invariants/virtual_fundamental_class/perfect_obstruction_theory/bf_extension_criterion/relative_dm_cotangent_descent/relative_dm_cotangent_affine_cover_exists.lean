module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine_cover
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_to_source
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

universe u

local notation "schMap" => HodgeAtoms.Stack.ofPresheafHom

/-- The first projection compatibility of the chart lift of a representing
atlas into the 2-fibre product. -/
private noncomputable def chartLiftFst {F G : SchPseudofunctor.{u}} {f : F ⟶ G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor ⟶ G} (R : SpaceRep f t)
    (π : EtalePresentation R.space) :
    ((schMap π.a ≫ R.bicategoricalEquivalence.hom) ≫
        (TauCeti.Stack.twoFiberProduct.swap f t).equivalenceOfIsEquivalence.hom) ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t f ≅
    schMap (yoneda.map (yoneda.preimage (π.a ≫ R.toBase))) :=
  (Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.swapCompFst _ _)) ≪≫
    (Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ R.bicategoricalEquivalenceToBase) ≪≫
    ((Pseudofunctor.ofPresheafMapComp _ _).symm ≪≫
      eqToIso (congrArg schMap (yoneda.map_preimage _).symm))

/-- The second projection compatibility of the chart lift. -/
private noncomputable def chartLiftSnd {G : SchPseudofunctor.{u}} {U T : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor ⟶ G}
    {t : (schemeStack T).toSchPseudofunctor ⟶ G} (R : SpaceRep a t)
    (π : EtalePresentation R.space) :
    ((schMap π.a ≫ R.bicategoricalEquivalence.hom) ≫
        (TauCeti.Stack.twoFiberProduct.swap a t).equivalenceOfIsEquivalence.hom) ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} t a ≅
    schMap (yoneda.map (yoneda.preimage (π.a ≫ R.toSource))) :=
  (Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.swapCompSnd _ _)) ≪≫
    (Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ R.bicategoricalEquivalenceToSource) ≪≫
    ((Pseudofunctor.ofPresheafMapComp _ _).symm ≪≫
      eqToIso (congrArg schMap (yoneda.map_preimage _).symm))

/-- The chart lift of a representing atlas is representable étale. -/
private theorem chartLiftRepEtale {F G : SchPseudofunctor.{u}} {f : F ⟶ G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor ⟶ G} (R : SpaceRep f t)
    (π : EtalePresentation R.space) :
    IsRepresentableWith (HoldsViaSome @Etale)
      ((schMap π.a ≫ R.bicategoricalEquivalence.hom) ≫
        (TauCeti.Stack.twoFiberProduct.swap f t).equivalenceOfIsEquivalence.hom) := by
  have hαrep : IsRepresentableWith (HoldsViaSome @Etale) (schMap π.a) := by
    let Y : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
    let φ : AlgSpace.ofScheme.obj π.U ⟶ Y := ObjectProperty.homMk π.a
    have hφ : IsEtaleSpaceHom φ := isEtaleSpaceHom_of_etaleAtlas φ π.isEtaleAtlas
    exact (isEtaleSpaceHom_iff φ).mp hφ
  have step1 : IsRepresentableWith (HoldsViaSome @Etale)
      (schMap π.a ≫ R.bicategoricalEquivalence.hom) :=
    (isRepresentableWith_vcomp_equivalence_hom_iff _ R.bicategoricalEquivalence _).mp
      hαrep
  exact (isRepresentableWith_vcomp_equivalence_hom_iff _
    (TauCeti.Stack.twoFiberProduct.swap f t).equivalenceOfIsEquivalence _).mp step1

/-- A map into a 2-fibre product is isomorphic to the lift of its two projections
when the cell is built from the projection compatibilities by pasting. -/
private def liftIsoOfSquare {F G X H K : SchPseudofunctor.{u}} (α₁ : F ⟶ X) (f : X ⟶ H)
    (β : G ⟶ H) (a : K ⟶ F) (b : K ⟶ G)
    (ψ : K ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} (α₁ ≫ f) β)
    (e1 : a ≅ ψ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (α₁ ≫ f) β)
    (e2 : b ≅ ψ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (α₁ ≫ f) β) :
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (α₁ ≫ f) β a b
      ((Bicategory.associator a α₁ f).symm ≪≫
        (Bicategory.associator a α₁ f ≪≫ Bicategory.whiskerRightIso e1 (α₁ ≫ f) ≪≫
          Bicategory.associator ψ _ (α₁ ≫ f) ≪≫
          Bicategory.whiskerLeftIso ψ
            (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (α₁ ≫ f) β) ≪≫
          (Bicategory.associator ψ _ β).symm ≪≫
          Bicategory.whiskerRightIso e2.symm β)) ≅ ψ := by
  refine TauCeti.Stack.twoFiberProduct.isoMk _ _
    (TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _ ≪≫ e1)
    (TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _ ≪≫ e2) ?_
  rw [TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.comp_whiskerRight]
  simp [Category.assoc]

/-- Abstract bicategorical coherence for postcomposing a 2-fibre-product lift with the
canonical base-change map along the first leg. -/
private theorem liftCompFstChange_coh {B : Type*} [Bicategory B]
    {K F G X H P₁ P₂ : B}
    (α₁ : F ⟶ X) (f : X ⟶ H) (β : G ⟶ H) (u : K ⟶ F) (v : K ⟶ G)
    (fst₁ : P₁ ⟶ F) (snd₁ : P₁ ⟶ G) (fst₂ : P₂ ⟶ X) (snd₂ : P₂ ⟶ G)
    (Φ : P₁ ⟶ P₂) (L : K ⟶ P₁) (L' : K ⟶ P₂)
    (iso₁ : fst₁ ≫ (α₁ ≫ f) ≅ snd₁ ≫ β)
    (iso₂ : fst₂ ≫ f ≅ snd₂ ≫ β)
    (θ : u ≫ (α₁ ≫ f) ≅ v ≫ β)
    (cFΦ : Φ ≫ fst₂ ≅ fst₁ ≫ α₁)
    (cSΦ : Φ ≫ snd₂ ≅ snd₁)
    (cFL : L ≫ fst₁ ≅ u)
    (cSL : L ≫ snd₁ ≅ v)
    (cFL' : L' ≫ fst₂ ≅ u ≫ α₁)
    (cSL' : L' ≫ snd₂ ≅ v)
    (hΦ : Φ ◁ iso₂.hom = (α_ Φ fst₂ f).inv ≫ cFΦ.hom ▷ f ≫ (α_ fst₁ α₁ f ≪≫ iso₁).hom ≫
      cSΦ.inv ▷ β ≫ (α_ Φ snd₂ β).hom)
    (hL : L ◁ iso₁.hom = (α_ L fst₁ (α₁ ≫ f)).inv ≫ cFL.hom ▷ (α₁ ≫ f) ≫
      θ.hom ≫ cSL.inv ▷ β ≫ (α_ L snd₁ β).hom)
    (hL' : L' ◁ iso₂.hom = (α_ L' fst₂ f).inv ≫ cFL'.hom ▷ f ≫ (α_ u α₁ f ≪≫ θ).hom ≫
      cSL'.inv ▷ β ≫ (α_ L' snd₂ β).hom) :
    (α_ L Φ fst₂ ≪≫ Bicategory.whiskerLeftIso L cFΦ ≪≫
        (α_ L fst₁ α₁).symm ≪≫ Bicategory.whiskerRightIso cFL α₁ ≪≫ cFL'.symm).hom ▷ f ≫
      (α_ L' fst₂ f).hom ≫ L' ◁ iso₂.hom ≫ (α_ L' snd₂ β).inv =
    (α_ (L ≫ Φ) fst₂ f).hom ≫ (L ≫ Φ) ◁ iso₂.hom ≫ (α_ (L ≫ Φ) snd₂ β).inv ≫
      (α_ L Φ snd₂ ≪≫ Bicategory.whiskerLeftIso L cSΦ ≪≫ cSL ≪≫ cSL'.symm).hom ▷ β := by
  have hTail :
      L ◁ (cSΦ.inv ▷ β) ≫ L ◁ (α_ Φ snd₂ β).hom ≫
        (α_ L Φ (snd₂ ≫ β)).inv ≫ (α_ (L ≫ Φ) snd₂ β).inv ≫
        (α_ L Φ snd₂).hom ▷ β ≫ (L ◁ cSΦ.hom) ▷ β ≫ cSL.hom ▷ β ≫ cSL'.inv ▷ β =
      (α_ L snd₁ β).inv ≫ cSL.hom ▷ β ≫ cSL'.inv ▷ β := by
    rw [Bicategory.pentagon_hom_inv_inv_inv_inv_assoc L Φ snd₂ β]
    rw [← Bicategory.comp_whiskerRight_assoc, Iso.inv_hom_id, Bicategory.id_whiskerRight,
      Category.id_comp]
    rw [Bicategory.associator_inv_naturality_middle_assoc L cSΦ.inv β]
    rw [← Bicategory.comp_whiskerRight_assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
      Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight, Category.id_comp]
  have hHead :
      (α_ (L ≫ Φ) fst₂ f).hom ≫ (α_ L Φ (fst₂ ≫ f)).hom ≫ L ◁ (α_ Φ fst₂ f).inv ≫
        L ◁ (cFΦ.hom ▷ f) ≫ L ◁ (α_ fst₁ α₁ f).hom ≫
        (α_ L fst₁ (α₁ ≫ f)).inv ≫ cFL.hom ▷ (α₁ ≫ f) =
      (α_ L Φ fst₂).hom ▷ f ≫ (L ◁ cFΦ.hom) ▷ f ≫ (α_ L fst₁ α₁).inv ▷ f ≫
        (cFL.hom ▷ α₁) ▷ f ≫ (α_ u α₁ f).hom := by
    rw [Bicategory.pentagon_hom_hom_inv_hom_hom_assoc L Φ fst₂ f,
      ← Bicategory.associator_naturality_middle_assoc L cFΦ.hom f,
      Bicategory.pentagon_hom_hom_inv_inv_hom_assoc L fst₁ α₁ f,
      ← Bicategory.associator_naturality_left cFL.hom α₁ f]
  have hLHS :
      (α_ L Φ fst₂ ≪≫ Bicategory.whiskerLeftIso L cFΦ ≪≫
          (α_ L fst₁ α₁).symm ≪≫ Bicategory.whiskerRightIso cFL α₁ ≪≫ cFL'.symm).hom ▷ f ≫
        (α_ L' fst₂ f).hom ≫ L' ◁ iso₂.hom ≫ (α_ L' snd₂ β).inv =
      (α_ L Φ fst₂).hom ▷ f ≫ (L ◁ cFΦ.hom) ▷ f ≫ (α_ L fst₁ α₁).inv ▷ f ≫
        (cFL.hom ▷ α₁) ▷ f ≫ (α_ u α₁ f).hom ≫ θ.hom ≫ cSL'.inv ▷ β := by
    rw [hL']
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc,
      Category.comp_id]
    rw [← Bicategory.comp_whiskerRight_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Bicategory.comp_whiskerRight]
  rw [hLHS, Bicategory.comp_whiskerLeft, hΦ]
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [hTail, hL]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Bicategory.comp_whiskerRight_assoc cSL.inv cSL.hom β, Iso.inv_hom_id,
    Bicategory.id_whiskerRight, Category.id_comp]
  rw [reassoc_of% hHead]

/-- The canonical base-change morphism `F ×_H G ⟶ X ×_H G` along `α₁ : F ⟶ X`. -/
private noncomputable def fstChange {F G X H : SchPseudofunctor.{u}}
    (α₁ : F ⟶ X) (f : X ⟶ H) (β : G ⟶ H) :
    TauCeti.Stack.twoFiberProduct.{u + 1, u} (α₁ ≫ f) β ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f β :=
  TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f β
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (α₁ ≫ f) β ≫ α₁)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (α₁ ≫ f) β)
    (Bicategory.associator
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (α₁ ≫ f) β) α₁ f ≪≫
      TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (α₁ ≫ f) β)

/-- Postcomposing a lift into `F ×_H G` with the canonical base-change map
`F ×_H G ⟶ X ×_H G` along `α₁ : F ⟶ X` agrees with the direct lift into `X ×_H G`. -/
private noncomputable def liftCompFstChangeIso {F G X H K : SchPseudofunctor.{u}}
    (α₁ : F ⟶ X) (f : X ⟶ H) (β : G ⟶ H) (u : K ⟶ F) (v : K ⟶ G)
    (θ : u ≫ (α₁ ≫ f) ≅ v ≫ β) :
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (α₁ ≫ f) β u v θ ≫ fstChange α₁ f β ≅
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f β (u ≫ α₁) v
        (Bicategory.associator u α₁ f ≪≫ θ) := by
  let θΦ := Bicategory.associator
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (α₁ ≫ f) β) α₁ f ≪≫
    TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (α₁ ≫ f) β
  let θ' := Bicategory.associator u α₁ f ≪≫ θ
  let Φ : TauCeti.Stack.twoFiberProduct.{u + 1, u} (α₁ ≫ f) β ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f β := fstChange α₁ f β
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (α₁ ≫ f) β u v θ
  let L' := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f β (u ≫ α₁) v θ'
  let cFΦ : Φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f β ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (α₁ ≫ f) β ≫ α₁ :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f β
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (α₁ ≫ f) β ≫ α₁)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (α₁ ≫ f) β) θΦ
  let cSΦ : Φ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f β ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (α₁ ≫ f) β :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f β
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (α₁ ≫ f) β ≫ α₁)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (α₁ ≫ f) β) θΦ
  let cFL := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (α₁ ≫ f) β u v θ
  let cSL := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (α₁ ≫ f) β u v θ
  let cFL' := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f β (u ≫ α₁) v θ'
  let cSL' := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f β (u ≫ α₁) v θ'
  refine TauCeti.Stack.twoFiberProduct.isoMk f β
    (α_ L Φ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f β) ≪≫
      Bicategory.whiskerLeftIso L cFΦ ≪≫
      (α_ L (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (α₁ ≫ f) β) α₁).symm ≪≫
      Bicategory.whiskerRightIso cFL α₁ ≪≫ cFL'.symm)
    (α_ L Φ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f β) ≪≫
      Bicategory.whiskerLeftIso L cSΦ ≪≫ cSL ≪≫ cSL'.symm) ?_
  exact liftCompFstChange_coh (B := SchPseudofunctor.{u}) α₁ f β u v
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (α₁ ≫ f) β)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (α₁ ≫ f) β)
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f β)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f β)
    Φ L L'
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (α₁ ≫ f) β)
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f β)
    θ cFΦ cSΦ cFL cSL cFL' cSL'
    (TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom f β
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (α₁ ≫ f) β ≫ α₁)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (α₁ ≫ f) β) θΦ)
    (TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom (α₁ ≫ f) β u v θ)
    (TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom f β (u ≫ α₁) v θ')

/-- If `α₁ : F ⟶ X` is representable étale and a lift into `F ×_S H` is representable étale,
then the induced lift into `X ×_S H` is representable étale. -/
private theorem liftCompFst_repEtale {F X S H : StackInGroupoids.{u}}
    {K : SchPseudofunctor.{u}}
    (α₁ : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X S)
    (β : StackInGroupoids.Hom H S)
    (a : K ⟶ F.toSchPseudofunctor) (b : K ⟶ H.toSchPseudofunctor)
    (sq : (a ≫ α₁) ≫ f ≅ b ≫ β)
    (hα₁ : IsRepresentableWith (HoldsViaSome @Etale) α₁)
    (hL : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (α₁ ≫ f) β a b
        ((Bicategory.associator a α₁ f).symm ≪≫ sq))) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f β (a ≫ α₁) b sq) := by
  let Φ := fstChange α₁ f β
  let e := (TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} f β
    α₁).equivalenceOfIsEquivalence
  have heΦ : e.hom ≫ Φ ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α₁
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f β) := by
    have hstep1 : e.hom ≫ Φ ≅
        TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f β
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α₁
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f β) ≫ α₁)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α₁
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f β) ≫
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f β)
          (Bicategory.associator _ _ _ ≪≫
            TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFstSquareIso.{u + 1, u} f β α₁) :=
      liftCompFstChangeIso α₁ f β _ _ _
    refine hstep1 ≪≫ TauCeti.Stack.twoFiberProduct.isoMk _ _
      (TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _ ≪≫
        TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} α₁
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f β))
      (TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _) ?_
    rw [TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom]
    simp [TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFstSquareIso, Category.assoc]
  have hSnd : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α₁
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f β)) :=
    twoFibreProductSnd_isRepresentableWith (H := twoFibreProductStack f β) α₁ _ hα₁
  have heΦrep : IsRepresentableWith (HoldsViaSome @Etale) (e.hom ≫ Φ) :=
    isRepresentableWith_of_iso heΦ.symm hSnd
  have hinvRep : IsRepresentableWith (HoldsViaSome @Etale) (e.inv ≫ (e.hom ≫ Φ)) :=
    IsRepresentableWith.comp_equivalence e.symm heΦrep
  have hΦ : IsRepresentableWith (HoldsViaSome @Etale) Φ :=
    isRepresentableWith_of_iso
      ((α_ e.inv e.hom Φ).symm ≪≫ Bicategory.whiskerRightIso e.counit Φ ≪≫ λ_ Φ) hinvRep
  have hcomp : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (α₁ ≫ f) β a b
          ((Bicategory.associator a α₁ f).symm ≪≫ sq) ≫ Φ) :=
    compositionRepresentableEtale _ _ hL hΦ
  have hsqEq : Bicategory.associator a α₁ f ≪≫ ((Bicategory.associator a α₁ f).symm ≪≫ sq) = sq := by
    ext
    simp
  have hLiftIso :
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (α₁ ≫ f) β a b
          ((Bicategory.associator a α₁ f).symm ≪≫ sq) ≫ Φ ≅
        TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f β (a ≫ α₁) b sq :=
    liftCompFstChangeIso α₁ f β a b ((Bicategory.associator a α₁ f).symm ≪≫ sq) ≪≫
      eqToIso (congrArg (fun q =>
        TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f β (a ≫ α₁) b q) hsqEq)
  exact isRepresentableWith_of_iso hLiftIso hcomp

/-- Existence of an affine étale cover of the base changes of the actual étale
affine chart. The map `a` is the composite of the affine representative of `U`
with the étale chart `U.v`, hence is representable étale. -/
@[blueprint "relative_dm_cotangent_affine_cover_exists"]
theorem relativeDmCotangent_affineCover_exists
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (P : RelativeDmCotangentPresentation f)
    {A : Scheme.{u}} (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (eA : U.V ≅ AlgSpace.ofScheme.obj A) :
    Nonempty (RelativeDmCotangentAffineCover P (A := A) (schMap eA.inv.hom ≫ U.v)) := by
  let a : (schemeStack A).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    schMap eA.inv.hom ≫ U.v
  -- The composite chart map `a` is representable étale.
  have haEt : IsRepresentableWith (HoldsViaSome @Etale) a := by
    have h1 : IsRepresentableWith (HoldsViaSome @Etale) (schMap eA.inv.hom) :=
      (isEtaleSpaceHom_iff _).mp (iso_isEtaleSpaceHom eA.symm)
    exact compositionRepresentableEtale _ _ h1 U.isEtale
  -- The restricted target atlas is representable smooth for every affine open.
  have hvSmooth : ∀ 𝒱 : {V : P.base.U.Opens // IsAffineOpen V},
      IsRepresentableWith (HoldsViaSome @Smooth)
        (schMap (yoneda.map 𝒱.val.ι) ≫ P.base.map) := by
    intro 𝒱
    exact compositionRepresentableEtaleSmooth _ _
      (schemeMap_isRepresentableWith 𝒱.val.ι (P := @Etale) inferInstance) P.base.isSmooth
  -- Choose representing spaces and smooth étale presentations over `A`.
  choose R hR using fun 𝒱 => (hvSmooth 𝒱).2.2 A (a ≫ f)
  choose π hπ using fun 𝒱 => (holdsViaSome_iff_exists _).mp (hR 𝒱)
  -- The equivalence from the representing algebraic space to the 2-fibre product over `S`.
  let E : ∀ 𝒱 : {V : P.base.U.Opens // IsAffineOpen V},
      Bicategory.Equivalence
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (R 𝒱).space)
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (a ≫ f)
          (schMap (yoneda.map 𝒱.val.ι) ≫ P.base.map)) :=
    fun 𝒱 => (R 𝒱).bicategoricalEquivalence.trans
      (TauCeti.Stack.twoFiberProduct.swap _ _).equivalenceOfIsEquivalence
  -- The chart lift of the representing atlas into the 2-fibre product over `S`.
  let ℓU : ∀ 𝒱 : {V : P.base.U.Opens // IsAffineOpen V},
      (schemeStack (π 𝒱).U).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} (a ≫ f)
          (schMap (yoneda.map 𝒱.val.ι) ≫ P.base.map) :=
    fun 𝒱 => (schMap (π 𝒱).a ≫ (R 𝒱).bicategoricalEquivalence.hom) ≫
      (TauCeti.Stack.twoFiberProduct.swap _ _).equivalenceOfIsEquivalence.hom
  have ℓUfst : ∀ 𝒱 : {V : P.base.U.Opens // IsAffineOpen V},
      ℓU 𝒱 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a ≫ f)
          (schMap (yoneda.map 𝒱.val.ι) ≫ P.base.map) ≅
        schMap (yoneda.map (yoneda.preimage ((π 𝒱).a ≫ (R 𝒱).toBase))) :=
    fun 𝒱 => chartLiftFst (R 𝒱) (π 𝒱)
  have ℓUsnd : ∀ 𝒱 : {V : P.base.U.Opens // IsAffineOpen V},
      ℓU 𝒱 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a ≫ f)
          (schMap (yoneda.map 𝒱.val.ι) ≫ P.base.map) ≅
        schMap (yoneda.map (yoneda.preimage ((π 𝒱).a ≫ (R 𝒱).toSource))) :=
    fun 𝒱 => chartLiftSnd (R 𝒱) (π 𝒱)
  have hℓU : ∀ 𝒱 : {V : P.base.U.Opens // IsAffineOpen V},
      IsRepresentableWith (HoldsViaSome @Etale) (ℓU 𝒱) :=
    fun 𝒱 => chartLiftRepEtale (R 𝒱) (π 𝒱)
  let chartIndex : ∀ 𝒱 : {V : P.base.U.Opens // IsAffineOpen V}, Type (u + 1) :=
    fun 𝒱 => ULift.{u + 1} (π 𝒱).U.affineCover.I₀
  let chartSource : ∀ 𝒱, chartIndex 𝒱 → Scheme.{u} :=
    fun 𝒱 j => (π 𝒱).U.affineCover.X j.down
  let chartP : ∀ 𝒱 (j : chartIndex 𝒱), chartSource 𝒱 j ⟶ A :=
    fun 𝒱 j => (π 𝒱).U.affineCover.f j.down ≫
      yoneda.preimage ((π 𝒱).a ≫ (R 𝒱).toBase)
  let chartT : ∀ 𝒱 (j : chartIndex 𝒱), chartSource 𝒱 j ⟶ 𝒱.val.toScheme :=
    fun 𝒱 j => (π 𝒱).U.affineCover.f j.down ≫
      yoneda.preimage ((π 𝒱).a ≫ (R 𝒱).toSource)
  let e1 : ∀ (𝒱 : {V : P.base.U.Opens // IsAffineOpen V}) (j : chartIndex 𝒱),
      schMap (yoneda.map (chartP 𝒱 j)) ≅
        (schMap (yoneda.map ((π 𝒱).U.affineCover.f j.down)) ≫ ℓU 𝒱) ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ _ :=
    fun 𝒱 j => eqToIso (congrArg schMap (by simp [chartP])) ≪≫
      (Pseudofunctor.ofPresheafMapComp _ _ ≪≫
        (Bicategory.whiskerLeftIso _ (ℓUfst 𝒱).symm ≪≫
          (Bicategory.associator _ _ _).symm))
  let e2 : ∀ (𝒱 : {V : P.base.U.Opens // IsAffineOpen V}) (j : chartIndex 𝒱),
      schMap (yoneda.map (chartT 𝒱 j)) ≅
        (schMap (yoneda.map ((π 𝒱).U.affineCover.f j.down)) ≫ ℓU 𝒱) ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} _ _ :=
    fun 𝒱 j => eqToIso (congrArg schMap (by simp [chartT])) ≪≫
      (Pseudofunctor.ofPresheafMapComp _ _ ≪≫
        (Bicategory.whiskerLeftIso _ (ℓUsnd 𝒱).symm ≪≫
          (Bicategory.associator _ _ _).symm))
  let hSquare : ∀ 𝒱 (j : chartIndex 𝒱),
      (schMap (yoneda.map (chartP 𝒱 j)) ≫ a) ≫ f ≅
        schMap (yoneda.map (chartT 𝒱 j)) ≫
          (schMap (yoneda.map 𝒱.val.ι) ≫ P.base.map) :=
    fun 𝒱 j => Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerRightIso (e1 𝒱 j) _ ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.iso _ _) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (e2 𝒱 j).symm _
  have hEtale : ∀ 𝒱 (j : chartIndex 𝒱),
      IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
          (a ≫ f) (schMap (yoneda.map 𝒱.val.ι) ≫ P.base.map)
          (schMap (yoneda.map (chartP 𝒱 j))) (schMap (yoneda.map (chartT 𝒱 j)))
          ((Bicategory.associator _ _ _).symm ≪≫ hSquare 𝒱 j)) := by
    intro 𝒱 j
    have hℓWrep : IsRepresentableWith (HoldsViaSome @Etale)
        (schMap (yoneda.map ((π 𝒱).U.affineCover.f j.down)) ≫ ℓU 𝒱) :=
      compositionRepresentableEtale _ _
        (schemeMap_isRepresentableWith _ (P := @Etale) inferInstance) (hℓU 𝒱)
    exact isRepresentableWith_of_iso
      (liftIsoOfSquare _ _ _ _ _ _ (e1 𝒱 j) (e2 𝒱 j)).symm hℓWrep
  have hEtaleX : ∀ 𝒱 (j : chartIndex 𝒱),
      IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f
          (schMap (yoneda.map 𝒱.val.ι) ≫ P.base.map)
          (schMap (yoneda.map (chartP 𝒱 j)) ≫ a)
          (schMap (yoneda.map (chartT 𝒱 j))) (hSquare 𝒱 j)) :=
    fun 𝒱 j => liftCompFst_repEtale (F := schemeStack A) (H := schemeStack 𝒱.val.toScheme)
      a f (schMap (yoneda.map 𝒱.val.ι) ≫ P.base.map)
      (schMap (yoneda.map (chartP 𝒱 j))) (schMap (yoneda.map (chartT 𝒱 j)))
      (hSquare 𝒱 j) haEt (hEtale 𝒱 j)
  have hSmooth : ∀ 𝒱 (j : chartIndex 𝒱), Smooth (chartP 𝒱 j) := by
    intro 𝒱 j
    have : Smooth (yoneda.preimage ((π 𝒱).a ≫ (R 𝒱).toBase)) := hπ 𝒱
    have : Smooth ((π 𝒱).U.affineCover.f j.down) := inferInstance
    exact inferInstance
  have hCover : ∀ (𝒱 : {V : P.base.U.Opens // IsAffineOpen V}) (T : Scheme.{u})
      (b : (schemeStack T).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} (a ≫ f)
          (schMap (yoneda.map 𝒱.val.ι) ≫ P.base.map)) (x : T),
      ∃ (j : chartIndex 𝒱) (D : Scheme.{u}) (d : D ⟶ T) (y : D)
        (w : D ⟶ chartSource 𝒱 j),
        Etale d ∧ d y = x ∧ Nonempty
          (schMap (yoneda.map d) ≫ b ≅
            schMap (yoneda.map w) ≫
              TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
                (a ≫ f)
                (schMap (yoneda.map 𝒱.val.ι) ≫ P.base.map)
                (schMap (yoneda.map (chartP 𝒱 j))) (schMap (yoneda.map (chartT 𝒱 j)))
                ((Bicategory.associator _ _ _).symm ≪≫ hSquare 𝒱 j)) := by
    intro 𝒱 T b x
    let b' : (schemeStack T).toSchPseudofunctor ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (R 𝒱).space := b ≫ (E 𝒱).inv
    let g : yoneda.obj T ⟶ (R 𝒱).space := homOfStrongTrans b'
    have hbIso : schMap g ≫ (E 𝒱).hom ≅ b :=
      Bicategory.whiskerRightIso (mapNatTransHomOfStrongTransIso b') (E 𝒱).hom ≪≫
        α_ b (E 𝒱).inv (E 𝒱).hom ≪≫ Bicategory.whiskerLeftIso b (E 𝒱).counit ≪≫ ρ_ b
    have hr := (π 𝒱).isEtaleAtlas.relativelyRepresentable
    let D₀ : Scheme.{u} := hr.pullback g
    let d₀ : D₀ ⟶ T := hr.snd g
    let u₀ : D₀ ⟶ (π 𝒱).U := yoneda.preimage (hr.fst g)
    have hu₀ : yoneda.map u₀ = hr.fst g := yoneda.map_preimage _
    have hd₀Et : Etale d₀ := (π 𝒱).isEtaleAtlas.etale_snd g
    have hd₀Surj : Surjective d₀ := (π 𝒱).isEtaleAtlas.surjective_snd g
    have hsq₀ : yoneda.map u₀ ≫ (π 𝒱).a = yoneda.map d₀ ≫ g := by
      rw [hu₀]
      exact hr.w g
    obtain ⟨y₀, hy₀⟩ := hd₀Surj.surj x
    let j₀ : (π 𝒱).U.affineCover.I₀ := (π 𝒱).U.affineCover.idx (u₀ y₀)
    let ιj : (π 𝒱).U.affineCover.X j₀ ⟶ (π 𝒱).U := (π 𝒱).U.affineCover.f j₀
    have hcov : u₀ y₀ ∈ Set.range ιj := (π 𝒱).U.affineCover.covers (u₀ y₀)
    let O : D₀.Opens := u₀ ⁻¹ᵁ ιj.opensRange
    have hy₀O : y₀ ∈ O := hcov
    let y : O.toScheme := ⟨y₀, hy₀O⟩
    let d : O.toScheme ⟶ T := O.ι ≫ d₀
    have hdEt : Etale d := by
      have : Etale d₀ := hd₀Et
      have : Etale O.ι := inferInstance
      exact inferInstance
    have hdy : d y = x := by
      change d₀ (O.ι y) = x
      rw [Scheme.Opens.ι_apply]
      exact hy₀
    have hrange : Set.range (O.ι ≫ u₀) ⊆ Set.range ιj := by
      rintro _ ⟨z, rfl⟩
      exact z.2
    let w : O.toScheme ⟶ chartSource 𝒱 ⟨j₀⟩ := IsOpenImmersion.lift ιj (O.ι ≫ u₀) hrange
    have hw : w ≫ ιj = O.ι ≫ u₀ := IsOpenImmersion.lift_fac ιj (O.ι ≫ u₀) hrange
    have hpresheaf : yoneda.map d ≫ g = yoneda.map w ≫ (yoneda.map ιj ≫ (π 𝒱).a) := by
      rw [show d = O.ι ≫ d₀ from rfl, Functor.map_comp, Category.assoc, ← hsq₀,
        ← Category.assoc, ← Functor.map_comp, ← hw, Functor.map_comp, Category.assoc]
    have hℓUeq : schMap (π 𝒱).a ≫ (E 𝒱).hom ≅ ℓU 𝒱 := (α_ _ _ _).symm
    have hIso :
        schMap (yoneda.map d) ≫ b ≅
          schMap (yoneda.map w) ≫
            TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
              (a ≫ f) (schMap (yoneda.map 𝒱.val.ι) ≫ P.base.map)
              (schMap (yoneda.map (chartP 𝒱 ⟨j₀⟩))) (schMap (yoneda.map (chartT 𝒱 ⟨j₀⟩)))
              ((Bicategory.associator _ _ _).symm ≪≫ hSquare 𝒱 ⟨j₀⟩) :=
      Bicategory.whiskerLeftIso _ hbIso.symm ≪≫
        (α_ _ _ _).symm ≪≫
        Bicategory.whiskerRightIso (Pseudofunctor.ofPresheafMapComp _ _).symm _ ≪≫
        eqToIso (congrArg (fun k => schMap k ≫ (E 𝒱).hom) hpresheaf) ≪≫
        Bicategory.whiskerRightIso
          (Pseudofunctor.ofPresheafMapComp _ _ ≪≫
            Bicategory.whiskerLeftIso _ (Pseudofunctor.ofPresheafMapComp _ _)) _ ≪≫
        α_ _ _ _ ≪≫
        Bicategory.whiskerLeftIso _ (α_ _ _ _) ≪≫
        Bicategory.whiskerLeftIso _ (Bicategory.whiskerLeftIso _ hℓUeq) ≪≫
        Bicategory.whiskerLeftIso _
          (liftIsoOfSquare _ _ _ _ _ _ (e1 𝒱 ⟨j₀⟩) (e2 𝒱 ⟨j₀⟩)).symm
    exact ⟨⟨j₀⟩, O.toScheme, d, y, w, hdEt, hdy, ⟨hIso⟩⟩
  have hJoint : ∀ x : A,
      ∃ (𝒱 : {V : P.base.U.Opens // IsAffineOpen V}) (j : chartIndex 𝒱)
        (y : chartSource 𝒱 j), chartP 𝒱 j y = x := by
    intro x
    obtain ⟨R_base, hR_base⟩ := P.base.isSurjective.2.2 A (a ≫ f)
    obtain ⟨π_base, hπ_base⟩ := (holdsViaSome_iff_exists _).mp hR_base
    let q_base : π_base.U ⟶ A := yoneda.preimage (π_base.a ≫ R_base.toBase)
    let s_base : π_base.U ⟶ P.base.U := yoneda.preimage (π_base.a ≫ R_base.toSource)
    have hq_surj : Surjective q_base := hπ_base
    obtain ⟨z, hz⟩ := hq_surj.surj x
    let k₀ := P.base.U.affineCover.idx (s_base z)
    let V₀ : P.base.U.Opens := (P.base.U.affineCover.f k₀).opensRange
    let 𝒱 : {V : P.base.U.Opens // IsAffineOpen V} :=
      ⟨V₀, isAffineOpen_opensRange (P.base.U.affineCover.f k₀)⟩
    have hs_mem : s_base z ∈ 𝒱.val := P.base.U.affineCover.covers (s_base z)
    let O : π_base.U.Opens := s_base ⁻¹ᵁ 𝒱.val
    let z' : O.toScheme := ⟨z, hs_mem⟩
    let s_O : O.toScheme ⟶ 𝒱.val.toScheme := s_base.resLE 𝒱.val O le_rfl
    have hs_O : s_O ≫ 𝒱.val.ι = O.ι ≫ s_base := Scheme.Hom.resLE_comp_ι s_base le_rfl
    let q_O : O.toScheme ⟶ A := O.ι ≫ q_base
    have hq_O : q_O z' = x := by
      change q_base (O.ι z') = x
      rw [Scheme.Opens.ι_apply]
      exact hz
    let ψ_O : (schemeStack O.toScheme).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} P.base.map (a ≫ f) :=
      schMap (yoneda.map O.ι) ≫ (schMap π_base.a ≫ R_base.bicategoricalEquivalence.hom)
    have e_snd : schMap (yoneda.map q_O) ≅
        ψ_O ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} P.base.map (a ≫ f) :=
      eqToIso (congrArg schMap (by rw [Functor.map_comp, yoneda.map_preimage])) ≪≫
        (Pseudofunctor.ofPresheafMapComp (yoneda.map O.ι) (π_base.a ≫ R_base.toBase) ≪≫
          (Bicategory.whiskerLeftIso (schMap (yoneda.map O.ι))
              (Pseudofunctor.ofPresheafMapComp π_base.a R_base.toBase ≪≫
                (Bicategory.whiskerLeftIso (schMap π_base.a)
                    R_base.bicategoricalEquivalenceToBase.symm ≪≫
                  (α_ _ _ _).symm)) ≪≫
            (α_ _ _ _).symm))
    have e_fst : schMap (yoneda.map s_O) ≫ schMap (yoneda.map 𝒱.val.ι) ≅
        ψ_O ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} P.base.map (a ≫ f) :=
      (Pseudofunctor.ofPresheafMapComp (yoneda.map s_O) (yoneda.map 𝒱.val.ι)).symm ≪≫
        (eqToIso (congrArg schMap (by
            rw [← Functor.map_comp, hs_O, Functor.map_comp, yoneda.map_preimage])) ≪≫
          (Pseudofunctor.ofPresheafMapComp (yoneda.map O.ι) (π_base.a ≫ R_base.toSource) ≪≫
            (Bicategory.whiskerLeftIso (schMap (yoneda.map O.ι))
                (Pseudofunctor.ofPresheafMapComp π_base.a R_base.toSource ≪≫
                  (Bicategory.whiskerLeftIso (schMap π_base.a)
                      R_base.bicategoricalEquivalenceToSource.symm ≪≫
                    (α_ _ _ _).symm)) ≪≫
              (α_ _ _ _).symm)))
    let sq_O : schMap (yoneda.map q_O) ≫ (a ≫ f) ≅
        schMap (yoneda.map s_O) ≫ (schMap (yoneda.map 𝒱.val.ι) ≫ P.base.map) :=
      Bicategory.whiskerRightIso e_snd (a ≫ f) ≪≫
        α_ ψ_O (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} P.base.map (a ≫ f)) (a ≫ f) ≪≫
        Bicategory.whiskerLeftIso ψ_O
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} P.base.map (a ≫ f)).symm ≪≫
        (α_ ψ_O (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} P.base.map (a ≫ f))
          P.base.map).symm ≪≫
        Bicategory.whiskerRightIso e_fst.symm P.base.map ≪≫
        α_ (schMap (yoneda.map s_O)) (schMap (yoneda.map 𝒱.val.ι)) P.base.map
    let b_O : (schemeStack O.toScheme).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} (a ≫ f)
          (schMap (yoneda.map 𝒱.val.ι) ≫ P.base.map) :=
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (a ≫ f)
        (schMap (yoneda.map 𝒱.val.ι) ≫ P.base.map)
        (schMap (yoneda.map q_O)) (schMap (yoneda.map s_O)) sq_O
    obtain ⟨j, D, d, y_D, w, _, hdy, ⟨e_cov⟩⟩ := hCover 𝒱 O.toScheme b_O z'
    have eA_iso : schMap (yoneda.map (d ≫ q_O)) ≅ schMap (yoneda.map (w ≫ chartP 𝒱 j)) :=
      eqToIso (congrArg schMap (Functor.map_comp yoneda d q_O)) ≪≫
        Pseudofunctor.ofPresheafMapComp _ _ ≪≫
        Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _).symm ≪≫
        (α_ _ _ _).symm ≪≫
        Bicategory.whiskerRightIso e_cov _ ≪≫
        α_ _ _ _ ≪≫
        Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _) ≪≫
        (Pseudofunctor.ofPresheafMapComp _ _).symm ≪≫
        eqToIso (congrArg schMap (Functor.map_comp yoneda w (chartP 𝒱 j)).symm)
    have hhom : yoneda.map (d ≫ q_O) = yoneda.map (w ≫ chartP 𝒱 j) :=
      homOfStrongTrans_functorial.2.2 eA_iso
    have hcomm : d ≫ q_O = w ≫ chartP 𝒱 j := yoneda.map_injective hhom
    refine ⟨𝒱, j, w y_D, ?_⟩
    have hpt := congrArg (fun k : D ⟶ A => k y_D) hcomm
    exact hpt.symm.trans (by change q_O (d y_D) = x; rw [hdy]; exact hq_O)
  exact ⟨{
    I := chartIndex
    W := chartSource
    affine := fun _ _ => inferInstance
    p := chartP
    t := chartT
    square := hSquare
    smoothBase := hvSmooth
    etale := hEtale
    cover := hCover
    etaleX := hEtaleX
    smooth := hSmooth
    jointlySurjective := hJoint
  }⟩

end HodgeAtoms.Stack
