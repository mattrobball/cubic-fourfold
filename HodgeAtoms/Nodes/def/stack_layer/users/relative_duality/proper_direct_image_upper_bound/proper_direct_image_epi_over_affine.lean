module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_proper_direct_image_sections_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import StacksFrontier.AlgebraicGeometry.Simplicial.ComponentRingedTopos.HypercoveringOlssonLaszlo
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.VanishingFromSectionsFormula
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.OlssonLaszloSituation

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Surjectivity of the module direct image of a short-exact cokernel map on sections over an
affine étale object, given vanishing of positive cohomology over cartesian section pairs over
that object. -/
@[blueprint "stack_proper_direct_image_epi_over_affine"]
theorem properDirectImageMapSurjectiveOverAffine {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : StackInGroupoids.Hom X S)
    (hScheme : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor),
      ∃ (R : SpaceRep f t) (U : Scheme.{u}), Nonempty (R.space ≅ yoneda.obj U))
    (W : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (hW : IsAffineEtaleObject W)
    (S₀ : ShortComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))
    (hS₀ : S₀.ShortExact) [Injective S₀.X₂]
    [HasSheafify (etaleTopology X.toSchPseudofunctor) AddCommGrpCat.{u + 1}]
    [(etaleTopology X.toSchPseudofunctor).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [EnoughInjectives (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    (hvan : ∀ (U' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (s : (sectionPairPresheaf f W hS hX).obj (op U')),
      (∀ W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        Function.Bijective (fun a : W' ⟶ U' =>
          (sectionPairPresheaf f W hS hX).map a.op s)) →
      ∀ m : ℕ, 0 < m → Limits.IsZero (Stacks.Cohomology.moduleCohomology
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U' m S₀.X₁)) :
    letI : (Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism f hS hX)).Additive :=
      _root_.Child1 (inducedEtaleRingedToposMorphism f hS hX)
    Function.Surjective ⇑(CategoryTheory.ConcreteCategory.hom
      (((Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism f hS hX)).map S₀.g).val.app (op W))) := by
  obtain ⟨T, _hT, ⟨eV⟩⟩ := (isAffineEtaleObject_iff W).mp hW
  -- The scheme chart of `W` obtained from the affine iso `eV` is étale.
  have ht : IsRepresentableWith (HoldsViaSome @Etale)
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom eV.inv.hom) W.v) := by
    haveI : IsIso eV.inv.hom := ⟨⟨eV.hom.hom, by
      have h := congrArg
        (fun m : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶
          TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T => m.hom)
        (Iso.inv_hom_id eV)
      exact h, by
      have h := congrArg
        (fun m : W.V ⟶ W.V => m.hom) (Iso.hom_inv_id eV)
      exact h⟩⟩
    have h1 : IsRepresentableWith (HoldsViaSome @Etale)
        (ofPresheafHom eV.inv.hom) :=
      isRepresentableEtale_of_presheaf eV.inv.hom
        (Stacks.CategoryTheory.MorphismProperty.presheaf_of_isIso _ eV.inv.hom)
    exact compositionRepresentableEtale _ W.v h1 W.isEtale
  obtain ⟨R, _Y, _eY⟩ := hScheme T
    (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom eV.inv.hom) W.v)
  obtain ⟨U, s, -, hcartWs⟩ := stackProperDirectImageSpaceRepChartPair hX hS f
    (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom eV.inv.hom) W.v) ht R
  let Ws : AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
    ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T,
      Pseudofunctor.StrongTrans.vcomp (ofPresheafHom eV.inv.hom) W.v, ht⟩
  -- The étale-site iso between the scheme chart `Ws` and `W`.
  have hαof : ∀ {X : SchPseudofunctor.{u}}
      {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
      {A B : AlgebraicSpaceEtaleObject X P} (φ : A.V ⟶ B.V)
      (α : ∀ (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
        (A.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
          (B.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app T x))))
      (hn : ∀ {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (x : A.V.obj.obj T),
        (A.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            (X.map u.toLoc).toFunctor.map (α T x).hom =
          (α T' (A.V.obj.map u x)).hom ≫
            (B.v.app ⟨T'⟩).toFunctor.map
              (⟨by exact NatTrans.naturality_apply φ.hom u x⟩ :
                (ULift.up (Discrete.mk (φ.hom.app T' (A.V.obj.map u x)))) ⟶
                  (ULift.up (Discrete.mk (B.V.obj.map u (φ.hom.app T x))))) ≫
            (B.v.naturality u.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk (φ.hom.app T x))))
      (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
      (EtaleSiteHom.ofComponents φ α hn).α T x = α T x := by
    intro X P A B φ α hn T x
    apply Iso.ext
    change (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.ofComponents φ α hn).iso
        ⟨T⟩)).hom.app (ULift.up (Discrete.mk x)) = (α T x).hom
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have hαcomp : ∀ {A B C : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
      (a : A ⟶ B) (b : B ⟶ C) (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
      (a ≫ b).α T x = a.α T x ≪≫ b.α T (a.φ.hom.app T x) := by
    intro A B C a b T x
    apply Iso.ext
    change (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp (a ≫ b).iso ⟨T⟩)).hom.app
        (ULift.up (Discrete.mk x)) = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have heqhom : eV.hom.hom ≫ eV.inv.hom = 𝟙 _ :=
    congrArg (fun m => m.hom) (Iso.hom_inv_id eV)
  have heqinv : eV.inv.hom ≫ eV.hom.hom = 𝟙 _ :=
    congrArg (fun m => m.hom) (Iso.inv_hom_id eV)
  let ε : Ws ⟶ W := ⟨eV.inv, Iso.refl _⟩
  let step1 : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ S.toSchPseudofunctor) _
      (Pseudofunctor.ofPresheafMap eV.hom.hom ≫ Ws.v)
      ((Pseudofunctor.ofPresheafMap eV.hom.hom ≫
        Pseudofunctor.ofPresheafMap eV.inv.hom) ≫ W.v) :=
    (Bicategory.associator _ _ _).symm
  let step2 : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ S.toSchPseudofunctor) _
      ((Pseudofunctor.ofPresheafMap eV.hom.hom ≫
        Pseudofunctor.ofPresheafMap eV.inv.hom) ≫ W.v)
      (Pseudofunctor.ofPresheafMap (eV.hom.hom ≫ eV.inv.hom) ≫ W.v) := by
    show @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ S.toSchPseudofunctor) _
      (((Pseudofunctor.ofPresheafMap eV.hom.hom).vcomp
        (Pseudofunctor.ofPresheafMap eV.inv.hom)) ≫ W.v)
      (Pseudofunctor.ofPresheafMap (eV.hom.hom ≫ eV.inv.hom) ≫ W.v)
    exact @Bicategory.whiskerRightIso SchPseudofunctor.{u} _
      (ofAlgSpace W.V).toSchPseudofunctor (ofAlgSpace W.V).toSchPseudofunctor
      S.toSchPseudofunctor _ _
      (Pseudofunctor.ofPresheafMapComp eV.hom.hom eV.inv.hom).symm W.v
  let step3 : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ S.toSchPseudofunctor) _
      ((Pseudofunctor.ofPresheafMap (eV.hom.hom ≫ eV.inv.hom)).vcomp W.v)
      ((Pseudofunctor.ofPresheafMap (𝟙 W.V.obj)).vcomp W.v) :=
    eqToIso (congrArg (fun a : W.V.obj ⟶ W.V.obj =>
      (Pseudofunctor.ofPresheafMap a).vcomp W.v) heqhom)
  let step4 : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ S.toSchPseudofunctor) _
      (Pseudofunctor.ofPresheafMap (𝟙 W.V.obj) ≫ W.v)
      (Pseudofunctor.StrongTrans.id (ofAlgSpace W.V).toSchPseudofunctor ≫ W.v) :=
    @Bicategory.whiskerRightIso SchPseudofunctor.{u} _
      (ofAlgSpace W.V).toSchPseudofunctor (ofAlgSpace W.V).toSchPseudofunctor
      S.toSchPseudofunctor _ _ (Pseudofunctor.ofPresheafMapId _) W.v
  let iso' : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ S.toSchPseudofunctor) _
      W.v (Pseudofunctor.ofPresheafMap eV.hom.hom ≫ Ws.v) :=
    (step1 ≪≫ step2 ≪≫ step3 ≪≫ step4 ≪≫
      @Bicategory.leftUnitor SchPseudofunctor.{u} _
        (ofAlgSpace W.V).toSchPseudofunctor S.toSchPseudofunctor W.v).symm
  let ε' : W ⟶ Ws := ⟨eV.hom, iso'⟩
  have hεα : ∀ (T : Scheme.{u}ᵒᵖ) (x : W.V.obj.obj T),
      (ε'.α T x).hom =
        (iso'.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) := by
    intro T x
    exact congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
      (Pseudofunctor.StrongTrans.isoApp_hom iso' ⟨T⟩)
  have hpt1 : ∀ (T : Scheme.{u}ᵒᵖ) (y : Ws.V.obj.obj T),
      eV.hom.hom.app T (eV.inv.hom.app T y) = y :=
    fun T y => ConcreteCategory.congr_hom (NatTrans.congr_app heqinv T) y
  have hpt2 : ∀ (T : Scheme.{u}ᵒᵖ) (y : W.V.obj.obj T),
      eV.inv.hom.app T (eV.hom.hom.app T y) = y :=
    fun T y => ConcreteCategory.congr_hom (NatTrans.congr_app heqhom T) y
  have c1 : ∀ (T : Scheme.{u}ᵒᵖ) (y : W.V.obj.obj T),
      ((step1.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y))) = 𝟙 _ := by
    intro T y
    simp only [step1, Iso.symm_inv,
      Pseudofunctor.StrongTrans.associator_hom_as_app, Cat.associator_hom_app]
    rfl
  have c2 : ∀ (T : Scheme.{u}ᵒᵖ) (y : W.V.obj.obj T),
      ((step2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y))) = 𝟙 _ := by
    intro T y
    simp only [step2]
    erw [id_eq, Bicategory.whiskerRightIso_inv,
      Pseudofunctor.StrongTrans.whiskerRight_as_app, Functor.whiskerRight_app,
      Pseudofunctor.StrongTrans.isoMk_hom_as_app, Cat.Hom.isoMk_hom,
      NatTrans.toCatHom₂_toNatTrans]
    dsimp only [NatIso.ofComponents]
    simp only [Pseudofunctor.ofPresheaf.isoMk]
    erw [eqToIso.hom, eqToHom_refl]
    exact CategoryTheory.Functor.map_id _ _
  have c3 : ∀ (T : Scheme.{u}ᵒᵖ) (y : W.V.obj.obj T),
      ((step3.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y))) =
        eqToHom (congrArg (fun z => (W.v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk z))) (hpt2 T y).symm) := by
    intro T y
    have key : ∀ {F G : (ofAlgSpace W.V).toSchPseudofunctor ⟶ S.toSchPseudofunctor}
        (q : F = G) (T : Scheme.{u}ᵒᵖ) (y : W.V.obj.obj T),
        ((eqToHom q).as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) =
          eqToHom (congrArg (fun H => (H.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk y))) q) := by
      intro F G q T y
      cases q
      rfl
    exact key (congrArg (fun a : W.V.obj ⟶ W.V.obj =>
      (Pseudofunctor.ofPresheafMap a).vcomp W.v) heqhom).symm T y
  have c4 : ∀ (T : Scheme.{u}ᵒᵖ) (y : W.V.obj.obj T),
      ((step4.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y))) = 𝟙 _ := by
    intro T y
    simp only [step4, Bicategory.whiskerRightIso]
    erw [Pseudofunctor.StrongTrans.whiskerRight_as_app, Functor.whiskerRight_app,
      Pseudofunctor.StrongTrans.isoMk_inv_as_app, Cat.Hom.isoMk_inv,
      NatTrans.toCatHom₂_toNatTrans]
    dsimp only [NatIso.ofComponents]
    simp only [Pseudofunctor.ofPresheaf.isoMk]
    erw [eqToIso.inv, eqToHom_refl]
    exact CategoryTheory.Functor.map_id _ _
  have c5 : ∀ (T : Scheme.{u}ᵒᵖ) (y : W.V.obj.obj T),
      (((@Bicategory.leftUnitor SchPseudofunctor.{u} _
          (ofAlgSpace W.V).toSchPseudofunctor S.toSchPseudofunctor W.v).inv.as.app
        ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y))) = 𝟙 _ := by
    intro T y
    simp only [Pseudofunctor.StrongTrans.leftUnitor_inv_as_app, Cat.leftUnitor_inv_app]
    rfl
  have hcomp' : ∀ (T : Scheme.{u}ᵒᵖ) (y : W.V.obj.obj T),
      ((iso'.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y))) =
        eqToHom (congrArg (fun z => (W.v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk z))) (hpt2 T y).symm) := by
    intro T y
    simp only [iso', Iso.symm_hom]
    erw [Iso.trans_inv, Iso.trans_inv, Iso.trans_inv, Iso.trans_inv,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
      c5, c4, c3, c2, c1]
    erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
  have eIso : Ws ≅ W := ⟨ε, ε',
    EtaleSiteHom.ext_α (Iso.inv_hom_id eV) (by
      intro T x
      rw [hαcomp ε ε']
      have hid : (EtaleSiteHom.α (𝟙 Ws) T x).hom = 𝟙 _ := by
        have hαid : EtaleSiteHom.α (𝟙 Ws) T x = Iso.refl _ :=
          hαof (𝟙 Ws.V) (fun _ _ => Iso.refl _) (by
          intro T T' u y
          have e : ∀ (a : Ws.V.obj.obj T') (p : (ULift.up (Discrete.mk a)) ⟶
              (ULift.up (Discrete.mk a))),
              (Ws.v.app ⟨T'⟩).toFunctor.map p = 𝟙 _ :=
            fun _ _ => CategoryTheory.Functor.map_id _ _
          rw [e]
          simp only [Iso.refl_hom]
          erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
            Category.id_comp]
          rfl) T x
        rw [hαid]
        rfl
      rw [hid]
      change (EtaleSiteHom.α ε T x ≪≫
          EtaleSiteHom.α ε' T (eV.inv.hom.app T x)).hom ≍
        𝟙 ((Ws.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))
      simp only [Iso.trans_hom]
      have hε : (ε.α T x).hom = 𝟙 _ := by
        show ((Cat.Hom.toNatIso
            (Pseudofunctor.StrongTrans.isoApp ε.iso
              (⟨T⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ))).hom.app
          (ULift.up (Discrete.mk x))) = 𝟙 _
        rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        simp [ε]
        rfl
      simp only [hε, Category.id_comp, hεα, hcomp']
      exact (heq_of_eq (Category.id_comp _)).trans
        ((eqToHom_heq_id_cod _ _
          (congrArg (fun z => (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z)))
            (hpt2 T (eV.inv.hom.app T x)).symm)).trans
          (by rw [hpt2 T (eV.inv.hom.app T x)]; rfl))),
    EtaleSiteHom.ext_α (Iso.hom_inv_id eV) (by
      intro T x
      rw [hαcomp ε' ε]
      have hid : (EtaleSiteHom.α (𝟙 W) T x).hom = 𝟙 _ := by
        have hαid : EtaleSiteHom.α (𝟙 W) T x = Iso.refl _ :=
          hαof (𝟙 W.V) (fun _ _ => Iso.refl _) (by
          intro T T' u y
          have e : ∀ (a : W.V.obj.obj T') (p : (ULift.up (Discrete.mk a)) ⟶
              (ULift.up (Discrete.mk a))),
              (W.v.app ⟨T'⟩).toFunctor.map p = 𝟙 _ :=
            fun _ _ => CategoryTheory.Functor.map_id _ _
          rw [e]
          simp only [Iso.refl_hom]
          erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
            Category.id_comp]
          rfl) T x
        rw [hαid]
        rfl
      rw [hid]
      change (EtaleSiteHom.α ε' T x ≪≫
          EtaleSiteHom.α ε T (eV.hom.hom.app T x)).hom ≍
        𝟙 ((W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))
      simp only [Iso.trans_hom]
      have hε : ∀ T (y : Ws.V.obj.obj T), (ε.α T y).hom = 𝟙 _ := by
        intro T y
        show ((Cat.Hom.toNatIso
            (Pseudofunctor.StrongTrans.isoApp ε.iso
              (⟨T⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ))).hom.app
          (ULift.up (Discrete.mk y))) = 𝟙 _
        rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        simp [ε]
        rfl
      simp only [hε, Category.comp_id, hεα, hcomp']
      exact (heq_of_eq (Category.comp_id _)).trans
        ((eqToHom_heq_id_cod _ _
          (congrArg (fun z => (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z)))
            (hpt2 T x).symm)).trans
          (by rw [hpt2 T x])))⟩
  -- Transport the cartesian pair over `Ws` to a cartesian pair over `W`.
  let τ := (sectionPairFunctor f hS hX).mapIso eIso
  let sW : (sectionPairPresheaf f W hS hX).obj (op U) := τ.hom.hom.app (op U) s
  have hcartW : ∀ W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      Function.Bijective (fun a : W' ⟶ U =>
        (sectionPairPresheaf f W hS hX).map a.op sW) := by
    intro W'
    have hτbij : Function.Bijective (τ.hom.hom.app (op W')) := by
      haveI : IsIso τ.hom.hom :=
        (sheafToPresheaf _ _).map_isIso τ.hom
      haveI : IsIso (τ.hom.hom.app (op W')) := inferInstance
      exact ConcreteCategory.bijective_of_isIso _
    have hfun : (fun a : W' ⟶ U => (sectionPairPresheaf f W hS hX).map a.op sW) =
        (τ.hom.hom.app (op W')) ∘
          (fun a : W' ⟶ U => (sectionPairPresheaf f Ws hS hX).map a.op s) := by
      funext a
      have hnat := ConcreteCategory.congr_hom (τ.hom.hom.naturality a.op)
        (s : (sectionPairPresheaf f Ws hS hX).obj (op U))
      exact hnat.symm
    rw [hfun]
    exact hτbij.comp (hcartWs W')
  -- Vanishing at `U` gives epi of evaluation at `U` on `S₀.g`.
  have hepi : Epi ((SheafOfModules.evaluation
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (op U)).map
        S₀.g) :=
    (Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_cokernel_and_epi
      (SheafOfModules.evaluation
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (op U))
      hS₀ (fun n hn => hvan U sW hcartW n hn)).2
  have hsurjU : Function.Surjective ((SheafOfModules.evaluation
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (op U)).map
        S₀.g) :=
    (ModuleCat.epi_iff_surjective _).1 hepi
  -- The sections iso transports surjectivity back to `W`.
  obtain ⟨e⟩ := stackProperDirectImageSectionsIso f hS hX W U sW hcartW
  intro y
  have hsurjX₃ : Function.Surjective (fun t =>
      ((SheafOfModules.toSheaf _
        ⋙ (sheafSections _ AddCommGrpCat.{u + 1}).obj (op U)).map S₀.g) t) :=
    hsurjU
  obtain ⟨t, ht⟩ := hsurjX₃ (e.hom.app S₀.X₃ y)
  refine ⟨e.inv.app S₀.X₂ t, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app S₀.X₃)).1
  have hnat := ConcreteCategory.congr_hom (e.hom.naturality S₀.g)
    (e.inv.app S₀.X₂ t)
  have hinv := ConcreteCategory.congr_hom (e.inv_hom_id_app S₀.X₂) t
  simp only [ConcreteCategory.comp_apply, Functor.comp_map] at hnat hinv
  refine hnat.trans ?_
  exact (congrArg (fun z => ((SheafOfModules.toSheaf _
    ⋙ (sheafSections _ AddCommGrpCat.{u + 1}).obj (op U)).map S₀.g) z) hinv).trans
      ht

end HodgeAtoms.Stack
