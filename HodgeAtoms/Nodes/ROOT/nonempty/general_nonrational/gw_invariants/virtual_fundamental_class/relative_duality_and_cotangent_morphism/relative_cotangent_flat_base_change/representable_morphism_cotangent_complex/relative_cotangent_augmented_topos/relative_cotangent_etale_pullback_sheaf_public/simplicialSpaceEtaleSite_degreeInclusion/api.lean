module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_sheaf_public.simplicialSpaceEtaleSite_degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_sheaf_public.simplicialSpaceEtaleSite_degreeInclusion

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w t

attribute [local instance] CategoryTheory.uliftCategory



variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- The presheaf of lifts of an étale representable `V → X` along the relative Čech
augmentation is a sheaf for the total small étale topology. -/
@[blueprint "relative_cotangent_etale_pullback_sheaf"]
theorem relativeCechEtalePullbackRepresentable_isSheaf (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    Presheaf.IsSheaf
      (SimplicialSpaceEtaleSite.topology
        (strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1}
            (C := AlgebraicGeometry.Scheme.{u}) f a.map)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))
      (relativeCechEtalePullbackRepresentable hS f hf a V) := by
  let D := strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1}
      (C := AlgebraicGeometry.Scheme.{u}) f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
  let P := relativeCechEtalePullbackRepresentable hS f hf a V
  refine simplicialSpaceEtaleSite_isSheaf_of_degreewise D P (fun m => ?_)
  let ι := simplicialSpaceEtaleSite_degreeInclusion D
  let ιObj (m : SemiSimplexCategoryᵒᵖ)
      (A : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor) :
      SimplicialSpaceEtaleSite D :=
    (ι m).obj A
  let A₀ (m : SemiSimplexCategoryᵒᵖ)
      (A : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor) :
      AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor :=
    ⟨A.V, HodgeAtoms.Stack.ofPresheafHom
        ((ιObj m A).obj.hom).hom,
      (isEtaleSpaceHom_iff _).1 (ιObj m A).property⟩
  have hex (m : SemiSimplexCategoryᵒᵖ)
      (A : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor) :
      ∃ e : A ≅ A₀ m A, EtaleSiteHom.φ e.hom = 𝟙 A.V := by
    obtain ⟨φ₀, hφ₀, e, he⟩ := (algebraicSpace_etaleSite_comparison (D.obj m)).1 A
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
      (A : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor) :
      A ≅ A₀ m A :=
    (hex m A).choose
  have heA (m : SemiSimplexCategoryᵒᵖ)
      (A : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor) :
      EtaleSiteHom.φ (eA m A).hom = 𝟙 A.V :=
    (hex m A).choose_spec
  have heA_inv (m : SemiSimplexCategoryᵒᵖ)
      (A : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor) :
      EtaleSiteHom.φ (eA m A).inv = 𝟙 A.V := by
    have h := congrArg EtaleSiteHom.φ (eA m A).hom_inv_id
    change EtaleSiteHom.φ (eA m A).hom ≫ EtaleSiteHom.φ (eA m A).inv = 𝟙 A.V at h
    rw [heA m A, Category.id_comp] at h
    exact h
  have hι_w (m : SemiSimplexCategoryᵒᵖ)
      {A B : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor}
      (h : A ⟶ B) :
      EtaleSiteHom.φ h ≫ (ιObj m B).obj.hom = (ιObj m A).obj.hom := by
    have hw := ((ι m).map h).hom.w
    change EtaleSiteHom.φ h ≫ (ιObj m B).obj.hom = (ιObj m A).obj.hom ≫ D.map (𝟙 m) at hw
    dsimp only [ιObj, ι, simplicialSpaceEtaleSite_degreeInclusion] at hw ⊢
    rwa [D.map_id, Category.comp_id] at hw
  let gm := relativeCechSourceAugmentation hS f hf a m
  let hDm := algebraicSpace_isDeligneMumford (D.obj m)
  let SP := sectionPairPresheaf gm V hX hDm
  have hSP : Presieve.IsSheaf (etaleTopology (ofAlgSpace (D.obj m)).toSchPseudofunctor) SP :=
    (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mp (sectionPairPresheaf_isSheaf gm V hX hDm)
  let flipIso (A : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor) :
      ((ι m).op ⋙ P).obj (op A) ≅ SP.obj (op (A₀ m A)) :=
    { hom := TypeCat.ofHom (fun q => ⟨q.liftedMap, q.comparison.symm⟩)
      inv := TypeCat.ofHom (fun q => relativeCechEtaleLift.mk q.1 q.2.symm)
      hom_inv_id := by ext ⟨_, _⟩; rfl
      inv_hom_id := by ext ⟨_, _⟩; rfl }
  have hres_app_gen : ∀ {U₁ U₂ : SimplicialSpaceEtaleSite D} (r : U₁ ⟶ U₂)
      (e : relativeCechEtaleObjectAugmentation hS f hf a U₁ ≅
        HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom ≫
          relativeCechEtaleObjectAugmentation hS f hf a U₂)
      (q : relativeCechEtaleLift hS f hf a U₂ V)
      (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : U₁.obj.left.obj.obj T.as),
      ((relativeCechEtaleLift.restrict hS f hf a r (V := V) e q).comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ =
        (e.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
          (q.comparison.hom.as.app T).toNatTrans.app ⟨⟨r.hom.left.hom.app T.as x⟩⟩ := by
    intro U₁ U₂ r e q T x
    dsimp only [relativeCechEtaleLift.restrict, relativeCechEtaleLiftRestrict, Iso.trans_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_inv_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
    rfl
  have hres_app : ∀ {U₁ U₂ : SimplicialSpaceEtaleSite D} (r : U₁ ⟶ U₂)
      (q : relativeCechEtaleLift hS f hf a U₂ V)
      (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : U₁.obj.left.obj.obj T.as),
      ((P.map r.op q).comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ =
        ((relativeCechEtaleAugmentationNaturality hS f hf a r).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
          (q.comparison.hom.as.app T).toNatTrans.app ⟨⟨r.hom.left.hom.app T.as x⟩⟩ :=
    fun r q T x => hres_app_gen r (relativeCechEtaleAugmentationNaturality hS f hf a r) q T x
  have hnat_id_right : ∀ {A₁ A₂ : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor}
      (r : (ι m).obj A₁ ⟶ (ι m).obj A₂),
      r.hom.right = 𝟙 m →
      ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : A₁.V.obj.obj T.as),
        HEq (((relativeCechEtaleAugmentationNaturality hS f hf a r).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
          (((relativeCechSourceAugmentationNaturality hS f hf a (𝟙 m)).inv.as.app T).toNatTrans.app
            ⟨⟨(ιObj m A₁).obj.hom.hom.app T.as x⟩⟩) := by
    intro A₁ A₂ r hr T x
    have hdisc_map : ∀ {a b : (D.obj m).obj.obj T.as}
        (α : (ULift.up.{u + 1} (Discrete.mk a)) ⟶ (ULift.up.{u + 1} (Discrete.mk b))),
        HEq ((gm.app T).toFunctor.map α)
          (𝟙 ((gm.app T).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk a)))) := by
      intro a b α
      have hab : a = b := Discrete.eq_of_hom α
      subst hab
      have hα : α = 𝟙 _ := rfl
      erw [hα, CategoryTheory.Functor.map_id]
    have hcomp_id_heq : ∀ {x₁ x₂ x₃ : (X.toSchPseudofunctor.obj T : Type (u + 1))}
        (u : x₁ ⟶ x₂) (v : x₂ ⟶ x₃), x₂ = x₃ → HEq v (𝟙 x₂) → HEq (u ≫ v) u := by
      rintro x₁ x₂ x₃ u v rfl hv
      rw [eq_of_heq hv, Category.comp_id]
    have hgen : ∀ (e : HodgeAtoms.Stack.ofPresheafHom (D.map r.hom.right).hom ≫
          relativeCechSourceAugmentation hS f hf a m ≅
        relativeCechSourceAugmentation hS f hf a m)
        (h : HodgeAtoms.Stack.ofPresheafHom (ιObj m A₁).obj.hom.hom ≫
            HodgeAtoms.Stack.ofPresheafHom (D.map r.hom.right).hom ≅
          HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom ≫
            HodgeAtoms.Stack.ofPresheafHom (ιObj m A₂).obj.hom.hom),
        HEq (((Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom (ιObj m A₁).obj.hom.hom) e.symm ≪≫
          (Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom (ιObj m A₁).obj.hom.hom)
            (HodgeAtoms.Stack.ofPresheafHom (D.map r.hom.right).hom) gm).symm ≪≫
          Bicategory.whiskerRightIso h gm ≪≫
          Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom)
            (HodgeAtoms.Stack.ofPresheafHom (ιObj m A₂).obj.hom.hom) gm).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
          ((e.inv.as.app T).toNatTrans.app ⟨⟨(ιObj m A₁).obj.hom.hom.app T.as x⟩⟩) := by
      intro e h
      dsimp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
        Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_inv_app, Cat.associator_hom_app]
      erw [Category.comp_id, eqToHom_refl, Category.id_comp]
      have hmap_w : HEq ((gm.app T).toFunctor.map ((h.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩))
          (𝟙 ((gm.app T).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk
            (((D.map r.hom.right).hom.app T.as) ((ιObj m A₁).obj.hom.hom.app T.as x)))))) :=
        hdisc_map ((h.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
      have heq_target : (D.map r.hom.right).hom.app T.as ((ιObj m A₁).obj.hom.hom.app T.as x) =
          (ιObj m A₂).obj.hom.hom.app T.as (r.hom.left.hom.app T.as x) :=
        congrArg (fun φ : A₁.V ⟶ D.obj m => φ.hom.app T.as x) r.hom.w.symm
      exact hcomp_id_heq
        ((e.inv.as.app T).toNatTrans.app ⟨⟨(ιObj m A₁).obj.hom.hom.app T.as x⟩⟩)
        ((gm.app T).toFunctor.map ((h.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩))
        (congrArg (fun z => (gm.app T).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk z))) heq_target)
        hmap_w
    have hstep : HEq (((relativeCechEtaleAugmentationNaturality hS f hf a r).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
        (((relativeCechSourceAugmentationNaturality hS f hf a r.hom.right).inv.as.app T).toNatTrans.app
          ⟨⟨(ιObj m A₁).obj.hom.hom.app T.as x⟩⟩) := by
      rw [relativeCechEtaleAugmentationNaturality_eq hS f hf a r]
      exact hgen (relativeCechSourceAugmentationNaturality hS f hf a r.hom.right)
        ((CategoryTheory.Pseudofunctor.ofPresheafMapComp
            (ιObj m A₁).obj.hom.hom (D.map r.hom.right).hom).symm ≪≫
          eqToIso (congrArg (fun z => HodgeAtoms.Stack.ofPresheafHom z)
            (congrArg InducedCategory.Hom.hom r.hom.w).symm) ≪≫
          CategoryTheory.Pseudofunctor.ofPresheafMapComp
            r.hom.left.hom (ιObj m A₂).obj.hom.hom)
    refine hstep.trans ?_
    rw [hr]
    exact HEq.rfl
  let natIso : (ι m).op ⋙ P ≅ SP :=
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
        change P.map ((ι m).map k).op ≫ (flipIso B').hom ≫ SP.map (eA m B').hom.op =
          ((flipIso A').hom ≫ SP.map (eA m A').hom.op) ≫ SP.map k.op
        rw [Category.assoc, hright, ← Category.assoc, ← Category.assoc]
        congr 1
        ext q
        have hsig : ∀ {φ₁ φ₂ : B'.V ⟶ V.V} (hφ : φ₁ = φ₂)
            (e₁ : @Iso ((ofAlgSpace B'.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
              (Pseudofunctor.StrongTrans.homCategory (F := (ofAlgSpace B'.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
              (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom φ₁.hom) V.v)
              (Pseudofunctor.StrongTrans.vcomp (A₀ m B').v gm))
            (e₂ : @Iso ((ofAlgSpace B'.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
              (Pseudofunctor.StrongTrans.homCategory (F := (ofAlgSpace B'.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
              (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom φ₂.hom) V.v)
              (Pseudofunctor.StrongTrans.vcomp (A₀ m B').v gm)),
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
        refine hsig (congrArg (· ≫ q.liftedMap) hk₀φ.symm) _ _ (fun T x => ?_)
        have hL : (((P.map ((ι m).map k).op q).comparison.symm.inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩) =
            ((relativeCechEtaleAugmentationNaturality hS f hf a ((ι m).map k)).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
              (q.comparison.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩ :=
          hres_app ((ι m).map k) q T x
        have hId_eq : P.map (𝟙 ((ι m).obj A')).op q = q :=
          (relativeCechEtaleLiftRestrict_functorial hS f hf a V).1 ((ι m).obj A') q
        have hId_app : HEq
            (((relativeCechEtaleAugmentationNaturality hS f hf a (𝟙 ((ι m).obj A'))).hom.as.app T).toNatTrans.app
              ⟨⟨k.φ.hom.app T.as x⟩⟩ ≫ (q.comparison.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩)
            ((q.comparison.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) := by
          have h1 := hres_app (𝟙 ((ι m).obj A')) q T (k.φ.hom.app T.as x)
          have h2 : ∀ {p₁ p₂ : relativeCechEtaleLift hS f hf a ((ι m).obj A') V}, p₁ = p₂ →
              HEq ((p₁.comparison.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩)
                ((p₂.comparison.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) := by
            rintro _ _ rfl; rfl
          exact (heq_of_eq h1.symm).trans (h2 hId_eq)
        have hφ_eq : (ιObj m B').obj.hom.hom.app T.as x =
            (ιObj m A').obj.hom.hom.app T.as (k.φ.hom.app T.as x) :=
          congrArg (fun φ : B'.V ⟶ D.obj m => φ.hom.app T.as x) (hι_w m k).symm
        have hnat_eq : HEq
            (((relativeCechEtaleAugmentationNaturality hS f hf a ((ι m).map k)).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
            (((relativeCechEtaleAugmentationNaturality hS f hf a (𝟙 ((ι m).obj A'))).hom.as.app T).toNatTrans.app
              ⟨⟨k.φ.hom.app T.as x⟩⟩) := by
          have h1 := hnat_id_right ((ι m).map k) rfl T x
          have h2 := hnat_id_right (𝟙 ((ι m).obj A')) rfl T (k.φ.hom.app T.as x)
          refine h1.trans (HEq.trans ?_ h2.symm)
          rw [hφ_eq]
        have hL_heq : HEq (((P.map ((ι m).map k).op q).comparison.symm.inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
            ((q.comparison.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) := by
          rw [hL]
          have hcomp_heq : ∀ {x₁ x₁' x₂ x₃ : (X.toSchPseudofunctor.obj T : Type (u + 1))}
              (u : x₁ ⟶ x₂) (u' : x₁' ⟶ x₂) (v : x₂ ⟶ x₃),
              x₁ = x₁' → HEq u u' → HEq (u ≫ v) (u' ≫ v) := by
            rintro x₁ x₁' x₂ x₃ u u' v rfl hu
            rw [eq_of_heq hu]
          have hdom : (gm.app T).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk ((ιObj m B').obj.hom.hom.app T.as x))) =
              (gm.app T).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk ((ιObj m A').obj.hom.hom.app T.as (k.φ.hom.app T.as x)))) :=
            congrArg (fun z => (gm.app T).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk z))) hφ_eq
          exact (hcomp_heq _ _ _ hdom hnat_eq).trans hId_app
        have hR_heq : HEq ((((SP.map k₀.op ⟨q.liftedMap, q.comparison.symm⟩).2.inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩))
            ((q.comparison.hom.as.app T).toNatTrans.app ⟨⟨k.φ.hom.app T.as x⟩⟩) := by
          have hα_disc : HEq ((gm.app T).toFunctor.map (k₀.α T.as x).hom)
              (𝟙 ((gm.app T).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk ((ιObj m B').obj.hom.hom.app T.as x))))) := by
            have hgen : ∀ {a b : (D.obj m).obj.obj T.as}
                (α : (ULift.up.{u + 1} (Discrete.mk a)) ⟶ (ULift.up.{u + 1} (Discrete.mk b))),
                HEq ((gm.app T).toFunctor.map α)
                  (𝟙 ((gm.app T).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk a)))) := by
              intro a b α
              have hab : a = b := Discrete.eq_of_hom α
              subst hab
              have hα : α = 𝟙 _ := rfl
              erw [hα, CategoryTheory.Functor.map_id]
            exact hgen (k₀.α T.as x).hom
          have hid_comp_heq : ∀ {x₁ x₂ x₃ : (X.toSchPseudofunctor.obj T : Type (u + 1))}
              (u : x₁ ⟶ x₂) (v : x₂ ⟶ x₃), x₁ = x₂ → HEq u (𝟙 x₁) → HEq (u ≫ v) v := by
            rintro x₁ x₂ x₃ u v rfl hu
            rw [eq_of_heq hu, Category.id_comp]
          have hdom : (gm.app T).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk ((ιObj m B').obj.hom.hom.app T.as x))) =
              (gm.app T).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk ((ιObj m A').obj.hom.hom.app T.as (k₀.φ.hom.app T.as x)))) := by
            rw [hk₀φ]
            exact congrArg (fun z => (gm.app T).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk z))) hφ_eq
          have hstep : HEq
              ((gm.app T).toFunctor.map (k₀.α T.as x).hom ≫
                (q.comparison.hom.as.app T).toNatTrans.app ⟨⟨k₀.φ.hom.app T.as x⟩⟩)
              ((q.comparison.hom.as.app T).toNatTrans.app ⟨⟨k₀.φ.hom.app T.as x⟩⟩) :=
            hid_comp_heq _ _ hdom hα_disc
          refine HEq.trans ?_ (hstep.trans ?_)
          · exact heq_of_eq rfl
          · rw [hk₀φ]
        exact hL_heq.trans hR_heq.symm)
  exact Presieve.isSheaf_iso (etaleTopology (ofAlgSpace (D.obj m)).toSchPseudofunctor) natIso.symm hSP

end HodgeAtoms.Stack
