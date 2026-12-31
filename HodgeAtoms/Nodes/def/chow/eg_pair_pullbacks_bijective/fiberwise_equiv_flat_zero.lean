module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat.etale_factor_of_space_rep_scheme
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A fibrewise equivalence of groupoid-valued pseudofunctors has trivial space representations
for all scheme base changes, hence is representable for any base-hom property holding on
identities and is flat of pure relative dimension zero. -/
@[blueprint "eg_pair_fiberwise_equiv_flat_zero"]
theorem fiberwiseEquiv_spaceRep_and_flatZero
    {X Y : SchPseudofunctor.{u}} (hX : IsGroupoidValued X) (hY : IsGroupoidValued Y)
    (p : X.StrongTrans Y) (hp : ∀ b : Scheme.{u}ᵒᵖ, (p.app ⟨b⟩).toFunctor.IsEquivalence) :
    (∀ (S : Scheme.{u}) (s : (schemeStack S).toSchPseudofunctor.StrongTrans Y),
      ∃ (R : SpaceRep p s) (hSpace : R.space = yoneda.obj S),
        eqToHom hSpace.symm ≫ R.toBase = 𝟙 (yoneda.obj S)) ∧
    (∀ (P : BaseHomProperty.{u}),
      (∀ S : Scheme.{u}, P (𝟙 (yoneda.obj S))) → IsRepresentableWith P p) ∧
    IsFlatMorphismDMStacks p ∧
    IsPureRelativeDimensionDMStacks p 0 := by
  classical
  have hRepGen : ∀ {X' Y' : SchPseudofunctor.{u}} (p' : X'.StrongTrans Y')
      (_hp' : ∀ b : Scheme.{u}ᵒᵖ, (p'.app ⟨b⟩).toFunctor.IsEquivalence)
      (S : Scheme.{u}) (s : (schemeStack S).toSchPseudofunctor.StrongTrans Y'),
      ∃ (R : SpaceRep p' s) (hSpace : R.space = yoneda.obj S),
        eqToHom hSpace.symm ≫ R.toBase = 𝟙 (yoneda.obj S) := by
    intro X' Y' p' hp' S s
    let Eqv : ∀ b : Scheme.{u}ᵒᵖ,
        CategoryTheory.Equivalence (X'.obj ⟨b⟩) (Y'.obj ⟨b⟩) := fun b =>
      haveI := hp' b
      (p'.app ⟨b⟩).toFunctor.asEquivalence
    let equivF : ∀ b : Scheme.{u}ᵒᵖ,
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S)).obj ⟨b⟩ ⥤
          CategoricalPullback (p'.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor := fun b =>
      { obj := fun z =>
          { fst := (Eqv b).inverse.obj ((s.app ⟨b⟩).toFunctor.obj z)
            snd := z
            iso := (Eqv b).counitIso.app ((s.app ⟨b⟩).toFunctor.obj z) }
        map := fun {z₁ z₂} φ =>
          { fst := (Eqv b).inverse.map ((s.app ⟨b⟩).toFunctor.map φ)
            snd := φ
            w := (Eqv b).counitIso.hom.naturality ((s.app ⟨b⟩).toFunctor.map φ) }
        map_id := fun z => by
          apply CategoricalPullback.hom_ext
          · change (Eqv b).inverse.map ((s.app ⟨b⟩).toFunctor.map (𝟙 z)) = 𝟙 _
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
          · rfl
        map_comp := fun φ ψ => by
          apply CategoricalPullback.hom_ext
          · change (Eqv b).inverse.map ((s.app ⟨b⟩).toFunctor.map (φ ≫ ψ)) =
              (Eqv b).inverse.map ((s.app ⟨b⟩).toFunctor.map φ) ≫
                (Eqv b).inverse.map ((s.app ⟨b⟩).toFunctor.map ψ)
            erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          · rfl }
    have hEquiv : ∀ b : Scheme.{u}ᵒᵖ, (equivF b).IsEquivalence := fun b => by
      let invF :
          CategoricalPullback (p'.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor ⥤
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S)).obj ⟨b⟩ :=
        { obj := fun y => y.snd
          map := fun ψ => ψ.snd }
      refine Functor.IsEquivalence.mk' invF
        (NatIso.ofComponents (fun z => Iso.refl z) (fun φ => by
          change φ ≫ 𝟙 _ = 𝟙 _ ≫ φ
          simp only [Category.comp_id, Category.id_comp]))
        (NatIso.ofComponents
          (fun y => CategoricalPullback.mkIso
            ((Eqv b).inverse.mapIso y.iso.symm ≪≫ (Eqv b).unitIso.symm.app y.fst)
            (Iso.refl y.snd)
            (by
              change (Eqv b).functor.map ((Eqv b).inverse.map y.iso.inv ≫ (Eqv b).unitIso.inv.app y.fst) ≫
                  y.iso.hom =
                (Eqv b).counitIso.hom.app ((s.app ⟨b⟩).toFunctor.obj y.snd) ≫
                  (s.app ⟨b⟩).toFunctor.map (𝟙 y.snd)
              erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
                Category.comp_id, Category.assoc]
              have hnat := (Eqv b).counitIso.hom.naturality y.iso.inv
              have htri : (Eqv b).functor.map ((Eqv b).unitIso.inv.app y.fst) =
                  (Eqv b).counitIso.hom.app ((Eqv b).functor.obj y.fst) := by
                have h' := (Eqv b).functor_unitIso_comp y.fst
                calc (Eqv b).functor.map ((Eqv b).unitIso.inv.app y.fst)
                    = (Eqv b).functor.map ((Eqv b).unitIso.inv.app y.fst) ≫
                        ((Eqv b).functor.map ((Eqv b).unitIso.hom.app y.fst) ≫
                          (Eqv b).counitIso.hom.app ((Eqv b).functor.obj y.fst)) := by
                      exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) h'.symm)
                  _ = (Eqv b).functor.map ((Eqv b).unitIso.inv.app y.fst ≫
                        (Eqv b).unitIso.hom.app y.fst) ≫
                        (Eqv b).counitIso.hom.app ((Eqv b).functor.obj y.fst) := by
                      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
                  _ = (Eqv b).counitIso.hom.app ((Eqv b).functor.obj y.fst) := by
                      rw [Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
              rw [htri, ← Category.assoc]
              erw [hnat]
              dsimp only [CategoryTheory.Functor.id_map]
              rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]))
          (fun {y₁ y₂} ψ => by
            apply CategoricalPullback.hom_ext
            · change (Eqv b).inverse.map ((s.app ⟨b⟩).toFunctor.map ψ.snd) ≫
                  ((Eqv b).inverse.map y₂.iso.inv ≫ (Eqv b).unitIso.inv.app y₂.fst) =
                ((Eqv b).inverse.map y₁.iso.inv ≫ (Eqv b).unitIso.inv.app y₁.fst) ≫ ψ.fst
              have hw : (s.app ⟨b⟩).toFunctor.map ψ.snd ≫ y₂.iso.inv =
                  y₁.iso.inv ≫ (Eqv b).functor.map ψ.fst := by
                calc (s.app ⟨b⟩).toFunctor.map ψ.snd ≫ y₂.iso.inv
                    = y₁.iso.inv ≫ (y₁.iso.hom ≫ (s.app ⟨b⟩).toFunctor.map ψ.snd) ≫ y₂.iso.inv := by
                      simp only [Category.assoc, Iso.inv_hom_id_assoc]
                  _ = y₁.iso.inv ≫ ((Eqv b).functor.map ψ.fst ≫ y₂.iso.hom) ≫ y₂.iso.inv := by
                      rw [← ψ.w]; rfl
                  _ = y₁.iso.inv ≫ (Eqv b).functor.map ψ.fst := by
                      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
              rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hw,
                CategoryTheory.Functor.map_comp, Category.assoc]
              have hnat : (Eqv b).inverse.map ((Eqv b).functor.map ψ.fst) ≫
                    (Eqv b).unitIso.inv.app y₂.fst =
                  (Eqv b).unitIso.inv.app y₁.fst ≫ ψ.fst :=
                (Eqv b).unitIso.inv.naturality ψ.fst
              rw [hnat, Category.assoc]
            · change ψ.snd ≫ 𝟙 _ = 𝟙 _ ≫ ψ.snd
              simp only [Category.comp_id, Category.id_comp]))
    let R' : SpaceRep p' s :=
      { space := yoneda.obj S
        isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj S
        equiv := equivF
        isEquivalence := hEquiv
        naturality := fun {b b'} u =>
          NatIso.ofComponents
            (fun z =>
              let eNat := (Eqv b).counitIso.app ((s.app ⟨b⟩).toFunctor.obj z)
              let sIso := (Cat.Hom.toNatIso (s.naturality u.toLoc)).app z
              let pIso := (Cat.Hom.toNatIso (p'.naturality u.toLoc)).app
                ((Eqv b).inverse.obj ((s.app ⟨b⟩).toFunctor.obj z))
              let φIso := ((Eqv b').counitIso.app _) ≪≫ sIso ≪≫
                ((Y'.map u.toLoc).toFunctor.mapIso eNat.symm) ≪≫ pIso.symm
              let fstIso := (Eqv b').fullyFaithfulFunctor.preimageIso φIso
              CategoricalPullback.mkIso fstIso (Iso.refl _) (by
                have hpre : (Eqv b').functor.map fstIso.hom = φIso.hom :=
                  (Eqv b').fullyFaithfulFunctor.map_preimage _
                have hmap_iso :
                    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p' s u).obj ((equivF b).obj z)).iso.hom =
                      pIso.hom ≫ (Y'.map u.toLoc).toFunctor.map eNat.hom ≫ sIso.inv := rfl
                change (Eqv b').functor.map fstIso.hom ≫
                    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p' s u).obj ((equivF b).obj z)).iso.hom =
                  (Eqv b').counitIso.hom.app _ ≫ (s.app ⟨b'⟩).toFunctor.map (𝟙 _)
                erw [hpre, hmap_iso, CategoryTheory.Functor.map_id, Category.comp_id]
                dsimp only [φIso, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
                erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
                erw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
                  CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
                rfl))
            (fun {z₁ z₂} φ => by
              rcases z₁ with ⟨⟨z₁⟩⟩
              rcases z₂ with ⟨⟨z₂⟩⟩
              have hxy : z₁ = z₂ := Discrete.eq_of_hom φ
              subst hxy
              have hφ : φ = 𝟙 _ := Discrete.hom_eq
              subst hφ
              exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
                ((Category.id_comp _).trans
                  ((Category.comp_id _).symm.trans
                    (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm)))) }
    have htoBase : eqToHom (rfl : yoneda.obj S = R'.space) ≫ R'.toBase = 𝟙 (yoneda.obj S) := by
      rw [eqToHom_refl, Category.id_comp]
      ext b z
      rfl
    exact ⟨R', rfl, htoBase⟩
  have hRepPropGen : ∀ {X' Y' : SchPseudofunctor.{u}} (hX' : IsGroupoidValued X')
      (hY' : IsGroupoidValued Y') (p' : X'.StrongTrans Y')
      (_hp' : ∀ b : Scheme.{u}ᵒᵖ, (p'.app ⟨b⟩).toFunctor.IsEquivalence)
      (P : BaseHomProperty.{u}),
      (∀ S : Scheme.{u}, P (𝟙 (yoneda.obj S))) → IsRepresentableWith P p' := by
    intro X' Y' hX' hY' p' hp' P hP
    refine ⟨hX', hY', fun S s => ?_⟩
    obtain ⟨R', hS, hB⟩ := hRepGen p' hp' S s
    rcases R' with ⟨sp, isAlg, eqv, isEqv, nat⟩
    dsimp only at hS hB
    subst hS
    simp only [eqToHom_refl, Category.id_comp] at hB
    refine ⟨⟨yoneda.obj S, isAlg, eqv, isEqv, nat⟩, ?_⟩
    rw [hB]
    exact hP S
  have hEtAll : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans Y)
      (U : Scheme.{u})
      (q : (schemeStack U).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      Etale (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (q.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)))) := by
    intro T t U q hqEt
    obtain ⟨R', hSpace, hBase⟩ := hRepGen p hp T t
    have hR : R'.toBase = (eqToIso hSpace).hom ≫ yoneda.map (𝟙 T) := by
      change R'.toBase = eqToHom hSpace ≫ yoneda.map (𝟙 T)
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      have h1 := congrArg (eqToHom hSpace ≫ ·) hBase
      simpa only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] using h1
    obtain ⟨f, hfEt, hfac⟩ :=
      etale_factor_of_spaceRep_scheme R' (eqToIso hSpace) (𝟙 T) hR q hqEt
    rw [hfac, Category.comp_id]
    exact hfEt
  refine ⟨fun S s => hRepGen p hp S s, hRepPropGen hX hY p hp, ?_, ?_⟩
  · intro T t U q hqEt _hqSurj
    have : Etale (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (q.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)))) :=
      hEtAll T t U q hqEt
    exact inferInstance
  · intro T t
    constructor
    · obtain ⟨R', hSpace, _hBase⟩ := hRepGen p hp T t
      let eInv : (schemeStack T).toSchPseudofunctor.StrongTrans
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space) :=
        HodgeAtoms.Stack.ofPresheafHom (eqToIso hSpace).inv
      let q : (schemeStack T).toSchPseudofunctor.StrongTrans
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} p t) :=
        eInv.vcomp R'.bicategoricalEquivalence.hom
      have hFP_grpd : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} p t) := by
        intro b
        let _ : IsGroupoid (X.obj ⟨op b⟩) := hX b
        let _ : IsGroupoid ((schemeStack T).toSchPseudofunctor.obj ⟨op b⟩) :=
          (schemeStack T).isGroupoid b
        refine ⟨fun {c₁ c₂} φ => ?_⟩
        have : IsIso φ.fst := IsGroupoid.all_isIso φ.fst
        have : IsIso φ.snd := IsGroupoid.all_isIso φ.snd
        refine ⟨⟨{ fst := (asIso φ.fst).inv
                   snd := (asIso φ.snd).inv
                   w := by
                     have hw := φ.w
                     calc (p.app ⟨op b⟩).toFunctor.map (asIso φ.fst).inv ≫ c₁.iso.hom
                         = (p.app ⟨op b⟩).toFunctor.map (asIso φ.fst).inv ≫
                             ((p.app ⟨op b⟩).toFunctor.map φ.fst ≫ c₂.iso.hom) ≫
                             (t.app ⟨op b⟩).toFunctor.map (asIso φ.snd).inv := by
                           erw [hw, Category.assoc, ← CategoryTheory.Functor.map_comp]
                           simp only [asIso_inv, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
                             Category.comp_id]
                       _ = c₂.iso.hom ≫ (t.app ⟨op b⟩).toFunctor.map (asIso φ.snd).inv := by
                           erw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
                           simp only [asIso_inv, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
                             Category.id_comp] },
                ?_, ?_⟩⟩
        · apply CategoricalPullback.hom_ext
          · exact IsIso.hom_inv_id φ.fst
          · exact IsIso.hom_inv_id φ.snd
        · apply CategoricalPullback.hom_ext
          · exact IsIso.inv_hom_id φ.fst
          · exact IsIso.inv_hom_id φ.snd
      have hq_equiv : ∀ b : Scheme.{u}ᵒᵖ, (q.app ⟨b⟩).toFunctor.IsEquivalence := by
        intro b
        have h1 : (eInv.app ⟨b⟩).toFunctor.IsEquivalence := by
          let eHom : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space).StrongTrans
              (schemeStack T).toSchPseudofunctor :=
            HodgeAtoms.Stack.ofPresheafHom (eqToIso hSpace).hom
          refine Functor.IsEquivalence.mk' (eHom.app ⟨b⟩).toFunctor
            (NatIso.ofComponents (fun z => eqToIso (by
              rcases z with ⟨⟨z⟩⟩
              apply ULift.ext; apply Discrete.ext
              exact (congrFun (congrArg (fun m => m.app b) (eqToIso hSpace).inv_hom_id) z).symm))
              (fun {z₁ z₂} _ => Subsingleton.elim (α := z₁.down ⟶
                (((eInv.app ⟨b⟩).toFunctor ⋙ (eHom.app ⟨b⟩).toFunctor).obj z₂).down) _ _))
            (NatIso.ofComponents (fun z => eqToIso (by
              rcases z with ⟨⟨z⟩⟩
              apply ULift.ext; apply Discrete.ext
              exact congrFun (congrArg (fun m => m.app b) (eqToIso hSpace).hom_inv_id) z))
              (fun {z₁ z₂} _ => Subsingleton.elim (α :=
                (((eHom.app ⟨b⟩).toFunctor ⋙ (eInv.app ⟨b⟩).toFunctor).obj z₁).down ⟶ z₂.down) _ _))
        have h2 : (R'.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.IsEquivalence :=
          R'.isEquivalence b
        exact Functor.isEquivalence_trans (eInv.app ⟨b⟩).toFunctor
          (R'.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor
      refine ⟨T, q, hRepPropGen (schemeStack T).isGroupoid hFP_grpd q hq_equiv
          (HoldsViaSome @Etale) fun S => ?_,
        hRepPropGen (schemeStack T).isGroupoid hFP_grpd q hq_equiv
          (HoldsViaSome @Surjective) fun S => ?_⟩
      · refine ⟨⟨S, 𝟙 (yoneda.obj S), Spaces.EtaleAtlas.of_isIso (𝟙 (yoneda.obj S))⟩, ?_⟩
        change Etale (yoneda.preimage (𝟙 (yoneda.obj S) ≫ 𝟙 (yoneda.obj S)))
        simp only [Category.comp_id, Functor.preimage_id]
        infer_instance
      · refine ⟨⟨S, 𝟙 (yoneda.obj S), Spaces.EtaleAtlas.of_isIso (𝟙 (yoneda.obj S))⟩, ?_⟩
        change Surjective (yoneda.preimage (𝟙 (yoneda.obj S) ≫ 𝟙 (yoneda.obj S)))
        simp only [Category.comp_id, Functor.preimage_id]
        infer_instance
    · intro U q hqEt _hqSurj
      have : Etale (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
          (q.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)))) :=
        hEtAll T t U q hqEt
      have hSm : SmoothOfRelativeDimension 0
          (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
            (q.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)))) := inferInstance
      exact ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hSm).2

end HodgeAtoms.Stack
