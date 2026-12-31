module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat.etale_factor_of_space_rep_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A representable open immersion of stacks has pure relative dimension zero when tested on
scheme atlases after scheme base change. -/
@[blueprint "representable_open_immersion_pure_dim_zero"]
theorem representableOpenImmersion_pure_dim_zero {X Y : SchPseudofunctor.{u}}
    (f : Y.StrongTrans X)
    (h : representableOpenImmersion X Y f) : IsPureRelativeDimensionDMStacks f 0 := by
  classical
  intro T t
  obtain ⟨R, V, e, hjOpen⟩ := h.2.2 T t
  let j : V ⟶ T := yoneda.preimage (e.inv ≫ R.toBase)
  have hjOpen' : IsOpenImmersion j := hjOpen
  have hR : R.toBase = e.hom ≫ yoneda.map j := by
    simp [j]
  constructor
  · -- Existence of an étale surjective scheme atlas of `twoFiberProduct f t`:
    -- the equivalence `schemeStack V ≃ twoFiberProduct f t`.
    let eInv : (schemeStack V).toSchPseudofunctor.StrongTrans
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
      HodgeAtoms.Stack.ofPresheafHom e.inv
    let p : (schemeStack V).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t) :=
      eInv.vcomp R.bicategoricalEquivalence.hom
    have hFP_grpd : IsGroupoidValued
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t) := by
      intro b
      let _ : IsGroupoid (Y.obj ⟨op b⟩) := h.1 b
      let _ : IsGroupoid ((schemeStack T).toSchPseudofunctor.obj ⟨op b⟩) :=
        (schemeStack T).isGroupoid b
      refine ⟨fun {c₁ c₂} φ => ?_⟩
      have : IsIso φ.fst := IsGroupoid.all_isIso φ.fst
      have : IsIso φ.snd := IsGroupoid.all_isIso φ.snd
      refine ⟨⟨{ fst := (asIso φ.fst).inv
                 snd := (asIso φ.snd).inv
                 w := by
                   have hw := φ.w
                   calc (f.app ⟨op b⟩).toFunctor.map (asIso φ.fst).inv ≫ c₁.iso.hom
                       = (f.app ⟨op b⟩).toFunctor.map (asIso φ.fst).inv ≫
                           ((f.app ⟨op b⟩).toFunctor.map φ.fst ≫ c₂.iso.hom) ≫
                           (t.app ⟨op b⟩).toFunctor.map (asIso φ.snd).inv := by
                         rw [hw, Category.assoc, ← CategoryTheory.Functor.map_comp]
                         simp only [asIso_inv, IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
                     _ = c₂.iso.hom ≫ (t.app ⟨op b⟩).toFunctor.map (asIso φ.snd).inv := by
                         rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
                         simp only [asIso_inv, IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp] },
              ?_, ?_⟩⟩
      · apply CategoricalPullback.hom_ext
        · exact IsIso.hom_inv_id φ.fst
        · exact IsIso.hom_inv_id φ.snd
      · apply CategoricalPullback.hom_ext
        · exact IsIso.inv_hom_id φ.fst
        · exact IsIso.inv_hom_id φ.snd
    have hp_equiv : ∀ b : Scheme.{u}ᵒᵖ, (p.app ⟨b⟩).toFunctor.IsEquivalence := by
      intro b
      have h1 : (eInv.app ⟨b⟩).toFunctor.IsEquivalence := by
        let eHom : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).StrongTrans
            (schemeStack V).toSchPseudofunctor :=
          HodgeAtoms.Stack.ofPresheafHom e.hom
        refine Functor.IsEquivalence.mk' (eHom.app ⟨b⟩).toFunctor
          (NatIso.ofComponents (fun x => eqToIso (by
            rcases x with ⟨⟨x⟩⟩
            apply ULift.ext; apply Discrete.ext
            exact (congrFun (congrArg (fun m => m.app b) e.inv_hom_id) x).symm))
            (fun {x y} _ => Subsingleton.elim (α := x.down ⟶
              (((eInv.app ⟨b⟩).toFunctor ⋙ (eHom.app ⟨b⟩).toFunctor).obj y).down) _ _))
          (NatIso.ofComponents (fun x => eqToIso (by
            rcases x with ⟨⟨x⟩⟩
            apply ULift.ext; apply Discrete.ext
            exact congrFun (congrArg (fun m => m.app b) e.hom_inv_id) x))
            (fun {x y} _ => Subsingleton.elim (α :=
              (((eHom.app ⟨b⟩).toFunctor ⋙ (eInv.app ⟨b⟩).toFunctor).obj x).down ⟶ y.down) _ _))
      have h2 : (R.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.IsEquivalence :=
        R.isEquivalence b
      exact Functor.isEquivalence_trans (eInv.app ⟨b⟩).toFunctor
        (R.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor
    have hrep_of_id : ∀ (P : BaseHomProperty.{u}),
        (∀ S : Scheme.{u}, P (𝟙 (yoneda.obj S))) → IsRepresentableWith P p := by
      intro P hP
      refine ⟨(schemeStack V).isGroupoid, hFP_grpd, fun S s => ?_⟩
      let E : ∀ b : Scheme.{u}ᵒᵖ,
          CategoryTheory.Equivalence
            ((schemeStack V).toSchPseudofunctor.obj ⟨b⟩)
            ((TauCeti.Stack.twoFiberProduct.{u + 1, u} f t).obj ⟨b⟩) := fun b =>
        haveI := hp_equiv b
        (p.app ⟨b⟩).toFunctor.asEquivalence
      let equivF : ∀ b : Scheme.{u}ᵒᵖ,
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S)).obj ⟨b⟩ ⥤
            CategoricalPullback (p.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor := fun b =>
        { obj := fun x =>
            { fst := (E b).inverse.obj ((s.app ⟨b⟩).toFunctor.obj x)
              snd := x
              iso := (E b).counitIso.app ((s.app ⟨b⟩).toFunctor.obj x) }
          map := fun {x y} φ =>
            { fst := (E b).inverse.map ((s.app ⟨b⟩).toFunctor.map φ)
              snd := φ
              w := (E b).counitIso.hom.naturality ((s.app ⟨b⟩).toFunctor.map φ) }
          map_id := fun x => by
            apply CategoricalPullback.hom_ext
            · change (E b).inverse.map ((s.app ⟨b⟩).toFunctor.map (𝟙 x)) = 𝟙 _
              erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
            · rfl
          map_comp := fun φ ψ => by
            apply CategoricalPullback.hom_ext
            · change (E b).inverse.map ((s.app ⟨b⟩).toFunctor.map (φ ≫ ψ)) =
                (E b).inverse.map ((s.app ⟨b⟩).toFunctor.map φ) ≫
                  (E b).inverse.map ((s.app ⟨b⟩).toFunctor.map ψ)
              erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
            · rfl }
      have hEquiv : ∀ b : Scheme.{u}ᵒᵖ, (equivF b).IsEquivalence := fun b => by
        let invF :
            CategoricalPullback (p.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor ⥤
            (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S)).obj ⟨b⟩ :=
          { obj := fun y => y.snd
            map := fun ψ => ψ.snd }
        refine Functor.IsEquivalence.mk' invF
          (NatIso.ofComponents (fun x => Iso.refl x) (fun φ => by
            change φ ≫ 𝟙 _ = 𝟙 _ ≫ φ
            simp only [Category.comp_id, Category.id_comp]))
          (NatIso.ofComponents
            (fun y => CategoricalPullback.mkIso
              ((E b).inverse.mapIso y.iso.symm ≪≫ (E b).unitIso.symm.app y.fst)
              (Iso.refl y.snd)
              (by
                change (E b).functor.map ((E b).inverse.map y.iso.inv ≫ (E b).unitIso.inv.app y.fst) ≫
                    y.iso.hom =
                  (E b).counitIso.hom.app ((s.app ⟨b⟩).toFunctor.obj y.snd) ≫
                    (s.app ⟨b⟩).toFunctor.map (𝟙 y.snd)
                erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
                  Category.comp_id, Category.assoc]
                have hnat := (E b).counitIso.hom.naturality y.iso.inv
                have htri : (E b).functor.map ((E b).unitIso.inv.app y.fst) =
                    (E b).counitIso.hom.app ((E b).functor.obj y.fst) := by
                  have h' := (E b).functor_unitIso_comp y.fst
                  calc (E b).functor.map ((E b).unitIso.inv.app y.fst)
                      = (E b).functor.map ((E b).unitIso.inv.app y.fst) ≫
                          ((E b).functor.map ((E b).unitIso.hom.app y.fst) ≫
                            (E b).counitIso.hom.app ((E b).functor.obj y.fst)) := by
                        exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) h'.symm)
                    _ = (E b).functor.map ((E b).unitIso.inv.app y.fst ≫
                          (E b).unitIso.hom.app y.fst) ≫
                          (E b).counitIso.hom.app ((E b).functor.obj y.fst) := by
                        rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
                    _ = (E b).counitIso.hom.app ((E b).functor.obj y.fst) := by
                        rw [Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
                rw [htri, ← Category.assoc]
                erw [hnat]
                dsimp only [CategoryTheory.Functor.id_map]
                rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]))
            (fun {y₁ y₂} ψ => by
              apply CategoricalPullback.hom_ext
              · change (E b).inverse.map ((s.app ⟨b⟩).toFunctor.map ψ.snd) ≫
                    ((E b).inverse.map y₂.iso.inv ≫ (E b).unitIso.inv.app y₂.fst) =
                  ((E b).inverse.map y₁.iso.inv ≫ (E b).unitIso.inv.app y₁.fst) ≫ ψ.fst
                have hw : (s.app ⟨b⟩).toFunctor.map ψ.snd ≫ y₂.iso.inv =
                    y₁.iso.inv ≫ (E b).functor.map ψ.fst := by
                  calc (s.app ⟨b⟩).toFunctor.map ψ.snd ≫ y₂.iso.inv
                      = y₁.iso.inv ≫ (y₁.iso.hom ≫ (s.app ⟨b⟩).toFunctor.map ψ.snd) ≫ y₂.iso.inv := by
                        simp only [Category.assoc, Iso.inv_hom_id_assoc]
                    _ = y₁.iso.inv ≫ ((E b).functor.map ψ.fst ≫ y₂.iso.hom) ≫ y₂.iso.inv := by
                        rw [← ψ.w]; rfl
                    _ = y₁.iso.inv ≫ (E b).functor.map ψ.fst := by
                        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
                rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hw,
                  CategoryTheory.Functor.map_comp, Category.assoc]
                have hnat : (E b).inverse.map ((E b).functor.map ψ.fst) ≫
                      (E b).unitIso.inv.app y₂.fst =
                    (E b).unitIso.inv.app y₁.fst ≫ ψ.fst :=
                  (E b).unitIso.inv.naturality ψ.fst
                rw [hnat, Category.assoc]
              · change ψ.snd ≫ 𝟙 _ = 𝟙 _ ≫ ψ.snd
                simp only [Category.comp_id, Category.id_comp]))
      let R' : SpaceRep p s :=
        { space := yoneda.obj S
          isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj S
          equiv := equivF
          isEquivalence := hEquiv
          naturality := fun {b b'} u =>
            NatIso.ofComponents
              (fun x =>
                let eNat := (E b).counitIso.app ((s.app ⟨b⟩).toFunctor.obj x)
                let sIso := (Cat.Hom.toNatIso (s.naturality u.toLoc)).app x
                let pIso := (Cat.Hom.toNatIso (p.naturality u.toLoc)).app
                  ((E b).inverse.obj ((s.app ⟨b⟩).toFunctor.obj x))
                let φIso := ((E b').counitIso.app _) ≪≫ sIso ≪≫
                  (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f t).map u.toLoc).toFunctor.mapIso eNat.symm) ≪≫
                  pIso.symm
                let fstIso := (E b').fullyFaithfulFunctor.preimageIso φIso
                CategoricalPullback.mkIso fstIso (Iso.refl _) (by
                  have hpre : (E b').functor.map fstIso.hom = φIso.hom :=
                    (E b').fullyFaithfulFunctor.map_preimage _
                  have hmap_iso :
                      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p s u).obj ((equivF b).obj x)).iso.hom =
                        pIso.hom ≫
                          ((TauCeti.Stack.twoFiberProduct.{u + 1, u} f t).map u.toLoc).toFunctor.map eNat.hom ≫
                          sIso.inv := rfl
                  change (E b').functor.map fstIso.hom ≫
                      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p s u).obj ((equivF b).obj x)).iso.hom =
                    (E b').counitIso.hom.app _ ≫ (s.app ⟨b'⟩).toFunctor.map (𝟙 _)
                  erw [hpre, hmap_iso, CategoryTheory.Functor.map_id, Category.comp_id]
                  dsimp only [φIso, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
                  erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
                  erw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
                    CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
                  rfl))
              (fun {x y} φ => by
                rcases x with ⟨⟨x⟩⟩
                rcases y with ⟨⟨y⟩⟩
                have hxy : x = y := Discrete.eq_of_hom φ
                subst hxy
                have hφ : φ = 𝟙 _ := Discrete.hom_eq
                subst hφ
                exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
                  ((Category.id_comp _).trans
                    ((Category.comp_id _).symm.trans
                      (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm)))) }
      refine ⟨R', ?_⟩
      have htoBase : R'.toBase = 𝟙 (yoneda.obj S) := by
        ext b x
        rfl
      rw [htoBase]
      exact hP S
    refine ⟨V, p, hrep_of_id (HoldsViaSome @Etale) fun S => ?_,
      hrep_of_id (HoldsViaSome @Surjective) fun S => ?_⟩
    · refine ⟨⟨S, 𝟙 (yoneda.obj S), Spaces.EtaleAtlas.of_isIso (𝟙 (yoneda.obj S))⟩, ?_⟩
      change Etale (yoneda.preimage (𝟙 (yoneda.obj S) ≫ 𝟙 (yoneda.obj S)))
      simp only [Category.comp_id, Functor.preimage_id]
      infer_instance
    · refine ⟨⟨S, 𝟙 (yoneda.obj S), Spaces.EtaleAtlas.of_isIso (𝟙 (yoneda.obj S))⟩, ?_⟩
      change Surjective (yoneda.preimage (𝟙 (yoneda.obj S) ≫ 𝟙 (yoneda.obj S)))
      simp only [Category.comp_id, Functor.preimage_id]
      infer_instance
  · -- Every étale surjective scheme atlas composed with `snd` has pure relative dimension 0.
    intro U p hpEt _hpSurj
    obtain ⟨q, hqEt, hfac⟩ := etale_factor_of_spaceRep_scheme R e j hR p hpEt
    have : Etale q := hqEt
    have : IsOpenImmersion j := hjOpen'
    have : LocallyQuasiFinite q := LocallyQuasiFinite.of_formallyUnramified q
    have : LocallyQuasiFinite j := inferInstance
    have : LocallyQuasiFinite (q ≫ j) := inferInstance
    rw [hfac]
    exact PureRelativeDimension.of_locallyQuasiFinite (q ≫ j)

end HodgeAtoms.Stack
