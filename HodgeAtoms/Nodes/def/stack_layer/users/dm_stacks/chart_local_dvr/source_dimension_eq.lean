module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.whole_atlas
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

/-!
# A normalization has the dimension of the substack it normalizes
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `X` be a stack over a separated Noetherian scheme `B`, `W` an integral closed substack of
`X` and `N` a normalization datum of `W`. The source of `N` has the same dimension as `W`. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_local_dvr.source_dimension_eq"]
theorem source_dimension_eq {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (X : StackOver B) (W : IntegralClosedSubstack X)
    (N : normalizationDatum X W) : N.sourceWhole.dimension = W.dimension := by
  obtain ⟨T, t, hte, hts⟩ := W.etaleAtlas_exists
  have hWdim : topologicalKrullDim T = W.dimension := W.dimension_eq_atlas T t hte hts
  have hbc : ∃ (T' : Scheme.{u}) (f : T' ⟶ T)
      (t' : StackInGroupoids.Hom (schemeStack T') N.sourceWhole.W.toStack),
      IsFinite f ∧ Function.Surjective f.base ∧
      IsRepresentableWith (HoldsViaSome @Etale) t' ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t' := by
    let nu : N.source.X.toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor := N.nu.left
    obtain ⟨R, hRfin⟩ := N.finite.2.2 T t
    obtain ⟨T', e, hf_fin⟩ := (finite_presheaf_iff R.toBase).mp hRfin
    let R : SpaceRep nu t := R
    let f : T' ⟶ T := yoneda.preimage (e.hom ≫ R.toBase)
    let ePS : (schemeStack T').toSchPseudofunctor ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
      HodgeAtoms.Stack.ofPresheafHom e.hom
    let t'_S : StackInGroupoids.Hom (schemeStack T') N.source.X :=
      ePS ≫ R.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} nu t
    have hbase : ∀ (P : BaseHomProperty.{u}),
        IsRepresentableWith P t → IsRepresentableWith P t'_S := by
      intro P htP
      refine ⟨(schemeStack T').isGroupoid, N.source.X.isGroupoid, ?_⟩
      intro U u
      obtain ⟨Q, hQ⟩ := htP.2.2 U (u.vcomp nu)
      let eInvPS : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶ (schemeStack T').toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom e.inv
      have thinT' : ∀ (b : Scheme.{u}ᵒᵖ)
          (x y : (schemeStack T').toSchPseudofunctor.obj ⟨b⟩) (k l : x ⟶ y), k = l := by
        intro b x y k l
        let x' : ULift.{u + 1} (Discrete ((yoneda.obj T').obj b)) := x
        let y' : ULift.{u + 1} (Discrete ((yoneda.obj T').obj b)) := y
        exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
      have thinR : ∀ (b : Scheme.{u}ᵒᵖ)
          (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) (k l : x ⟶ y), k = l := by
        intro b x y k l
        let x' : ULift.{u + 1} (Discrete (R.space.obj b)) := x
        let y' : ULift.{u + 1} (Discrete (R.space.obj b)) := y
        exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
      let eEquiv (b : Scheme.{u}ᵒᵖ) :
          CategoryTheory.Equivalence.{u, u} ((schemeStack T').toSchPseudofunctor.obj ⟨b⟩)
            ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) :=
        CategoryTheory.Equivalence.mk
          (ePS.app ⟨b⟩).toFunctor
          (eInvPS.app ⟨b⟩).toFunctor
          (NatIso.ofComponents
            (fun x => eqToIso (by
              cases x with | up x => cases x with | mk x =>
              change ULift.up (Discrete.mk x) =
                ULift.up (Discrete.mk (e.inv.app b (e.hom.app b x)))
              have h := congrArg (fun φ : yoneda.obj T' ⟶ yoneda.obj T' => φ.app b x) e.hom_inv_id
              exact congrArg (fun y => ULift.up (Discrete.mk y)) h.symm))
            (fun _ => thinT' b _ _ _ _))
          (NatIso.ofComponents
            (fun x => eqToIso (by
              cases x with | up x => cases x with | mk x =>
              change ULift.up (Discrete.mk (e.hom.app b (e.inv.app b x))) =
                ULift.up (Discrete.mk x)
              have h := congrArg (fun φ : R.space ⟶ R.space => φ.app b x) e.inv_hom_id
              exact congrArg (fun y => ULift.up (Discrete.mk y)) h))
            (fun _ => thinR b _ _ _ _))
      let E' (b : Scheme.{u}ᵒᵖ) :
          CategoryTheory.Equivalence.{u, u} ((schemeStack T').toSchPseudofunctor.obj ⟨b⟩)
            (CategoricalPullback (nu.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :=
        (eEquiv b).trans (letI := R.isEquivalence b; (R.equiv b).asEquivalence)
      let Φ (b : Scheme.{u}ᵒᵖ) :
          CategoricalPullback (t.app ⟨b⟩).toFunctor ((u.vcomp nu).app ⟨b⟩).toFunctor ⥤
            CategoricalPullback (t'_S.app ⟨b⟩).toFunctor (u.app ⟨b⟩).toFunctor :=
        { obj := fun z =>
            let pz : CategoricalPullback (nu.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
              CategoricalPullback.mk ((u.app ⟨b⟩).toFunctor.obj z.snd) z.fst z.iso.symm
            CategoricalPullback.mk ((E' b).inverse.obj pz) z.snd
              ((CategoricalPullback.π₁ _ _).mapIso ((E' b).counitIso.app pz))
          map := fun {z₁ z₂} k =>
            let pz₁ : CategoricalPullback (nu.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
              CategoricalPullback.mk ((u.app ⟨b⟩).toFunctor.obj z₁.snd) z₁.fst z₁.iso.symm
            let pz₂ : CategoricalPullback (nu.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
              CategoricalPullback.mk ((u.app ⟨b⟩).toFunctor.obj z₂.snd) z₂.fst z₂.iso.symm
            let pk : pz₁ ⟶ pz₂ :=
              { fst := (u.app ⟨b⟩).toFunctor.map k.snd
                snd := k.fst
                w := k.w' }
            { fst := (E' b).inverse.map pk
              snd := k.snd
              w := by
                have hnat := congrArg CategoricalPullback.Hom.fst ((E' b).counit.naturality pk)
                exact hnat }
          map_id := fun z => by
            apply CategoricalPullback.hom_ext
            · exact thinT' b _ _ _ _
            · rfl
          map_comp := fun k l => by
            apply CategoricalPullback.hom_ext
            · exact thinT' b _ _ _ _
            · rfl }
      let Ψ (b : Scheme.{u}ᵒᵖ) :
          CategoricalPullback (t'_S.app ⟨b⟩).toFunctor (u.app ⟨b⟩).toFunctor ⥤
            CategoricalPullback (t.app ⟨b⟩).toFunctor ((u.vcomp nu).app ⟨b⟩).toFunctor :=
        { obj := fun w =>
            let rwObj := (E' b).functor.obj w.fst
            CategoricalPullback.mk rwObj.snd w.snd
              (rwObj.iso.symm ≪≫ (nu.app ⟨b⟩).toFunctor.mapIso w.iso)
          map := fun {w₁ w₂} m =>
            { fst := ((E' b).functor.map m.fst).snd
              snd := m.snd
              w := by
                have hm := ((E' b).functor.map m.fst).w'
                have hw := m.w
                change (t.app ⟨b⟩).toFunctor.map ((E' b).functor.map m.fst).snd ≫
                      (((E' b).functor.obj w₂.fst).iso.inv ≫
                        (nu.app ⟨b⟩).toFunctor.map w₂.iso.hom) =
                    (((E' b).functor.obj w₁.fst).iso.inv ≫
                      (nu.app ⟨b⟩).toFunctor.map w₁.iso.hom) ≫
                      (nu.app ⟨b⟩).toFunctor.map ((u.app ⟨b⟩).toFunctor.map m.snd)
                rw [← Category.assoc, hm, Category.assoc]
                erw [← CategoryTheory.Functor.map_comp, hw, CategoryTheory.Functor.map_comp,
                  Category.assoc] }
          map_id := fun w => by
            apply CategoricalPullback.hom_ext
            · simp
            · rfl
          map_comp := fun m₁ m₂ => by
            apply CategoricalPullback.hom_ext
            · simp
            · rfl }
      let ΦEquiv (b : Scheme.{u}ᵒᵖ) :
          CategoryTheory.Equivalence.{u, u}
            (CategoricalPullback (t.app ⟨b⟩).toFunctor ((u.vcomp nu).app ⟨b⟩).toFunctor)
            (CategoricalPullback (t'_S.app ⟨b⟩).toFunctor (u.app ⟨b⟩).toFunctor) := by
        refine CategoryTheory.Equivalence.mk (Φ b) (Ψ b) ?_ ?_
        · refine NatIso.ofComponents (fun z => ?_) (fun {z₁ z₂} k => ?_)
          · let pz : CategoricalPullback (nu.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
              CategoricalPullback.mk ((u.app ⟨b⟩).toFunctor.obj z.snd) z.fst z.iso.symm
            let εz := (E' b).counitIso.app pz
            exact CategoricalPullback.mkIso ((CategoricalPullback.π₂ _ _).mapIso εz).symm
              (Iso.refl z.snd) (by
                have hw := εz.inv.w'
                change (t.app ⟨b⟩).toFunctor.map εz.inv.snd ≫
                    ((E' b).functor.obj ((E' b).inverse.obj pz)).iso.inv =
                  z.iso.hom ≫ (nu.app ⟨b⟩).toFunctor.map εz.inv.fst at hw
                change (t.app ⟨b⟩).toFunctor.map εz.inv.snd ≫
                    (((E' b).functor.obj ((E' b).inverse.obj pz)).iso.inv ≫
                      (nu.app ⟨b⟩).toFunctor.map εz.hom.fst) =
                  z.iso.hom ≫ ((u.vcomp nu).app ⟨b⟩).toFunctor.map (𝟙 z.snd)
                rw [CategoryTheory.Functor.map_id, Category.comp_id]
                have hinv : εz.inv.fst ≫ εz.hom.fst = 𝟙 _ := by
                  simp
                rw [← Category.assoc, hw]
                erw [Category.assoc, ← CategoryTheory.Functor.map_comp,
                  hinv, CategoryTheory.Functor.map_id, Category.comp_id])
          · apply CategoricalPullback.hom_ext
            · let pz₁ : CategoricalPullback (nu.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
                CategoricalPullback.mk ((u.app ⟨b⟩).toFunctor.obj z₁.snd) z₁.fst z₁.iso.symm
              let pz₂ : CategoricalPullback (nu.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
                CategoricalPullback.mk ((u.app ⟨b⟩).toFunctor.obj z₂.snd) z₂.fst z₂.iso.symm
              let pk : pz₁ ⟶ pz₂ :=
                { fst := (u.app ⟨b⟩).toFunctor.map k.snd
                  snd := k.fst
                  w := k.w' }
              exact congrArg CategoricalPullback.Hom.snd
                ((E' b).counitIso.inv.naturality pk)
            · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · refine NatIso.ofComponents (fun w => ?_) (fun {w₁ w₂} m => ?_)
          · let rwObj := (E' b).functor.obj w.fst
            let pz : CategoricalPullback (nu.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
              CategoricalPullback.mk ((u.app ⟨b⟩).toFunctor.obj w.snd) rwObj.snd
                (rwObj.iso.symm ≪≫ (nu.app ⟨b⟩).toFunctor.mapIso w.iso).symm
            let γ : rwObj ≅ pz :=
              CategoricalPullback.mkIso w.iso (Iso.refl rwObj.snd) (by
                change (nu.app ⟨b⟩).toFunctor.map w.iso.hom ≫
                    ((nu.app ⟨b⟩).toFunctor.map w.iso.inv ≫ rwObj.iso.hom) =
                  rwObj.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 rwObj.snd)
                rw [CategoryTheory.Functor.map_id, Category.comp_id]
                erw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
                  CategoryTheory.Functor.map_id, Category.id_comp])
            let α : (E' b).inverse.obj pz ≅ w.fst :=
              ((E' b).inverse.mapIso γ.symm) ≪≫ ((E' b).unitIso.app w.fst).symm
            exact CategoricalPullback.mkIso α (Iso.refl w.snd) (by
              have hnat := congrArg CategoricalPullback.Hom.fst ((E' b).counit.naturality γ.inv)
              change ((E' b).functor.map ((E' b).inverse.map γ.inv ≫ (E' b).unitIso.inv.app w.fst)).fst ≫
                  w.iso.hom =
                ((E' b).counit.app pz).fst ≫ (u.app ⟨b⟩).toFunctor.map (𝟙 w.snd)
              erw [CategoryTheory.Functor.map_id, Category.comp_id, CategoryTheory.Functor.map_comp,
                CategoricalPullback.comp_fst, Category.assoc]
              change ((E' b).functor.map ((E' b).inverse.map γ.inv)).fst ≫
                  ((E' b).functor.map ((E' b).unitIso.inv.app w.fst)).fst ≫ w.iso.hom =
                ((E' b).counit.app pz).fst
              have hinv : ((E' b).functor.map ((E' b).unitIso.inv.app w.fst)).fst =
                  ((E' b).counit.app rwObj).fst := by
                have h1 := congrArg CategoricalPullback.Hom.fst
                  ((E' b).functor_unitIso_comp w.fst)
                have h2 := congrArg (fun g =>
                  ((E' b).functor.map ((E' b).unitIso.inv.app w.fst)).fst ≫ g) h1
                change ((E' b).functor.map ((E' b).unitIso.inv.app w.fst)).fst ≫
                    ((E' b).functor.map ((E' b).unitIso.hom.app w.fst)).fst ≫
                      ((E' b).counit.app rwObj).fst =
                  ((E' b).functor.map ((E' b).unitIso.inv.app w.fst)).fst ≫ 𝟙 _ at h2
                rw [Category.comp_id, ← Category.assoc] at h2
                have hcancel : ((E' b).functor.map ((E' b).unitIso.inv.app w.fst)).fst ≫
                    ((E' b).functor.map ((E' b).unitIso.hom.app w.fst)).fst = 𝟙 _ := by
                  have := congrArg CategoricalPullback.Hom.fst
                    (by rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app,
                        CategoryTheory.Functor.map_id] :
                      (E' b).functor.map ((E' b).unitIso.inv.app w.fst) ≫
                        (E' b).functor.map ((E' b).unitIso.hom.app w.fst) = 𝟙 _)
                  exact this
                rw [hcancel, Category.id_comp] at h2
                exact h2.symm
              rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at hnat
              rw [hinv]
              erw [← Category.assoc, hnat, Category.assoc]
              change ((E' b).counit.app pz).fst ≫ w.iso.inv ≫ w.iso.hom = _
              rw [Iso.inv_hom_id, Category.comp_id])
          · apply CategoricalPullback.hom_ext
            · exact thinT' b _ _ _ _
            · exact (Category.comp_id _).trans (Category.id_comp _).symm
      let Q' : SpaceRep t'_S u :=
        { space := Q.space
          isAlgebraicSpace := Q.isAlgebraicSpace
          equiv := fun b => Q.equiv b ⋙ Φ b
          isEquivalence := fun b =>
            ((letI := Q.isEquivalence b; (Q.equiv b).asEquivalence).trans
              (ΦEquiv b)).isEquivalence_functor
          naturality := fun {b b'} m => by
            refine NatIso.ofComponents (fun x => ?_) (fun {x y} k => ?_)
            · let w := (Φ b).obj ((Q.equiv b).obj x)
              let η (a : (schemeStack T').toSchPseudofunctor.obj ⟨b⟩) :
                  (E' b').functor.obj (((schemeStack T').toSchPseudofunctor.map m.toLoc).toFunctor.obj a) ≅
                    (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} nu t m).obj ((E' b).functor.obj a) :=
                (R.equiv b').mapIso ((Cat.Hom.toNatIso (ePS.naturality m.toLoc)).app a) ≪≫
                  (R.naturality m).app ((ePS.app ⟨b⟩).toFunctor.obj a)
              have hstep3 :
                  (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t (u.vcomp nu) m).obj ((Ψ b).obj w) ≅
                    (Ψ b').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t'_S u m).obj w) := by
                refine CategoricalPullback.mkIso
                  ((CategoricalPullback.π₂ _ _).mapIso (η w.fst)).symm
                  (Iso.refl _) ?_
                have hηw := (η w.fst).inv.w'
                have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} t (u.vcomp nu) m ((Ψ b).obj w)
                have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} t'_S u m w
                have h3 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} nu t m ((E' b).functor.obj w.fst)
                have ht'nat : (η w.fst).inv.fst ≫
                    (Cat.Hom.toNatIso (t'_S.naturality m.toLoc)).hom.app w.fst = 𝟙 _ := by
                  have hhom : (Cat.Hom.toNatIso (t'_S.naturality m.toLoc)).hom.app w.fst =
                      (η w.fst).hom.fst := by
                    dsimp only [t'_S, η, Iso.trans_hom, Functor.mapIso_hom]
                    rw [Cat.Hom.toNatIso_hom,
                      Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
                      Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom]
                    simp only [Strict.associator_eqToIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv]
                    change (𝟙 _ ≫ ((R.equiv b').map ((ePS.naturality m.toLoc).hom.toNatTrans.app w.fst)).fst ≫
                      𝟙 _ ≫ (𝟙 _ ≫ ((R.naturality m).hom.app ((ePS.app ⟨b⟩).toFunctor.obj w.fst)).fst ≫
                        𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) = _
                    simp only [Category.id_comp, Category.comp_id]
                    rfl
                  rw [hhom]
                  exact congrArg CategoricalPullback.Hom.fst (η w.fst).inv_hom_id
                change (t.app ⟨b'⟩).toFunctor.map (η w.fst).inv.snd ≫
                    (((E' b').functor.obj
                      (((schemeStack T').toSchPseudofunctor.map m.toLoc).toFunctor.obj w.fst)).iso.inv ≫
                      (nu.app ⟨b'⟩).toFunctor.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t'_S u m).obj w).iso.hom) =
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t (u.vcomp nu) m).obj ((Ψ b).obj w)).iso.hom ≫
                    ((u.vcomp nu).app ⟨b'⟩).toFunctor.map (𝟙 _)
                rw [CategoryTheory.Functor.map_id, Category.comp_id, ← Category.assoc, hηw,
                  Category.assoc]
                erw [← CategoryTheory.Functor.map_comp, h2,
                  ← Category.assoc, ht'nat, Category.id_comp, h1]
                have h3inv : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} nu t m).obj ((E' b).functor.obj w.fst)).iso.inv =
                    (Cat.Hom.toNatIso (t.naturality m.toLoc)).hom.app ((E' b).functor.obj w.fst).snd ≫
                      (W.W.toStack.toSchPseudofunctor.map m.toLoc).toFunctor.map
                        ((E' b).functor.obj w.fst).iso.inv ≫
                      (Cat.Hom.toNatIso (nu.naturality m.toLoc)).inv.app
                        ((E' b).functor.obj w.fst).fst := by
                  apply (cancel_epi ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} nu t m).obj ((E' b).functor.obj w.fst)).iso.hom).mp
                  rw [Iso.hom_inv_id]
                  erw [h3]
                  simp only [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv]
                  have ht_id : (t.naturality m.toLoc).inv.toNatTrans.app ((E' b).functor.obj w.fst).snd ≫
                      (t.naturality m.toLoc).hom.toNatTrans.app ((E' b).functor.obj w.fst).snd = 𝟙 _ :=
                    Cat.Hom.inv_hom_id_toNatTrans_app _ _
                  have hnu_id : (nu.naturality m.toLoc).hom.toNatTrans.app ((E' b).functor.obj w.fst).fst ≫
                      (nu.naturality m.toLoc).inv.toNatTrans.app ((E' b).functor.obj w.fst).fst = 𝟙 _ :=
                    Cat.Hom.hom_inv_id_toNatTrans_app _ _
                  erw [Category.assoc, Category.assoc,
                    ← Category.assoc ((t.naturality m.toLoc).inv.toNatTrans.app _), ht_id,
                    Category.id_comp, ← Category.assoc ((W.W.toStack.toSchPseudofunctor.map m.toLoc).toFunctor.map _),
                    ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
                    CategoryTheory.Functor.map_id, Category.id_comp, hnu_id]
                  rfl
                erw [h3inv, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
                have hnunat := (Cat.Hom.toNatIso (nu.naturality m.toLoc)).inv.naturality w.iso.hom
                dsimp at hnunat
                erw [← Category.assoc ((Cat.Hom.toNatIso (nu.naturality m.toLoc)).inv.app _),
                  ← hnunat, Category.assoc, ← Category.assoc ((W.W.toStack.toSchPseudofunctor.map m.toLoc).toFunctor.map _),
                  ← CategoryTheory.Functor.map_comp]
                have hvcomp : ((u.vcomp nu).naturality m.toLoc).inv.toNatTrans.app w.snd =
                    (nu.naturality m.toLoc).inv.toNatTrans.app ((u.app ⟨b⟩).toFunctor.obj w.snd) ≫
                      (nu.app ⟨b'⟩).toFunctor.map ((u.naturality m.toLoc).inv.toNatTrans.app w.snd) := by
                  simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
                    Oplax.StrongTrans.vcomp_naturality_inv,
                    Strict.associator_eqToIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv]
                  change 𝟙 _ ≫ (nu.naturality m.toLoc).inv.toNatTrans.app ((u.app ⟨b⟩).toFunctor.obj w.snd) ≫
                    𝟙 _ ≫ (nu.app ⟨b'⟩).toFunctor.map ((u.naturality m.toLoc).inv.toNatTrans.app w.snd) ≫ 𝟙 _ = _
                  simp only [Category.id_comp, Category.comp_id]
                erw [hvcomp]
                rfl
              let hA : (Q.equiv b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q.space).map m.toLoc).toFunctor.obj x) ≅
                  (Ψ b').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t'_S u m).obj w) :=
                (Q.naturality m).app x ≪≫
                  (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t (u.vcomp nu) m).mapIso ((ΦEquiv b).unitIso.app ((Q.equiv b).obj x)) ≪≫
                  hstep3
              exact (Φ b').mapIso hA ≪≫ (ΦEquiv b').counitIso.app ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t'_S u m).obj w)
            · have hxy : x = y := by
                cases x with | up x => cases y with | up y =>
                cases x with | mk x => cases y with | mk y =>
                exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom k)
              subst hxy
              have hk : k = 𝟙 x := by
                let x' : ULift.{u + 1} (Discrete (Q.space.obj b)) := x
                exact Subsingleton.elim (α := x'.down ⟶ x'.down) k (𝟙 x)
              rw [hk, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id] }
      have hQ'toBase : Q'.toBase = Q.toBase := rfl
      exact ⟨Q', hQ'toBase.symm ▸ hQ⟩
    have ht'Se : IsRepresentableWith (HoldsViaSome @Etale) t'_S := hbase _ hte
    have ht'Ss : IsRepresentableWith (HoldsViaSome @Surjective) t'_S := hbase _ hts
    obtain ⟨t', ht'e, ht's⟩ := whole_atlas N.source N.sourceWhole N.source_is_whole T' t'_S ht'Se ht'Ss
    have hf_surj : Function.Surjective f.base := by
      have : IsFinite f := hf_fin
      have hf_closed : IsClosedMap f.base :=
        UniversallyClosed.universally_isClosedMap _ _ _ IsPullback.of_id_snd
      suffices hdense : Dense (Set.range f.base) by
        intro y
        have hmem : y ∈ Set.range f.base := by
          rw [← hf_closed.isClosed_range.closure_eq, hdense.closure_eq]
          trivial
        exact hmem
      -- Step 1: `IsSpecOfField` implies nonempty and subsingleton.
      have hSpecField : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
        rintro S ⟨K, hK, ⟨eS⟩⟩
        let := hK.toField
        let eS : S ≅ Spec (CommRingCat.of K) := eS
        refine ⟨⟨fun a b => ?_⟩, ⟨eS.inv default⟩⟩
        rw [← Scheme.hom_inv_apply eS a, ← Scheme.hom_inv_apply eS b,
          Subsingleton.elim (eS.hom a) (eS.hom b)]
      -- Step 2: Equality in `StackPoints Z` is equivalence via a common `IsSpecOfField`.
      have hStackPts_eq_iff : ∀ {Z : StackInGroupoids.{u}}
          (a b : StackFieldPoint Z.toSchPseudofunctor),
          (Quot.mk _ a : StackPoints Z) = Quot.mk _ b ↔
            ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
              Nonempty ((Z.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
                (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) := by
        intro Z a b
        have hEq : Equivalence (fun a b : StackFieldPoint Z.toSchPseudofunctor =>
            ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
              Nonempty ((Z.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
                (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x)) :=
          { refl := fun a => ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨Iso.refl _⟩⟩
            symm := fun {a b} ⟨L, hL, i, j, ⟨α⟩⟩ => ⟨L, hL, j, i, ⟨α.symm⟩⟩
            trans := fun {a b c} ⟨L1, hL1, i1, j1, ⟨α1⟩⟩ ⟨L2, hL2, i2, j2, ⟨α2⟩⟩ => by
              let pt1 : L1 := Classical.choice (hSpecField hL1).2
              let pt2 : L2 := Classical.choice (hSpecField hL2).2
              have hpt : j1 pt1 = i2 pt2 := @Subsingleton.elim _ (hSpecField b.isSpecOfField).1 _ _
              obtain ⟨z, -, -⟩ :=
                Scheme.Pullback.exists_preimage_pullback (f := j1) (g := i2) pt1 pt2 hpt
              let P := Limits.pullback j1 i2
              let p1 : Spec (P.residueField z) ⟶ L1 :=
                P.fromSpecResidueField z ≫ Limits.pullback.fst j1 i2
              let p2 : Spec (P.residueField z) ⟶ L2 :=
                P.fromSpecResidueField z ≫ Limits.pullback.snd j1 i2
              have hcomp : p1 ≫ j1 = p2 ≫ i2 := by
                simp [p1, p2, Category.assoc, Limits.pullback.condition]
              refine ⟨Spec (P.residueField z),
                ⟨P.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩, p1 ≫ i1, p2 ≫ j2, ⟨?_⟩⟩
              let F := Z.toSchPseudofunctor
              have iso1 : (F.map (p1 ≫ i1).op.toLoc).toFunctor.obj a.x ≅
                  (F.map p1.op.toLoc).toFunctor.obj ((F.map i1.op.toLoc).toFunctor.obj a.x) :=
                (Cat.Hom.toNatIso (F.mapComp i1.op.toLoc p1.op.toLoc)).app a.x
              have iso2 : (F.map p1.op.toLoc).toFunctor.obj ((F.map j1.op.toLoc).toFunctor.obj b.x) ≅
                  (F.map (p1 ≫ j1).op.toLoc).toFunctor.obj b.x :=
                (Cat.Hom.toNatIso (F.mapComp j1.op.toLoc p1.op.toLoc)).symm.app b.x
              have iso3 : (F.map (p1 ≫ j1).op.toLoc).toFunctor.obj b.x ≅
                  (F.map (p2 ≫ i2).op.toLoc).toFunctor.obj b.x :=
                eqToIso (by rw [hcomp])
              have iso4 : (F.map (p2 ≫ i2).op.toLoc).toFunctor.obj b.x ≅
                  (F.map p2.op.toLoc).toFunctor.obj ((F.map i2.op.toLoc).toFunctor.obj b.x) :=
                (Cat.Hom.toNatIso (F.mapComp i2.op.toLoc p2.op.toLoc)).app b.x
              have iso5 : (F.map p2.op.toLoc).toFunctor.obj ((F.map j2.op.toLoc).toFunctor.obj c.x) ≅
                  (F.map (p2 ≫ j2).op.toLoc).toFunctor.obj c.x :=
                (Cat.Hom.toNatIso (F.mapComp j2.op.toLoc p2.op.toLoc)).symm.app c.x
              exact iso1 ≪≫ (F.map p1.op.toLoc).toFunctor.mapIso α1 ≪≫ iso2 ≪≫ iso3 ≪≫ iso4 ≪≫
                (F.map p2.op.toLoc).toFunctor.mapIso α2 ≪≫ iso5 }
        exact ⟨fun h => hEq.eqvGen_iff.mp (Quot.eqvGen_exact h), fun h => Quot.sound h⟩
      -- Step 3: Pullback of `p_U (𝟙 U)` along `i : L ⟶ U` is isomorphic to `p_L (i)`.
      have hPullScheme : ∀ {Z : StackInGroupoids.{u}} {U L : Scheme.{u}}
          (p : StackInGroupoids.Hom (schemeStack U) Z) (i : L ⟶ U),
          Nonempty ((Z.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
              ((p.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U)))) ≅
            (p.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk i))) := by
        intro Z U L p i
        refine ⟨(Cat.Hom.toNatIso (p.naturality i.op.toLoc)).symm.app
            (ULift.up (Discrete.mk (𝟙 U))) ≪≫ eqToIso ?_⟩
        change (p.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (i ≫ 𝟙 U))) =
          (p.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk i))
        rw [Category.comp_id]
      -- Step 4: For `g : S ⟶ U` and `s : S`, `ofScheme p (g s)` is represented by `p (fromSpec s ≫ g)`.
      have hOfSchemeComp : ∀ {Z : StackInGroupoids.{u}} {S U : Scheme.{u}}
          (p : StackInGroupoids.Hom (schemeStack U) Z) (g : S ⟶ U) (s : S),
          StackPoints.ofScheme p (g.base s) =
            Quot.mk _ ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              (p.app ⟨op (Spec (S.residueField s))⟩).toFunctor.obj
                (ULift.up (Discrete.mk (S.fromSpecResidueField s ≫ g)))⟩ := by
        intro Z S U p g s
        rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj]
        refine (hStackPts_eq_iff _ _).mpr ?_
        let L := Spec (S.residueField s)
        have hL : IsSpecOfField L := ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
        let k : L ⟶ Spec (U.residueField (g.base s)) := Spec.map (g.residueFieldMap s)
        have hk : k ≫ U.fromSpecResidueField (g.base s) = S.fromSpecResidueField s ≫ g :=
          Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g s
        obtain ⟨β⟩ := hPullScheme p (S.fromSpecResidueField s ≫ g)
        refine ⟨L, hL, k, 𝟙 L, ⟨?_⟩⟩
        let F := Z.toSchPseudofunctor
        have iso1 : (F.map k.op.toLoc).toFunctor.obj
              ((F.map (U.fromSpecResidueField (g.base s)).op.toLoc).toFunctor.obj
                ((p.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))))) ≅
            (F.map (k ≫ U.fromSpecResidueField (g.base s)).op.toLoc).toFunctor.obj
              ((p.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U)))) :=
          (Cat.Hom.toNatIso (F.mapComp (U.fromSpecResidueField (g.base s)).op.toLoc k.op.toLoc)).symm.app _
        have iso2 : (F.map (k ≫ U.fromSpecResidueField (g.base s)).op.toLoc).toFunctor.obj
              ((p.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U)))) ≅
            (F.map (S.fromSpecResidueField s ≫ g).op.toLoc).toFunctor.obj
              ((p.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U)))) :=
          eqToIso (by rw [hk])
        have iso3 : (p.app ⟨op L⟩).toFunctor.obj
              (ULift.up (Discrete.mk (S.fromSpecResidueField s ≫ g))) ≅
            (F.map (𝟙 L).op.toLoc).toFunctor.obj
              ((p.app ⟨op L⟩).toFunctor.obj
                (ULift.up (Discrete.mk (S.fromSpecResidueField s ≫ g)))) :=
          (Cat.Hom.toNatIso (F.mapId ⟨op L⟩)).symm.app _
        exact iso1 ≪≫ iso2 ≪≫ β ≪≫ iso3
      -- Step 5: Equality `ofScheme p y = ofScheme q s` gives a common `IsSpecOfField` refinement.
      have hCommonField : ∀ {Z : StackInGroupoids.{u}} {U V : Scheme.{u}}
          (p : StackInGroupoids.Hom (schemeStack U) Z)
          (q : StackInGroupoids.Hom (schemeStack V) Z)
          (y : U) (s : V),
          StackPoints.ofScheme p y = StackPoints.ofScheme q s →
          ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (aU : L ⟶ U) (aV : L ⟶ V),
            (∀ l : L, aU.base l = y) ∧ (∀ l : L, aV.base l = s) ∧
            Nonempty ((p.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aU)) ≅
              (q.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aV))) := by
        intro Z U V p q y s heq
        simp only [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj] at heq
        obtain ⟨L, hL, iU, jV, ⟨α⟩⟩ := (hStackPts_eq_iff _ _).mp heq
        let aU : L ⟶ U := iU ≫ U.fromSpecResidueField y
        let aV : L ⟶ V := jV ≫ V.fromSpecResidueField s
        obtain ⟨βU⟩ := hPullScheme p aU
        obtain ⟨βV⟩ := hPullScheme q aV
        refine ⟨L, hL, aU, aV, ?_, ?_, ⟨?_⟩⟩
        · intro l
          exact U.fromSpecResidueField_apply y (iU.base l)
        · intro l
          exact V.fromSpecResidueField_apply s (jV.base l)
        · let F := Z.toSchPseudofunctor
          have isoU : (F.map aU.op.toLoc).toFunctor.obj
                ((p.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U)))) ≅
              (F.map iU.op.toLoc).toFunctor.obj
                ((F.map (U.fromSpecResidueField y).op.toLoc).toFunctor.obj
                  ((p.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))))) :=
            (Cat.Hom.toNatIso (F.mapComp (U.fromSpecResidueField y).op.toLoc iU.op.toLoc)).app _
          have isoV : (F.map jV.op.toLoc).toFunctor.obj
                ((F.map (V.fromSpecResidueField s).op.toLoc).toFunctor.obj
                  ((q.app ⟨op V⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 V))))) ≅
              (F.map aV.op.toLoc).toFunctor.obj
                ((q.app ⟨op V⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 V)))) :=
            (Cat.Hom.toNatIso (F.mapComp (V.fromSpecResidueField s).op.toLoc jV.op.toLoc)).symm.app _
          exact βU.symm ≪≫ isoU ≪≫ α ≪≫ isoV ≪≫ βV
      -- Step 6: `StackPoints.ofScheme t : T → |W|` is an open map because `t` is representable étale.
      have ht_open : IsOpenMap (StackPoints.ofScheme t) := by
        intro O hO
        rw [StackPoints.instTopologicalSpace, isOpen_iSup_iff]
        intro U
        rw [isOpen_iSup_iff]
        intro p
        change IsOpen (StackPoints.ofScheme p ⁻¹' (StackPoints.ofScheme t '' O))
        obtain ⟨Rp, π, hq_et⟩ := hte.2.2 U p
        let q : π.U ⟶ U := yoneda.preimage (π.a ≫ Rp.toBase)
        let pT : π.U ⟶ T := yoneda.preimage (π.a ≫ Rp.toSource)
        have hEqSet : StackPoints.ofScheme p ⁻¹' (StackPoints.ofScheme t '' O) =
            q.base '' (pT.base ⁻¹' O) := by
          ext y
          constructor
          · rintro ⟨s, hsO, hst⟩
            obtain ⟨L, hL, aT, aU, haT, haU, ⟨α⟩⟩ := hCommonField t p s y hst
            let obj : CategoricalPullback (t.app ⟨op L⟩).toFunctor (p.app ⟨op L⟩).toFunctor :=
              CategoricalPullback.mk (ULift.up (Discrete.mk aT)) (ULift.up (Discrete.mk aU)) α
            let Ep := letI := Rp.isEquivalence (op L); (Rp.equiv (op L)).asEquivalence
            let z : Rp.space.obj (op L) := (Ep.inverse.obj obj).down.as
            have hzBase : Rp.toBase.app (op L) z = aU := by
              have hε := (Ep.counitIso.app obj).hom.snd
              exact hom_eq (yoneda.obj U) hε
            have hzSrc : Rp.toSource.app (op L) z = aT := by
              have hε := (Ep.counitIso.app obj).hom.fst
              exact hom_eq (yoneda.obj T) hε
            let zHom : yoneda.obj L ⟶ Rp.space := yonedaEquiv.symm z
            obtain ⟨Z, gZ, fstZ, hpb⟩ := π.isEtaleAtlas.surjective.1 zHom
            have hgZ_surj : Surjective gZ := π.isEtaleAtlas.surjective.2 zHom fstZ gZ hpb
            let hZ : Z ⟶ π.U := yoneda.preimage fstZ
            have hw : yoneda.map hZ ≫ π.a = yoneda.map gZ ≫ zHom := by
              simpa [hZ] using hpb.w
            let l₀ : L := Classical.choice (hSpecField hL).2
            obtain ⟨z₀, hz₀⟩ := hgZ_surj.surj l₀
            refine ⟨hZ.base z₀, ?_, ?_⟩
            · show pT.base (hZ.base z₀) ∈ O
              have hcompT : hZ ≫ pT = gZ ≫ aT := by
                apply yoneda.map_injective
                rw [yoneda.map_comp, yoneda.map_comp]
                calc yoneda.map hZ ≫ yoneda.map pT
                    = yoneda.map hZ ≫ π.a ≫ Rp.toSource := by simp [pT]
                  _ = (yoneda.map hZ ≫ π.a) ≫ Rp.toSource := by rw [Category.assoc]
                  _ = (yoneda.map gZ ≫ zHom) ≫ Rp.toSource := by rw [hw]
                  _ = yoneda.map gZ ≫ (zHom ≫ Rp.toSource) := by rw [Category.assoc]
                  _ = yoneda.map gZ ≫ yoneda.map aT := by
                        congr 1
                        apply yonedaEquiv.injective
                        change Rp.toSource.app (op L) (zHom.app (op L) (𝟙 L)) = aT
                        have hz1 : zHom.app (op L) (𝟙 L) = z := by
                          simp [zHom]
                        rw [hz1, hzSrc]
              have heqT : pT.base (hZ.base z₀) = s := by
                have := congrArg (fun φ : Z ⟶ T => φ.base z₀) hcompT
                dsimp at this
                rw [this, hz₀, haT l₀]
              rw [heqT]
              exact hsO
            · have hcompU : hZ ≫ q = gZ ≫ aU := by
                apply yoneda.map_injective
                rw [yoneda.map_comp, yoneda.map_comp]
                calc yoneda.map hZ ≫ yoneda.map q
                    = yoneda.map hZ ≫ π.a ≫ Rp.toBase := by simp [q]
                  _ = (yoneda.map hZ ≫ π.a) ≫ Rp.toBase := by rw [Category.assoc]
                  _ = (yoneda.map gZ ≫ zHom) ≫ Rp.toBase := by rw [hw]
                  _ = yoneda.map gZ ≫ (zHom ≫ Rp.toBase) := by rw [Category.assoc]
                  _ = yoneda.map gZ ≫ yoneda.map aU := by
                        congr 1
                        apply yonedaEquiv.injective
                        change Rp.toBase.app (op L) (zHom.app (op L) (𝟙 L)) = aU
                        have hz1 : zHom.app (op L) (𝟙 L) = z := by
                          simp [zHom]
                        rw [hz1, hzBase]
              have := congrArg (fun φ : Z ⟶ U => φ.base z₀) hcompU
              dsimp at this
              rw [this, hz₀, haU l₀]
          · rintro ⟨x, hxO, rfl⟩
            refine ⟨pT.base x, hxO, ?_⟩
            rw [hOfSchemeComp t pT x, hOfSchemeComp p q x]
            refine (hStackPts_eq_iff _ _).mpr ?_
            let L := Spec (π.U.residueField x)
            have hL : IsSpecOfField L := ⟨π.U.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩
            let cx : L ⟶ π.U := π.U.fromSpecResidueField x
            let z : Rp.space.obj (op L) := π.a.app (op L) cx
            let obj := (Rp.equiv (op L)).obj (ULift.up (Discrete.mk z))
            have hfst : pt (yoneda.obj T) obj.fst = cx ≫ pT := by
              have h1 : (π.a ≫ Rp.toSource).app (op L) cx = (yoneda.map pT).app (op L) cx := by
                simp [pT]
              exact h1
            have hsnd : pt (yoneda.obj U) obj.snd = cx ≫ q := by
              have h1 : (π.a ≫ Rp.toBase).app (op L) cx = (yoneda.map q).app (op L) cx := by
                simp [q]
              exact h1
            have hobjFst : obj.fst = ULift.up (Discrete.mk (cx ≫ pT)) := by
              apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op L)).injective
              exact hfst
            have hobjSnd : obj.snd = ULift.up (Discrete.mk (cx ≫ q)) := by
              apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj U) (op L)).injective
              exact hsnd
            refine ⟨L, hL, 𝟙 L, 𝟙 L, ⟨?_⟩⟩
            let F := W.W.toStack.toSchPseudofunctor
            exact (Cat.Hom.toNatIso (F.mapId ⟨op L⟩)).app _ ≪≫
              eqToIso (by rw [← hobjFst]; rfl) ≪≫ obj.iso ≪≫ eqToIso (by rw [hobjSnd]; rfl) ≪≫
              (Cat.Hom.toNatIso (F.mapId ⟨op L⟩)).symm.app _
        rw [hEqSet]
        have : Flat q := (Etale.iff_flat_and_formallyUnramified.mp hq_et).1
        have : LocallyOfFinitePresentation q := (Etale.iff_flat_and_formallyUnramified.mp hq_et).2.2
        have : UniversallyOpen q := UniversallyOpen.of_flat q
        exact q.isOpenMap _ (hO.preimage pT.continuous)
      -- Step 7: 2-Yoneda: turn an object `xV` over `KS` into a morphism `h_{KS} ⟶ V`.
      let yonedaHom : ∀ {Z : StackInGroupoids.{u}} (KS : Scheme.{u})
          (xV : Z.toSchPseudofunctor.obj ⟨op KS⟩),
          StackInGroupoids.Hom (schemeStack KS) Z := fun {Z} KS xV =>
        let F := Z.toSchPseudofunctor
        { app := fun b =>
            ({ obj := fun h => (F.map h.down.as.op.toLoc).toFunctor.obj xV
               map := fun {h₁ h₂} k =>
                 have heq : h₁ = h₂ := by
                   cases h₁ with | up h₁ => cases h₂ with | up h₂ =>
                   cases h₁ with | mk h₁ => cases h₂ with | mk h₂ =>
                   exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom k)
                 eqToHom (congrArg (fun h => (F.map h.down.as.op.toLoc).toFunctor.obj xV) heq)
               map_id := fun _ => rfl
               map_comp := fun {h₁ h₂ h₃} k₁ k₂ => by
                 have h12 : h₁ = h₂ := by
                   cases h₁ with | up h₁ => cases h₂ with | up h₂ =>
                   cases h₁ with | mk h₁ => cases h₂ with | mk h₂ =>
                   exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom k₁)
                 have h23 : h₂ = h₃ := by
                   cases h₂ with | up h₂ => cases h₃ with | up h₃ =>
                   cases h₂ with | mk h₂ => cases h₃ with | mk h₃ =>
                   exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom k₂)
                 subst h12; subst h23; simp } :
              ((schemeStack KS).toSchPseudofunctor.obj b) ⥤ (F.obj b)).toCatHom
          naturality := fun {a b} m =>
            Cat.Hom.isoMk (NatIso.ofComponents
              (fun h => (Cat.Hom.toNatIso (F.mapComp h.down.as.op.toLoc m)).app xV)
              (fun {h₁ h₂} k => by
                have heq : h₁ = h₂ := by
                  cases h₁ with | up h₁ => cases h₂ with | up h₂ =>
                  cases h₁ with | mk h₁ => cases h₂ with | mk h₂ =>
                  exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom k)
                subst heq
                simp
                exact (Category.id_comp _).trans (Category.comp_id _).symm))
          naturality_naturality := fun {a b m₁ m₂} η => by
            obtain rfl : m₁ = m₂ := LocallyDiscrete.eq_of_hom η
            obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
            ext h
            simp
          naturality_id := fun a => by
            ext h
            have hru := congrArg (fun τ => τ.toNatTrans.app xV) (F.map₂_right_unitor h.down.as.op.toLoc)
            simp [Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom,
              Cat.Hom.toNatTrans_comp, Cat.whiskerLeft_toNatTrans,
              Cat.whiskerRight_toNatTrans] at hru ⊢
            exact hru.symm
          naturality_comp := fun {a b c} m₁ m₂ => by
            ext h
            have hass := congrArg (fun τ => τ.toNatTrans.app xV)
              (F.map₂_associator h.down.as.op.toLoc m₁ m₂)
            simp [Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom,
              Cat.Hom.toNatTrans_comp, Cat.whiskerLeft_toNatTrans,
              Cat.whiskerRight_toNatTrans] at hass ⊢
            have hD : (F.mapComp h.down.as.op.toLoc (m₁ ≫ m₂)).inv.toNatTrans.app xV ≫
                (F.mapComp h.down.as.op.toLoc (m₁ ≫ m₂)).hom.toNatTrans.app xV = 𝟙 _ :=
              Cat.Hom.inv_hom_id_toNatTrans_app _ _
            have hC : (F.mapComp m₁ m₂).inv.toNatTrans.app ((F.map h.down.as.op.toLoc).toFunctor.obj xV) ≫
                (F.mapComp m₁ m₂).hom.toNatTrans.app ((F.map h.down.as.op.toLoc).toFunctor.obj xV) = 𝟙 _ :=
              Cat.Hom.inv_hom_id_toNatTrans_app _ _
            have heqAssoc : (F.map (h.down.as.op.toLoc ≫ m₁ ≫ m₂)).toFunctor.obj xV =
                (F.map ((h.down.as.op.toLoc ≫ m₁) ≫ m₂)).toFunctor.obj xV := by
              rw [Category.assoc]
            have hass' := congrArg (fun φ =>
              eqToHom heqAssoc ≫ φ ≫
                (F.mapComp h.down.as.op.toLoc (m₁ ≫ m₂)).hom.toNatTrans.app xV ≫
                (F.mapComp m₁ m₂).hom.toNatTrans.app ((F.map h.down.as.op.toLoc).toFunctor.obj xV)) hass
            dsimp at hass'
            rw [← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp] at hass'
            simp only [Category.assoc] at hass'
            rw [← Category.assoc ((F.mapComp h.down.as.op.toLoc (m₁ ≫ m₂)).inv.toNatTrans.app _),
              hD, Category.id_comp, hC] at hass'
            erw [Category.comp_id] at hass'
            exact hass' }
      -- Step 8: Show `Set.range f.base` is dense using `N.birationalDense` and `N.birationalProjectionEquivalence`.
      rw [dense_iff_inter_open]
      intro O hO hOne
      obtain ⟨g, -, hg_scheme, hg_dense⟩ :
          letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
            dmFiniteTypeProperStacks.pointsTopology W.W.toStack
          ∃ g : dmFiniteTypeProperStacks.points N.birationalOpen.X →
              dmFiniteTypeProperStacks.points W.W.toStack,
            @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology N.birationalOpen.X)
              (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) g ∧
              (∀ (T : Scheme.{u})
                  (t : StackInGroupoids.Hom (schemeStack T) N.birationalOpen.X) (s : T),
                g (dmFiniteTypeProperStacks.pointOfScheme N.birationalOpen.X T t s) =
                  dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
                    (t.vcomp N.birationalOpenMap.left) s) ∧
              DenseRange g :=
        ⟨Classical.choose (points_map_continuous (Y := W.W.toStack) N.birationalOpenMap.left),
          (Classical.choose_spec (points_map_continuous (Y := W.W.toStack)
            N.birationalOpenMap.left)).1,
          (Classical.choose_spec (points_map_continuous (Y := W.W.toStack)
            N.birationalOpenMap.left)).2,
          N.birationalDense⟩
      have hImOpen : @IsOpen _ (StackPoints.instTopologicalSpace W.W.toStack)
          (StackPoints.ofScheme t '' O) := ht_open O hO
      have hImNe : (StackPoints.ofScheme t '' O).Nonempty := hOne.image _
      obtain ⟨_, ⟨s, hsO, rfl⟩, v, hgv⟩ :=
        @dense_iff_inter_open _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) _ |>.mp
          hg_dense (StackPoints.ofScheme t '' O) hImOpen hImNe
      obtain ⟨⟨KS, hKS, xV⟩, rfl⟩ := Quot.exists_rep v
      let pV : StackInGroupoids.Hom (schemeStack KS) N.birationalOpen.X := yonedaHom KS xV
      let k₀ : KS := Classical.choice (hSpecField hKS).2
      have hv_eq : StackPoints.ofScheme pV k₀ = Quot.mk _ ⟨KS, hKS, xV⟩ := by
        rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj]
        refine (hStackPts_eq_iff _ _).mpr ?_
        let L := Spec (KS.residueField k₀)
        have hL : IsSpecOfField L := ⟨KS.residueField k₀, Field.toIsField _, ⟨Iso.refl _⟩⟩
        let ck : L ⟶ KS := KS.fromSpecResidueField k₀
        refine ⟨L, hL, 𝟙 L, ck, ⟨?_⟩⟩
        let FV := N.birationalOpen.X.toSchPseudofunctor
        have iso1 : (FV.map (𝟙 L).op.toLoc).toFunctor.obj
              ((FV.map ck.op.toLoc).toFunctor.obj ((FV.map (𝟙 KS).op.toLoc).toFunctor.obj xV)) ≅
            (FV.map ck.op.toLoc).toFunctor.obj ((FV.map (𝟙 KS).op.toLoc).toFunctor.obj xV) :=
          (Cat.Hom.toNatIso (FV.mapId ⟨op L⟩)).app _
        have iso2 : (FV.map ck.op.toLoc).toFunctor.obj ((FV.map (𝟙 KS).op.toLoc).toFunctor.obj xV) ≅
            (FV.map ck.op.toLoc).toFunctor.obj xV :=
          (FV.map ck.op.toLoc).toFunctor.mapIso ((Cat.Hom.toNatIso (FV.mapId ⟨op KS⟩)).app xV)
        exact iso1 ≪≫ iso2
      have hgv' : StackPoints.ofScheme (pV.vcomp N.birationalOpenMap.left) k₀ =
          StackPoints.ofScheme t s := by
        have h1 := hg_scheme KS pV k₀
        change g (StackPoints.ofScheme pV k₀) =
          StackPoints.ofScheme (pV.vcomp N.birationalOpenMap.left) k₀ at h1
        rw [← h1, hv_eq, hgv]
      obtain ⟨L, hL, aK, aT, _, haT, ⟨α⟩⟩ :=
        hCommonField (pV.vcomp N.birationalOpenMap.left) t k₀ s hgv'
      let vL : N.birationalOpen.X.toSchPseudofunctor.obj ⟨op L⟩ :=
        (pV.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aK))
      have hEqvSnd := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
        N.birationalProjectionEquivalence L
      let : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} N.nu.left N.birationalOpenMap.left).app ⟨op L⟩).toFunctor.IsEquivalence :=
        hEqvSnd
      let qObj := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} N.nu.left N.birationalOpenMap.left).app ⟨op L⟩).toFunctor.objPreimage vL
      let δ : qObj.snd ≅ vL :=
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} N.nu.left N.birationalOpenMap.left).app ⟨op L⟩).toFunctor.objObjPreimageIso vL
      let rObj : CategoricalPullback (nu.app ⟨op L⟩).toFunctor (t.app ⟨op L⟩).toFunctor :=
        CategoricalPullback.mk qObj.fst (ULift.up (Discrete.mk aT))
          (qObj.iso ≪≫ (N.birationalOpenMap.left.app ⟨op L⟩).toFunctor.mapIso δ ≪≫ α)
      let ER := letI := R.isEquivalence (op L); (R.equiv (op L)).asEquivalence
      let zR : R.space.obj (op L) := (ER.inverse.obj rObj).down.as
      let d : L ⟶ T' := e.inv.app (op L) zR
      have hdf : d ≫ f = aT := by
        have h1 : (yoneda.map f).app (op L) d = (e.hom ≫ R.toBase).app (op L) d := by
          simp [f]
        have h2 : e.hom.app (op L) d = zR := by
          change (e.inv ≫ e.hom).app (op L) zR = zR
          rw [e.inv_hom_id]
          rfl
        have h3 : R.toBase.app (op L) zR = aT := by
          have hε := (ER.counitIso.app rObj).hom.snd
          exact hom_eq (yoneda.obj T) hε
        calc d ≫ f = (yoneda.map f).app (op L) d := rfl
          _ = R.toBase.app (op L) (e.hom.app (op L) d) := h1
          _ = R.toBase.app (op L) zR := by rw [h2]
          _ = aT := h3
      let l₀ : L := Classical.choice (hSpecField hL).2
      refine ⟨s, hsO, d.base l₀, ?_⟩
      have := congrArg (fun φ : L ⟶ T => φ.base l₀) hdf
      dsimp at this
      rw [this, haT l₀]
    exact ⟨T', f, t', hf_fin, hf_surj, ht'e, ht's⟩
  obtain ⟨T', f, t', hf_fin, hf_surj, ht'e, ht's⟩ := hbc
  have hSdim : topologicalKrullDim T' = N.sourceWhole.dimension :=
    N.sourceWhole.dimension_eq_atlas T' t' ht'e ht's
  have hdim_eq : topologicalKrullDim T' = topologicalKrullDim T := by
    have : IsFinite f := hf_fin
    have : Surjective f := ⟨hf_surj⟩
    have hf_closed : IsClosedMap f :=
      UniversallyClosed.universally_isClosedMap _ _ _ IsPullback.of_id_snd
    exact f.topologicalKrullDim_eq_of_isClosedMap_of_surjective hf_closed
  rw [← hSdim, ← hWdim, hdim_eq]

end HodgeAtoms.Stack.IntegralSubstack
