module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_line_basechange_incl
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.flf_dual_pullback_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_line_trans_coherence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pulling a map into `π^* M` back along `f` and then along a section `s` of `π'` agrees with
pulling it back along `s ≫ f`, followed by the map `M ⟶ M'`. -/
private theorem pullback_section_coherence {T P P' : Scheme.{u}} (s : T ⟶ P') (f : P' ⟶ P)
    (π : P ⟶ T) (π' : P' ⟶ T) (w : f ≫ π = π' ≫ 𝟙 T) (hs : s ≫ π' = 𝟙 T)
    (hs₂ : (s ≫ f) ≫ π = 𝟙 T) {L : P.Modules} {M M' : T.Modules}
    (i : L ⟶ (Scheme.Modules.pullback π).obj M) (θ : M ⟶ M') :
    (Scheme.Modules.pullbackComp s f).inv.app L ≫
        (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback f).map i) ≫
        (Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackComp f π).hom.app M) ≫
        (Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackCongr w).hom.app M) ≫
        (Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackComp π' (𝟙 T)).inv.app M) ≫
        (Scheme.Modules.pullback s).map
          ((Scheme.Modules.pullback π').map ((Scheme.Modules.pullbackId T).hom.app M)) ≫
        (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback π').map θ) ≫
        (Scheme.Modules.pullbackComp s π').hom.app M' ≫
        (Scheme.Modules.pullbackCongr hs).hom.app M' ≫
        (Scheme.Modules.pullbackId T).hom.app M' =
      (Scheme.Modules.pullback (s ≫ f)).map i ≫
        (Scheme.Modules.pullbackComp (s ≫ f) π).hom.app M ≫
        (Scheme.Modules.pullbackCongr hs₂).hom.app M ≫
        (Scheme.Modules.pullbackId T).hom.app M ≫ θ := by
  obtain rfl : π' = f ≫ π := by rw [w, Category.comp_id]
  have hcg : ∀ {X Y : Scheme.{u}} {a b : X ⟶ Y} (e : a = b) (N : Y.Modules),
      (Scheme.Modules.pullbackCongr e).hom.app N = eqToHom (by rw [e]) := by
    intro X Y a b e N
    subst e
    simp [Scheme.Modules.pullbackCongr]
  have hunit : (Scheme.Modules.pullbackComp (f ≫ π) (𝟙 T)).inv.app M ≫
      (Scheme.Modules.pullback (f ≫ π)).map ((Scheme.Modules.pullbackId T).hom.app M) =
      eqToHom (by rw [Category.comp_id]; rfl) := by
    have h := congr_app (Scheme.Modules.pseudofunctor_left_unitality (f ≫ π)) M
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
      eqToHom_app] at h
    exact (congrArg _ (Category.comp_id _).symm).trans h
  have h1 : (Scheme.Modules.pullbackCongr w).hom.app M ≫
      (Scheme.Modules.pullbackComp (f ≫ π) (𝟙 T)).inv.app M ≫
      (Scheme.Modules.pullback (f ≫ π)).map ((Scheme.Modules.pullbackId T).hom.app M) = 𝟙 _ := by
    rw [hunit, hcg, eqToHom_trans, eqToHom_refl]
  have h1s := congrArg (fun φ => (Scheme.Modules.pullback s).map φ) h1
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h1s
  have hn : (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback (f ≫ π)).map θ) ≫
        (Scheme.Modules.pullbackComp s (f ≫ π)).hom.app M' ≫
        (Scheme.Modules.pullbackCongr hs).hom.app M' ≫
        (Scheme.Modules.pullbackId T).hom.app M' =
      (Scheme.Modules.pullbackComp s (f ≫ π)).hom.app M ≫
        (Scheme.Modules.pullbackCongr hs).hom.app M ≫
        (Scheme.Modules.pullbackId T).hom.app M ≫ θ := by
    have a := (Scheme.Modules.pullbackComp s (f ≫ π)).hom.naturality θ
    have b := (Scheme.Modules.pullbackCongr hs).hom.naturality θ
    have c := (Scheme.Modules.pullbackId T).hom.naturality θ
    simp only [Functor.comp_map, Functor.id_map] at a b c
    rw [reassoc_of% a, reassoc_of% b, c]
  have hi : (Scheme.Modules.pullbackComp s f).inv.app L ≫
        (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback f).map i) =
      (Scheme.Modules.pullback (s ≫ f)).map i ≫
        (Scheme.Modules.pullbackComp s f).inv.app ((Scheme.Modules.pullback π).obj M) :=
    ((Scheme.Modules.pullbackComp s f).inv.naturality i).symm
  have hc : (Scheme.Modules.pullbackComp s f).inv.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackComp f π).hom.app M) ≫
        (Scheme.Modules.pullbackComp s (f ≫ π)).hom.app M =
      (Scheme.Modules.pullbackComp (s ≫ f) π).hom.app M ≫
        eqToHom (by rw [Category.assoc]) := by
    have h := congr_app (Scheme.Modules.pseudofunctor_associativity s f π) M
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, eqToHom_app, Category.id_comp] at h
    rw [← cancel_epi ((Scheme.Modules.pullbackComp s (f ≫ π)).inv.app M ≫
      (Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackComp f π).inv.app M) ≫
      (Scheme.Modules.pullbackComp s f).hom.app ((Scheme.Modules.pullback π).obj M))]
    simp only [Category.assoc, reassoc_of% h, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
      Iso.inv_hom_id_app, Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc,
      eqToHom_trans, eqToHom_refl]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]
  rw [reassoc_of% h1s]
  try erw [Category.id_comp]
  rw [hn, reassoc_of% hi, reassoc_of% hc,
    hcg, hcg,
    eqToHom_trans_assoc]

/-- Over the identity, the module isomorphism induced on duals by `θ` composed with the identity
comparisons agrees with the dual of `θ` after the identity comparison. -/
@[blueprint "scheme_tautological_line_basechange_incl_section_dualIso"]
theorem schemeTautologicalLineBaseChange_dualIso_id
    {T : Scheme.{u}} (E E' : FiniteLocallyFreeSheaf T) (θ : E' ≅ E) :
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E.dual).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso
              ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm).op).symm) =
      (Scheme.Modules.pullbackId T).app (dualQuasicoherent E).obj ≪≫
        (Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso θ.op) := by
  apply Iso.ext
  have key : (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm).op).symm.hom =
      ((FiniteLocallyFreeSheaf.pullbackId T).app E.dual).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map θ.hom.op := by
    rw [show (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm).op).symm.hom =
        FiniteLocallyFreeSheaf.dualFunctor.map
          (θ.hom ≫ (FiniteLocallyFreeSheaf.pullbackId T).inv.app E).op from rfl,
      CategoryTheory.op_comp, CategoryTheory.Functor.map_comp]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ FiniteLocallyFreeSheaf.dualFunctor.map θ.hom.op)
        (FiniteLocallyFreeSheaf.pullbackDualIso_hom_id E))
  have h := congrArg
    (fun φ => eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E.dual).symm ≫ φ.hom) key
  refine h.trans ?_
  change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E.dual).symm ≫
      ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E.dual).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map θ.hom.op).hom =
    (Scheme.Modules.pullbackId T).hom.app (dualQuasicoherent E).obj ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map θ.hom.op).hom
  rw [FiniteLocallyFreeSheaf.pullbackId_app_hom_hom]
  erw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- A base-change square for maps into pulled-back modules, restricted along a section: the
same computation for arbitrary schemes, maps and modules. -/
private theorem pullback_section_of_square {T P P' : Scheme.{u}} (s : T ⟶ P') (f f₀ : P' ⟶ P)
    (hf : f = f₀) (π : P ⟶ T) (π' : P' ⟶ T) (w : f₀ ≫ π = π' ≫ 𝟙 T) (hs : s ≫ π' = 𝟙 T)
    (hs₂ : (s ≫ f) ≫ π = 𝟙 T) (E E' : FiniteLocallyFreeSheaf T)
    (ε : (FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E ≅ E')
    (L : FiniteLocallyFreeSheaf P) (L' : FiniteLocallyFreeSheaf P')
    (i : L.obj ⟶ (Scheme.Modules.pullback π).obj E.obj)
    (i' : L'.obj ⟶ (Scheme.Modules.pullback π').obj E'.obj)
    (t : (FiniteLocallyFreeSheaf.pullback f₀).obj L ≅ L')
    (h : (FiniteLocallyFreeSheaf.pullback f₀).map
          (ObjectProperty.homMk (i ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E).symm) :
            L ⟶ (FiniteLocallyFreeSheaf.pullback π).obj E) ≫
          ((FiniteLocallyFreeSheaf.pullbackComp f₀ π).app E ≪≫
            finiteLocallyFreePullbackCongr w E ≪≫
            ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).app E).symm ≪≫
            (FiniteLocallyFreeSheaf.pullback π').mapIso ε).hom =
        t.hom ≫ (ObjectProperty.homMk
          (i' ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E').symm) :
            L' ⟶ (FiniteLocallyFreeSheaf.pullback π').obj E')) :
    ((FiniteLocallyFreeSheaf.pullbackComp s f).app L).inv.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s
          ((FiniteLocallyFreeSheaf.pullback f).obj L)) ≫
        (Scheme.Modules.pullback s).map
          ((finiteLocallyFreePullbackCongr hf L).hom.hom ≫ t.hom.hom ≫ i') ≫
        (Scheme.Modules.pullbackComp s π').hom.app E'.obj ≫
        (Scheme.Modules.pullbackCongr hs).hom.app E'.obj ≫
        (Scheme.Modules.pullbackId T).hom.app E'.obj =
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (s ≫ f) L) ≫
        (Scheme.Modules.pullback (s ≫ f)).map i ≫
        (Scheme.Modules.pullbackComp (s ≫ f) π).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr hs₂).hom.app E.obj ≫
        (Scheme.Modules.pullbackId T).hom.app E.obj) ≫
        ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E).hom ≫ ε.hom.hom := by
  subst hf
  have hh := congrArg (fun φ => φ.hom) h
  simp only [ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    ObjectProperty.homMk_hom] at hh
  have hb := (CategoryTheory.comp_eqToHom_iff
    (FiniteLocallyFreeSheaf.pullback_obj_obj π' E').symm _ _).mp
      ((Category.assoc _ _ _).trans hh.symm)
  have hinv : ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E).hom =
      (Scheme.Modules.pullbackId T).inv.app E.obj ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E).symm := by
    have h1 := congrArg (fun φ => φ.hom) ((FiniteLocallyFreeSheaf.pullbackId T).hom_inv_id_app E)
    have h2 : (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E) ≫
          (Scheme.Modules.pullbackId T).hom.app E.obj) ≫
          ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E).hom = 𝟙 _ := by
      rw [← FiniteLocallyFreeSheaf.pullbackId_app_hom_hom]
      exact h1
    have h3 := congrArg (fun φ => (Scheme.Modules.pullbackId T).inv.app E.obj ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E).symm ≫ φ) h2
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.inv_hom_id_app_assoc, Category.comp_id] using h3
  have h0 := pullback_section_coherence s f π π' w hs hs₂ i
    ((Scheme.Modules.pullbackId T).inv.app E.obj ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E).symm ≫ ε.hom.hom)
  have e1 : (Scheme.Modules.pullbackId T).hom.app E.obj ≫
      (Scheme.Modules.pullbackId T).inv.app E.obj ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E).symm ≫ ε.hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E).symm ≫ ε.hom.hom :=
    Iso.hom_inv_id_app_assoc _ _ _
  have e2 : ∀ {W : T.Modules}
      (k : (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback π').obj E'.obj) ⟶ W),
      (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback π').map
          ((Scheme.Modules.pullbackId T).hom.app E.obj)) ≫
        (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback π').map
          ((Scheme.Modules.pullbackId T).inv.app E.obj ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E).symm ≫ ε.hom.hom)) ≫ k =
      (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback π').map
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E).symm ≫ ε.hom.hom)) ≫ k := by
    intro W k
    rw [← CategoryTheory.Functor.map_comp_assoc (Scheme.Modules.pullback s),
      ← CategoryTheory.Functor.map_comp (Scheme.Modules.pullback π'), e1]
  rw [e2] at h0
  have hcg : ∀ {X Y : Scheme.{u}} {a b : X ⟶ Y} (e : a = b) (N : Y.Modules),
      (Scheme.Modules.pullbackCongr e).hom.app N = eqToHom (by rw [e]) := by
    intro X Y a b e N
    subst e
    simp [Scheme.Modules.pullbackCongr]
  have hid : ∀ (B : FiniteLocallyFreeSheaf P') {D W : T.Modules}
      (e3 : D = (Scheme.Modules.pullback s).obj B.obj)
      (e4 : (Scheme.Modules.pullback s).obj B.obj = D) (k : D ⟶ W),
      eqToHom e3 ≫ (Scheme.Modules.pullback s).map (𝟙 B : B ⟶ B).hom ≫ eqToHom e4 ≫ k = k := by
    intro B D W e3 e4 k
    have h4 : (𝟙 B : B ⟶ B).hom = 𝟙 B.obj := rfl
    rw [h4, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  rw [hcg w E.obj] at h0
  rw [hb, hinv, Category.assoc]
  simp only [finiteLocallyFreePullbackCongr_eq_eqToIso, eqToIso.hom, Iso.trans_hom,
    Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
    ObjectProperty.eqToHom_hom, ObjectProperty.FullSubcategory.comp_hom,
    FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
    FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom,
    CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.assoc, Category.id_comp, Category.comp_id] at h0 ⊢
  rw [hid]
  exact congrArg (eqToHom _ ≫ ·) h0

/-- Appending maps to a section identity whose left side is the composite of the line
isomorphism, for arbitrary schemes, maps and modules. -/
private theorem line_iso_comp_of_section_eq {T Z Z' : Scheme.{u}} (s : T ⟶ Z) (f f' : Z ⟶ Z')
    (hf : f = f') (A : FiniteLocallyFreeSheaf T) (L : FiniteLocallyFreeSheaf Z')
    (L' : FiniteLocallyFreeSheaf Z) (t : (FiniteLocallyFreeSheaf.pullback f').obj L ≅ L')
    (hline : A = (FiniteLocallyFreeSheaf.pullback (s ≫ f)).obj L)
    {B : Z.Modules} (i' : L'.obj ⟶ B) {C N : T.Modules}
    (q : (Scheme.Modules.pullback s).obj B ⟶ C) (k : N ⟶ C) {D : T.Modules}
    (R : ((FiniteLocallyFreeSheaf.pullback (s ≫ f)).obj L).obj ⟶ N)
    (h : ((FiniteLocallyFreeSheaf.pullbackComp s f).app L).inv.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s
          ((FiniteLocallyFreeSheaf.pullback f).obj L)) ≫
        (Scheme.Modules.pullback s).map
          ((finiteLocallyFreePullbackCongr hf L).hom.hom ≫ t.hom.hom ≫ i') ≫ q = R ≫ k)
    (φ' : C ⟶ D) (φ : N ⟶ D) (hφ : k ≫ φ' = φ) :
    (eqToIso hline ≪≫ (FiniteLocallyFreeSheaf.pullbackComp s f).symm.app L ≪≫
          (FiniteLocallyFreeSheaf.pullback s).mapIso
            (finiteLocallyFreePullbackCongr hf L ≪≫ t)).hom.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s L') ≫
        (Scheme.Modules.pullback s).map i' ≫ q ≫ φ' =
      (eqToHom hline).hom ≫ R ≫ φ := by
  have gen : (eqToIso hline ≪≫ (FiniteLocallyFreeSheaf.pullbackComp s f).symm.app L ≪≫
          (FiniteLocallyFreeSheaf.pullback s).mapIso
            (finiteLocallyFreePullbackCongr hf L ≪≫ t)).hom.hom =
        (eqToHom hline).hom ≫ ((FiniteLocallyFreeSheaf.pullbackComp s f).app L).inv.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s
            ((FiniteLocallyFreeSheaf.pullback f).obj L)) ≫
          (Scheme.Modules.pullback s).map
            (finiteLocallyFreePullbackCongr hf L ≪≫ t).hom.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s L').symm := by
    rw [Iso.trans_hom, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.FullSubcategory.comp_hom, Functor.mapIso_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom]
    rfl
  have h' := congrArg (fun m => (eqToHom hline).hom ≫ m ≫ φ') h
  simp only [Category.assoc, hφ] at h'
  rw [gen]
  refine Eq.trans ?_ h'
  simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, CategoryTheory.Functor.map_comp]

/-- For an isomorphism `ε : 𝟙^* E ≅ E'` of finite locally free modules and a section `s` of the
projective bundle of `E'`, the line base-change isomorphism over the identity intertwines the
tautological inclusions at `s` and at its image section. -/
@[blueprint "scheme_tautological_line_basechange_incl_section"]
theorem schemeTautologicalLineBaseChange_incl_section
    {T : Scheme.{u}} (E E' : FiniteLocallyFreeSheaf T)
    (ε : (FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E ≅ E') :
    let D := dualQuasicoherent E
    let D' := dualQuasicoherent E'
    let e : (Scheme.Modules.pullback (𝟙 T)).obj D.obj ≅ D'.obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E.dual).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).symm)
    let pbMap' := @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) D.obj D'.obj
      D.property D'.property e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e))
    let π := Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
    let π' := Scheme.Modules.projectiveBundleπ (D'.obj : T.Modules)
    let LE := (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D)
    let LE' := (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D')
    ∀ (pbMap : Scheme.Modules.projectiveBundle (D'.obj : T.Modules) ⟶
          Scheme.Modules.projectiveBundle (D.obj : T.Modules))
      (hpbMap : pbMap = pbMap')
      (s : T ⟶ Scheme.Modules.projectiveBundle (D'.obj : T.Modules))
      (hs : s ≫ π' = 𝟙 T) (hs₂ : (s ≫ pbMap) ≫ π = 𝟙 T),
      ((FiniteLocallyFreeSheaf.pullbackComp s pbMap).app LE).inv.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s
            ((FiniteLocallyFreeSheaf.pullback pbMap).obj LE)) ≫
          (Scheme.Modules.pullback s).map
            ((finiteLocallyFreePullbackCongr hpbMap LE).hom.hom ≫
              (schemeTautologicalLineBaseChange (𝟙 T) D D' e).hom.hom ≫
              schemeTautologicalIncl E') ≫
          (Scheme.Modules.pullbackComp s π').hom.app E'.obj ≫
          (Scheme.Modules.pullbackCongr hs).hom.app E'.obj ≫
          (Scheme.Modules.pullbackId T).hom.app E'.obj =
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (s ≫ pbMap) LE) ≫
          (Scheme.Modules.pullback (s ≫ pbMap)).map (schemeTautologicalIncl E) ≫
          (Scheme.Modules.pullbackComp (s ≫ pbMap) π).hom.app E.obj ≫
          (Scheme.Modules.pullbackCongr hs₂).hom.app E.obj ≫
          (Scheme.Modules.pullbackId T).hom.app E.obj) ≫
          ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E).hom ≫ ε.hom.hom := by
  intro D D' e pbMap' π π' LE LE' pbMap hpbMap s hs hs₂
  exact pullback_section_of_square s pbMap pbMap' hpbMap π π'
    (projectiveBundleMap_ofIso_isPullback (𝟙 T) D.obj D'.obj e).w hs hs₂ E E' ε LE LE'
    (schemeTautologicalIncl E) (schemeTautologicalIncl E')
    (schemeTautologicalLineBaseChange (𝟙 T) D D' e)
    (schemeTautologicalLineBaseChange_incl (𝟙 T) E E' ε)

/-- The line isomorphism built from the base-change isomorphism at a section intertwines the
tautological inclusions, followed by any compatible maps out of `E'` and `E`. -/
@[blueprint "scheme_tautological_line_basechange_incl_section_iso"]
theorem schemeTautologicalLineBaseChange_incl_section_iso
    {T : Scheme.{u}} (E E' : FiniteLocallyFreeSheaf T)
    (ε : (FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E ≅ E') :
    let D := dualQuasicoherent E
    let D' := dualQuasicoherent E'
    let e : (Scheme.Modules.pullback (𝟙 T)).obj D.obj ≅ D'.obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E.dual).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).symm)
    let pbMap' := @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) D.obj D'.obj
      D.property D'.property e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e))
    let π := Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
    let π' := Scheme.Modules.projectiveBundleπ (D'.obj : T.Modules)
    let LE := (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D)
    let LE' := (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D')
    ∀ (pbMap : Scheme.Modules.projectiveBundle (D'.obj : T.Modules) ⟶
          Scheme.Modules.projectiveBundle (D.obj : T.Modules))
      (hpbMap : pbMap = pbMap')
      (s : T ⟶ Scheme.Modules.projectiveBundle (D'.obj : T.Modules))
      (hs : s ≫ π' = 𝟙 T) (hs₂ : (s ≫ pbMap) ≫ π = 𝟙 T) (A : FiniteLocallyFreeSheaf T)
      (hline : A = (FiniteLocallyFreeSheaf.pullback (s ≫ pbMap)).obj LE)
      {N : T.Modules} (φ' : E'.obj ⟶ N) (φ : E.obj ⟶ N)
      (hφ : ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E).hom ≫ ε.hom.hom ≫ φ' = φ),
      (eqToIso hline ≪≫ (FiniteLocallyFreeSheaf.pullbackComp s pbMap).symm.app LE ≪≫
            (FiniteLocallyFreeSheaf.pullback s).mapIso
              (finiteLocallyFreePullbackCongr hpbMap LE ≪≫
                schemeTautologicalLineBaseChange (𝟙 T) D D' e)).hom.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s LE') ≫
          (Scheme.Modules.pullback s).map (schemeTautologicalIncl E') ≫
          (Scheme.Modules.pullbackComp s π').hom.app E'.obj ≫
          (Scheme.Modules.pullbackCongr hs).hom.app E'.obj ≫
          (Scheme.Modules.pullbackId T).hom.app E'.obj ≫ φ' =
        (eqToHom hline).hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (s ≫ pbMap) LE) ≫
          (Scheme.Modules.pullback (s ≫ pbMap)).map (schemeTautologicalIncl E) ≫
          (Scheme.Modules.pullbackComp (s ≫ pbMap) π).hom.app E.obj ≫
          (Scheme.Modules.pullbackCongr hs₂).hom.app E.obj ≫
          (Scheme.Modules.pullbackId T).hom.app E.obj ≫ φ := by
  intro D D' e pbMap' π π' LE LE' pbMap hpbMap s hs hs₂ A hline N φ' φ hφ
  have h := schemeTautologicalLineBaseChange_incl_section E E' ε pbMap hpbMap s hs hs₂
  have h' := line_iso_comp_of_section_eq s pbMap pbMap' hpbMap A LE LE'
    (schemeTautologicalLineBaseChange (𝟙 T) D D' e) hline (schemeTautologicalIncl E')
    ((Scheme.Modules.pullbackComp s π').hom.app E'.obj ≫
      (Scheme.Modules.pullbackCongr hs).hom.app E'.obj ≫
      (Scheme.Modules.pullbackId T).hom.app E'.obj)
    (((FiniteLocallyFreeSheaf.pullbackId T).inv.app E).hom ≫ ε.hom.hom) (D := N)
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (s ≫ pbMap) LE) ≫
      (Scheme.Modules.pullback (s ≫ pbMap)).map (schemeTautologicalIncl E) ≫
      (Scheme.Modules.pullbackComp (s ≫ pbMap) π).hom.app E.obj ≫
      (Scheme.Modules.pullbackCongr hs₂).hom.app E.obj ≫
      (Scheme.Modules.pullbackId T).hom.app E.obj) h φ' φ ((Category.assoc _ _ _).trans hφ)
  simpa only [Category.assoc] using h'

end HodgeAtoms.Stack
