module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

universe u


noncomputable section

/-- The type of actual line-bundle isomorphisms on the curve obtained by base change to `T`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf1.data_leaf1"]
def relativeLineIsomorphismFiber (C S : Scheme.{u}) (π : C ⟶ S)
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf C) (T : Over S) : Type _ := by
  let C_T := Limits.pullback π T.hom
  let p_C : C_T ⟶ C := Limits.pullback.fst π T.hom
  exact ((Scheme.Modules.pullback p_C).obj L.obj) ≅
    ((Scheme.Modules.pullback p_C).obj M.obj)

/-- Reindex an isomorphism by the actual map between the two base-changed curves. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf1.data_leaf2"]
def relativeLineIsomorphismReindex (C S : Scheme.{u}) (π : C ⟶ S)
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf C)
    {T U : Over S} (g : U ⟶ T) :
    relativeLineIsomorphismFiber C S π L M T →
      relativeLineIsomorphismFiber C S π L M U := by
  let C_T := Limits.pullback π T.hom
  let C_U := Limits.pullback π U.hom
  let p_T : C_T ⟶ C := Limits.pullback.fst π T.hom
  let p_U : C_U ⟶ C := Limits.pullback.fst π U.hom
  let j : C_U ⟶ C_T :=
    Limits.pullback.map π U.hom π T.hom (𝟙 C) g.left (𝟙 S)
      (by simp) (by simp [g.w])
  have hj : j ≫ p_T = p_U := by
    simp [j, p_T, p_U, Limits.pullback.map]
  let qL : (Scheme.Modules.pullback j).obj
      ((Scheme.Modules.pullback p_T).obj L.obj) ≅
      (Scheme.Modules.pullback p_U).obj L.obj :=
    (Scheme.Modules.pullbackComp j p_T).app L.obj ≪≫
      (Scheme.Modules.pullbackCongr hj).app L.obj
  let qM : (Scheme.Modules.pullback j).obj
      ((Scheme.Modules.pullback p_T).obj M.obj) ≅
      (Scheme.Modules.pullback p_U).obj M.obj :=
    (Scheme.Modules.pullbackComp j p_T).app M.obj ≪≫
      (Scheme.Modules.pullbackCongr hj).app M.obj
  intro e
  exact qL.symm ≪≫ (Scheme.Modules.pullback j).mapIso e ≪≫ qM

/-- The identity and composition laws for reindexing, using the native pullback comparisons. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf1.data_leaf3"]
theorem relativeLineIsomorphismReindex_laws
    (C S : Scheme.{u}) (π : C ⟶ S)
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf C) :
    (∀ (T : Over S) (e : relativeLineIsomorphismFiber C S π L M T),
      relativeLineIsomorphismReindex C S π L M (𝟙 T) e = e) ∧
    (∀ (T U V : Over S) (g : U ⟶ T) (h : V ⟶ U)
      (e : relativeLineIsomorphismFiber C S π L M T),
      relativeLineIsomorphismReindex C S π L M (h ≫ g) e =
        relativeLineIsomorphismReindex C S π L M h
          (relativeLineIsomorphismReindex C S π L M g e)) := by
  have qid_hom : ∀ {B C : Scheme.{u}} (p : B ⟶ C) (hj : (𝟙 B) ≫ p = p) (X : C.Modules),
      (Scheme.Modules.pullbackComp (𝟙 B) p).hom.app X ≫
          (Scheme.Modules.pullbackCongr hj).hom.app X =
        (Scheme.Modules.pullbackId B).hom.app ((Scheme.Modules.pullback p).obj X) := by
    intro B C p hj X
    apply (cancel_epi ((Scheme.Modules.pullbackComp (𝟙 B) p).inv.app X)).1
    simpa only [Iso.inv_hom_id_app_assoc, Scheme.Modules.pullbackCongr, eqToIso.hom,
      eqToHom_app] using
      (Scheme.Modules.pseudofunctor_right_unitality_app p X).symm
  have qcomp_hom : ∀ {A B D C : Scheme.{u}} (jh : A ⟶ B) (jg : B ⟶ D) (p : D ⟶ C)
      (qB : B ⟶ C) (hjg : jg ≫ p = qB) (qA : A ⟶ C) (hjh : jh ≫ qB = qA)
      (hjhg : (jh ≫ jg) ≫ p = qA) (X : C.Modules),
      (Scheme.Modules.pullbackComp jh jg).hom.app ((Scheme.Modules.pullback p).obj X) ≫
          (Scheme.Modules.pullbackComp (jh ≫ jg) p).hom.app X ≫
          (Scheme.Modules.pullbackCongr hjhg).hom.app X =
        (Scheme.Modules.pullback jh).map
          ((Scheme.Modules.pullbackComp jg p).hom.app X ≫
            (Scheme.Modules.pullbackCongr hjg).hom.app X) ≫
          (Scheme.Modules.pullbackComp jh qB).hom.app X ≫
          (Scheme.Modules.pullbackCongr hjh).hom.app X := by
    intro A B D C jh jg p qB hjg qA hjh hjhg X
    subst hjg
    subst hjh
    have hassoc := Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app
      jh jg p X
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_refl,
      CategoryTheory.NatTrans.id_app, Category.comp_id]
    exact hassoc.symm
  have qid_iso : ∀ {B C : Scheme.{u}} (p : B ⟶ C) (hj : (𝟙 B) ≫ p = p) (X : C.Modules),
      (Scheme.Modules.pullbackComp (𝟙 B) p).app X ≪≫
          (Scheme.Modules.pullbackCongr hj).app X =
        (Scheme.Modules.pullbackId B).app ((Scheme.Modules.pullback p).obj X) := by
    intro B C p hj X
    apply Iso.ext
    simpa only [Iso.trans_hom, Iso.app_hom] using qid_hom p hj X
  have qcomp_iso : ∀ {A B D C : Scheme.{u}} (jh : A ⟶ B) (jg : B ⟶ D) (p : D ⟶ C)
      (qB : B ⟶ C) (hjg : jg ≫ p = qB) (qA : A ⟶ C) (hjh : jh ≫ qB = qA)
      (hjhg : (jh ≫ jg) ≫ p = qA) (X : C.Modules),
      (Scheme.Modules.pullbackComp jh jg).app ((Scheme.Modules.pullback p).obj X) ≪≫
          ((Scheme.Modules.pullbackComp (jh ≫ jg) p).app X ≪≫
            (Scheme.Modules.pullbackCongr hjhg).app X) =
        (Scheme.Modules.pullback jh).mapIso
            ((Scheme.Modules.pullbackComp jg p).app X ≪≫
              (Scheme.Modules.pullbackCongr hjg).app X) ≪≫
          ((Scheme.Modules.pullbackComp jh qB).app X ≪≫
            (Scheme.Modules.pullbackCongr hjh).app X) := by
    intro A B D C jh jg p qB hjg qA hjh hjhg X
    apply Iso.ext
    simpa only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp,
      Category.assoc] using qcomp_hom jh jg p qB hjg qA hjh hjhg X
  have hidΦ : ∀ {B C : Scheme.{u}} (p : B ⟶ C) (hj : (𝟙 B) ≫ p = p)
      {X Y : C.Modules}
      (e : (Scheme.Modules.pullback p).obj X ≅ (Scheme.Modules.pullback p).obj Y),
      (((Scheme.Modules.pullbackComp (𝟙 B) p).app X ≪≫
          (Scheme.Modules.pullbackCongr hj).app X).symm ≪≫
        (Scheme.Modules.pullback (𝟙 B)).mapIso e ≪≫
        ((Scheme.Modules.pullbackComp (𝟙 B) p).app Y ≪≫
          (Scheme.Modules.pullbackCongr hj).app Y)) = e := by
    intro B C p hj X Y e
    rw [qid_iso p hj X, qid_iso p hj Y]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom]
    exact CategoryTheory.NatIso.naturality_1 (Scheme.Modules.pullbackId B) e.hom
  have hcompΦ : ∀ {A B D C : Scheme.{u}} (jh : A ⟶ B) (jg : B ⟶ D) (p : D ⟶ C)
      (qB : B ⟶ C) (hjg : jg ≫ p = qB) (qA : A ⟶ C) (hjh : jh ≫ qB = qA)
      (hjhg : (jh ≫ jg) ≫ p = qA) {X Y : C.Modules}
      (e : (Scheme.Modules.pullback p).obj X ≅ (Scheme.Modules.pullback p).obj Y),
      (((Scheme.Modules.pullbackComp (jh ≫ jg) p).app X ≪≫
          (Scheme.Modules.pullbackCongr hjhg).app X).symm ≪≫
        (Scheme.Modules.pullback (jh ≫ jg)).mapIso e ≪≫
        ((Scheme.Modules.pullbackComp (jh ≫ jg) p).app Y ≪≫
          (Scheme.Modules.pullbackCongr hjhg).app Y)) =
      ((Scheme.Modules.pullbackComp jh qB).app X ≪≫
          (Scheme.Modules.pullbackCongr hjh).app X).symm ≪≫
        (Scheme.Modules.pullback jh).mapIso
          (((Scheme.Modules.pullbackComp jg p).app X ≪≫
              (Scheme.Modules.pullbackCongr hjg).app X).symm ≪≫
            (Scheme.Modules.pullback jg).mapIso e ≪≫
            ((Scheme.Modules.pullbackComp jg p).app Y ≪≫
              (Scheme.Modules.pullbackCongr hjg).app Y)) ≪≫
        ((Scheme.Modules.pullbackComp jh qB).app Y ≪≫
          (Scheme.Modules.pullbackCongr hjh).app Y) := by
    intro A B D C jh jg p qB hjg qA hjh hjhg X Y e
    have hY := qcomp_hom jh jg p qB hjg qA hjh hjhg Y
    have hXinv : (Scheme.Modules.pullbackCongr hjhg).inv.app X ≫
          (Scheme.Modules.pullbackComp (jh ≫ jg) p).inv.app X ≫
          (Scheme.Modules.pullbackComp jh jg).inv.app ((Scheme.Modules.pullback p).obj X) =
        (Scheme.Modules.pullbackCongr hjh).inv.app X ≫
          (Scheme.Modules.pullbackComp jh qB).inv.app X ≫
          (Scheme.Modules.pullback jh).map ((Scheme.Modules.pullbackCongr hjg).inv.app X ≫
            (Scheme.Modules.pullbackComp jg p).inv.app X) := by
      have h := congrArg Iso.inv (qcomp_iso jh jg p qB hjg qA hjh hjhg X)
      simpa only [Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv, Functor.map_comp,
        Category.assoc] using h
    have hXinv_assoc : ∀ {Z : A.Modules}
        (t : (Scheme.Modules.pullback jh).obj
            ((Scheme.Modules.pullback jg).obj ((Scheme.Modules.pullback p).obj X)) ⟶ Z),
        (Scheme.Modules.pullbackCongr hjhg).inv.app X ≫
            (Scheme.Modules.pullbackComp (jh ≫ jg) p).inv.app X ≫
            (Scheme.Modules.pullbackComp jh jg).inv.app ((Scheme.Modules.pullback p).obj X) ≫
            t =
          (Scheme.Modules.pullbackCongr hjh).inv.app X ≫
            (Scheme.Modules.pullbackComp jh qB).inv.app X ≫
            (Scheme.Modules.pullback jh).map ((Scheme.Modules.pullbackCongr hjg).inv.app X ≫
              (Scheme.Modules.pullbackComp jg p).inv.app X) ≫ t := by
      intro Z t
      have h := congrArg (· ≫ t) hXinv
      simpa only [Category.assoc] using h
    have hnat := CategoryTheory.NatIso.naturality_1 (Scheme.Modules.pullbackComp jh jg) e.hom
    simp only [Functor.comp_map] at hnat
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.app_hom, Iso.app_inv,
      Functor.mapIso_hom, Functor.map_comp, Category.assoc]
    rw [← hnat]
    simp only [Category.assoc, Functor.map_comp, hXinv_assoc, hY]
  have hformula : ∀ {T U : Over S} (g : U ⟶ T)
      (e : relativeLineIsomorphismFiber C S π L M T),
      ∃ (j : Limits.pullback π U.hom ⟶ Limits.pullback π T.hom)
        (hj : j ≫ Limits.pullback.fst π T.hom = Limits.pullback.fst π U.hom),
        j ≫ Limits.pullback.snd π T.hom =
            Limits.pullback.snd π U.hom ≫ g.left ∧
          relativeLineIsomorphismReindex C S π L M g e =
            (((Scheme.Modules.pullbackComp j (Limits.pullback.fst π T.hom)).app L.obj ≪≫
                (Scheme.Modules.pullbackCongr hj).app L.obj).symm ≪≫
              (Scheme.Modules.pullback j).mapIso e ≪≫
              ((Scheme.Modules.pullbackComp j (Limits.pullback.fst π T.hom)).app M.obj ≪≫
                (Scheme.Modules.pullbackCongr hj).app M.obj)) := by
    intro T U g e
    refine ⟨Limits.pullback.map π U.hom π T.hom (𝟙 C) g.left (𝟙 S) (by simp)
      (by simp [g.w]), ?_, ?_, ?_⟩
    · simp [Limits.pullback.map]
    · simp [Limits.pullback.map]
    · rfl
  constructor
  · intro T e
    obtain ⟨j, hj, hjsnd, hjeq⟩ := hformula (𝟙 T) e
    rw [hjeq]
    have hj_eq : j = 𝟙 (Limits.pullback π T.hom) := by
      apply Limits.pullback.hom_ext
      · rw [hj]; simp
      · rw [hjsnd]; simp
    subst hj_eq
    exact hidΦ (Limits.pullback.fst π T.hom) hj e
  · intro T U V g h e
    obtain ⟨jg, hjg, hjg_snd, hgeq⟩ := hformula g e
    obtain ⟨jh, hjh, hjh_snd, hheq⟩ :=
      hformula h (relativeLineIsomorphismReindex C S π L M g e)
    obtain ⟨jhg, hjhg, hjhg_snd, hjhgeq⟩ := hformula (h ≫ g) e
    rw [hjhgeq, hheq, hgeq]
    have hjcomp : jhg = jh ≫ jg := by
      apply Limits.pullback.hom_ext
      · rw [hjhg, Category.assoc, hjg, hjh]
      · rw [hjhg_snd, Category.assoc, hjg_snd, ← Category.assoc, hjh_snd, Category.assoc]
        simp
    subst hjcomp
    exact hcompΦ jh jg (Limits.pullback.fst π T.hom) (Limits.pullback.fst π U.hom) hjg
      (Limits.pullback.fst π V.hom) hjh hjhg e

/-- The contravariant relative line-isomorphism functor on all schemes over `S`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf1"]
def relativeLineIsomorphismFunctor (C S : Scheme.{u}) (π : C ⟶ S)
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf C) :
    (Over S)ᵒᵖ ⥤ Type _ := by
  let laws := relativeLineIsomorphismReindex_laws C S π L M
  exact
    { obj := fun T => relativeLineIsomorphismFiber C S π L M T.unop
      map := fun f => TypeCat.ofHom (relativeLineIsomorphismReindex C S π L M f.unop)
      map_id := by
        intro T
        ext e
        exact laws.1 T.unop e
      map_comp := by
        intro T U V f g
        ext e
        exact laws.2 T.unop U.unop V.unop f.unop g.unop e }

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor
