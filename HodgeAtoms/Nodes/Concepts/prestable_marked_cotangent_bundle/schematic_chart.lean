module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.CategoryTheory.Sites.Sieves.Basic
import TauCeti.AlgebraicGeometry.Sites.Fpqc

import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Separated
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} {n : ℕ}

/-- A schematic presentation over a varying base, with its map to the original curve. -/
structure MarkedCotangentChart (F : MarkedCurveFamily S n) where
  U : Scheme.{u}
  f : U ⟶ S
  P : PointedPrestableFamily U n
  c : yoneda.obj P.total ⟶ F.space.left.obj
  cart : IsPullback c (yoneda.map P.toBase) F.space.hom.hom (yoneda.map f)
  marks : ∀ j, yoneda.map (P.marking j) ≫ c = yoneda.map f ≫ (F.marking j).hom

variable {F : MarkedCurveFamily S n}

/-- The family of all schematic presentations contains the given étale cover. -/
theorem markedCotangentChartCover (F : MarkedCurveFamily S n) :
    Sieve.ofArrows (fun i : MarkedCotangentChart F => i.U) (fun i => i.f) ∈
      Scheme.fpqcTopology S := by
  obtain ⟨V, hV⟩ := F.etaleLocally
  apply Scheme.fppfTopology_le_fpqcTopology
  apply Scheme.etaleTopology_le_fppfTopology
  refine Scheme.etaleTopology.superset_covering ?_ (show Sieve.ofArrows V.X V.f ∈
    Scheme.etaleTopology S from V.mem_grothendieckTopology)
  erw [Sieve.ofArrows_le_iff]
  intro i
  obtain ⟨P, e, hπ, hσ⟩ := hV i
  have he : e.inv ≫ pullback.snd _ _ = yoneda.map P.toBase := by
    erw [← hπ, Iso.inv_hom_id_assoc]
  let A : MarkedCotangentChart F :=
    ⟨V.X i, V.f i, P, e.inv ≫ pullback.fst _ _,
      IsPullback.of_iso_pullback ⟨by erw [Category.assoc, pullback.condition,
        ← Category.assoc, he]⟩ e.symm rfl he, hσ⟩
  exact Sieve.ofArrows_mk _ _ A

/-- Change the base of a presentation and retain its cartesian map to the curve. -/
def markedCotangentChartPullback (A : MarkedCotangentChart F) {T : Scheme.{u}}
    (g : T ⟶ A.U) : MarkedCotangentChart F where
  U := T
  f := g ≫ A.f
  P := A.P.pullback g
  c := yoneda.map (pullback.fst A.P.toBase g) ≫ A.c
  cart := by
    erw [Functor.map_comp]
    exact (IsPullback.map yoneda (IsPullback.of_hasPullback A.P.toBase g)).paste_horiz A.cart
  marks j := by
    erw [← Category.assoc, ← Functor.map_comp, A.P.pullback_marking_fst,
      Functor.map_comp, Category.assoc, A.marks, Functor.map_comp, Category.assoc]

/-- A refinement over the original base uniquely lifts to a cartesian marked map. -/
theorem markedCotangentChartLift (A B : MarkedCotangentChart F)
    (g : A.U ⟶ B.U) (hg : g ≫ B.f = A.f) :
    ∃ φ : A.P.total ⟶ B.P.total, yoneda.map φ ≫ B.c = A.c ∧
      IsPullback φ A.P.toBase B.P.toBase g ∧
      (∀ j, A.P.marking j ≫ φ = g ≫ B.P.marking j) ∧
      ∀ ψ : A.P.total ⟶ B.P.total, yoneda.map ψ ≫ B.c = A.c →
        ψ ≫ B.P.toBase = A.P.toBase ≫ g → ψ = φ := by
  have h : A.c ≫ F.space.hom.hom =
      yoneda.map (A.P.toBase ≫ g) ≫ yoneda.map B.f := by
    erw [A.cart.w, ← Functor.map_comp, ← Functor.map_comp, Category.assoc, hg]
  let l := B.cart.lift _ _ h
  let φ := yoneda.preimage l
  have hφ : yoneda.map φ = l := yoneda.map_preimage _
  have hc : yoneda.map φ ≫ B.c = A.c := hφ.symm ▸ B.cart.lift_fst _ _ h
  have hb : yoneda.map φ ≫ yoneda.map B.P.toBase = yoneda.map (A.P.toBase ≫ g) := by
    erw [hφ]
    exact B.cart.lift_snd _ _ h
  have hπ : φ ≫ B.P.toBase = A.P.toBase ≫ g := by
    apply yoneda.map_injective
    rwa [Functor.map_comp]
  refine ⟨φ, hc, ?_, ?_, ?_⟩
  · apply IsPullback.of_map yoneda hπ
    refine IsPullback.of_right ?_ (hb.trans (yoneda.map_comp _ _)) B.cart
    erw [hc, ← Functor.map_comp, hg]
    exact A.cart
  · intro j
    apply yoneda.map_injective
    apply B.cart.hom_ext
    · erw [Functor.map_comp, Category.assoc, hc, A.marks, Functor.map_comp, Category.assoc,
        B.marks, ← Category.assoc, ← Functor.map_comp, hg]
    · erw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, hπ, ← Category.assoc,
        A.P.marking_comp_toBase, Category.id_comp, Category.assoc,
        B.P.marking_comp_toBase, Category.comp_id]
  · intro ψ hψ hψπ
    apply yoneda.map_injective
    apply B.cart.hom_ext
    · exact hψ.trans hc.symm
    · erw [← Functor.map_comp, hψπ, hb]

open Opposite TauCeti.AlgebraicGeometry.Descent

/-- Refine any pair of chart maps to obtain an identification compatible with
every common chart over their shared domain. -/
theorem markedCotangentOverlapMaps (F : MarkedCurveFamily S n)
    (L : ∀ A : MarkedCotangentChart F, A.U.Modules)
    (τ : ∀ (A B : MarkedCotangentChart F) (g : A.U ⟶ B.U), g ≫ B.f = A.f →
        ((Scheme.Modules.pullback g).obj (L B) ≅ L A))
    (hcomp : ∀ (A B C : MarkedCotangentChart F) (g : A.U ⟶ B.U) (k : B.U ⟶ C.U)
        (hg : g ≫ B.f = A.f) (hk : k ≫ C.f = B.f) (hgk : (g ≫ k) ≫ C.f = A.f),
        (τ A C (g ≫ k) hgk).hom =
          (Scheme.Modules.pullbackComp g k).inv.app (L C) ≫
            (Scheme.Modules.pullback g).map (τ B C k hk).hom ≫ (τ A B g hg).hom) :
    ∃ H : ∀ {T : Scheme.{u}} (A B : MarkedCotangentChart F) (a : T ⟶ A.U) (b : T ⟶ B.U),
      b ≫ B.f = a ≫ A.f →
      ((Scheme.Modules.pullback a).obj (L A) ⟶ (Scheme.Modules.pullback b).obj (L B)),
      ∀ (R A B : MarkedCotangentChart F) (a : R.U ⟶ A.U) (b : R.U ⟶ B.U)
        (ha : a ≫ A.f = R.f) (hb : b ≫ B.f = R.f),
        H A B a b (hb.trans ha.symm) ≫ (τ R B b hb).hom = (τ R A a ha).hom := by
  let H {T : Scheme.{u}} (A B : MarkedCotangentChart F) (a : T ⟶ A.U) (b : T ⟶ B.U)
      (e : b ≫ B.f = a ≫ A.f) :
      (Scheme.Modules.pullback a).obj (L A) ⟶ (Scheme.Modules.pullback b).obj (L B) :=
    (τ (markedCotangentChartPullback A a) A a rfl).hom ≫
      (τ (markedCotangentChartPullback A a) B b e).inv
  have hH (R A B : MarkedCotangentChart F) (a : R.U ⟶ A.U) (b : R.U ⟶ B.U)
      (ha : a ≫ A.f = R.f) (hb : b ≫ B.f = R.f) :
      H A B a b (hb.trans ha.symm) ≫ (τ R B b hb).hom = (τ R A a ha).hom := by
    let C := markedCotangentChartPullback A a
    have h : 𝟙 R.U ≫ C.f = R.f := (Category.id_comp _).trans ha
    have hh (D : MarkedCotangentChart F) (d : R.U ⟶ D.U) (hd : d ≫ D.f = R.f)
        (hd' : d ≫ D.f = C.f) :
        (τ R D d hd).hom = (τ C D d hd').hom ≫
          (Scheme.Modules.pullbackId R.U).inv.app (L C) ≫ (τ R C (𝟙 _) h).hom := by
      have aux (k : R.U ⟶ D.U) (hk : 𝟙 R.U ≫ d = k) (hk' : k ≫ D.f = R.f) :
          (τ R D k hk').hom = (Scheme.Modules.pullbackCongr hk).inv.app (L D) ≫
            (Scheme.Modules.pullbackComp (𝟙 _) d).inv.app (L D) ≫
            (Scheme.Modules.pullback (𝟙 R.U)).map (τ C D d hd').hom ≫ (τ R C (𝟙 _) h).hom := by
        subst k
        erw [hcomp R C D (𝟙 _) d h hd' hk']
        exact (Category.id_comp _).symm
      have eq := aux d (Category.id_comp d) hd
      erw [Stacks.Modules.pullbackComp_id_left_inv_app, Category.assoc,
        Iso.inv_hom_id_app_assoc, ← Category.assoc, ← NatTrans.naturality,
        Functor.id_map, Category.assoc] at eq
      exact eq
    unfold H
    rw [hh A a ha rfl, hh B b hb (hb.trans ha.symm)]
    erw [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  exact ⟨@H, hH⟩

/-- Read the compatibility of a descent isomorphism at an arrow between two
members of its covering family, on underlying scheme modules. -/
theorem descentIsoApp_refinement {ι : Type*} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ S)
    (M : QuasicoherentSheaf S) (D : qcohPseudofunctor.DescentData f)
    (e : (qcohPseudofunctor.toDescentData f).obj M ≅ D)
    (A B : ι) (g : U A ⟶ U B) (hg : g ≫ f B = f A) :
    (Scheme.Modules.pullback g).map (e.hom.hom B).hom ≫
        (D.hom (f A) (i₁ := B) (i₂ := A) g (𝟙 _) hg (Category.id_comp _)).hom ≫
          (Scheme.Modules.pullbackId (U A)).hom.app (D.obj A).obj =
      (Scheme.Modules.pullbackComp g (f B)).hom.app M.obj ≫
        (Scheme.Modules.pullbackCongr hg).hom.app M.obj ≫ (e.hom.hom A).hom := by
  have eq := e.hom.comm (f A) (i₁ := B) (i₂ := A) g (𝟙 _) hg (Category.id_comp _)
  have eq₁ := qcohPseudofunctor_mapComp'_inv_toNatTrans_app_hom (f B) g (f A) hg M
  have eq₂ := qcohPseudofunctor_mapComp'_hom_toNatTrans_app_hom (f A) (𝟙 _) (f A)
    (Category.id_comp _) M
  erw [Stacks.Modules.pullbackComp_id_left_inv_app, Iso.inv_hom_id_app_assoc] at eq₂
  have hh := congrArg (fun m => m.hom) eq
  have E : (Scheme.Modules.pullback g).map (e.hom.hom B).hom ≫
      (D.hom (f A) (i₁ := B) (i₂ := A) g (𝟙 _) hg (Category.id_comp _)).hom =
      (((qcohPseudofunctor.mapComp' (f B).op.toLoc g.op.toLoc (f A).op.toLoc
        (by rw [← hg]; rfl)).inv.toNatTrans.app M).hom ≫
       ((qcohPseudofunctor.mapComp' (f A).op.toLoc (𝟙 (U A)).op.toLoc (f A).op.toLoc
        (by simp)).hom.toNatTrans.app M).hom) ≫
      (Scheme.Modules.pullback (𝟙 (U A))).map (e.hom.hom A).hom := hh
  erw [eq₁, eq₂] at E
  erw [← Category.assoc, E]
  have hn := (Scheme.Modules.pullbackId (U A)).hom.naturality (e.hom.hom A).hom
  have aux {X Y Z W V R : (U A).Modules} (a : X ⟶ Y) (b : Y ⟶ Z) (d : Z ≅ W)
      (l : W ⟶ V) (k : V ⟶ R) (m : Z ⟶ R) (h : l ≫ k = d.inv ≫ m) :
      (((a ≫ b) ≫ d.hom) ≫ l) ≫ k = a ≫ b ≫ m := by
    simp only [Category.assoc, h, Iso.hom_inv_id_assoc]
  exact aux ((Scheme.Modules.pullbackComp g (f B)).hom.app M.obj)
    ((Scheme.Modules.pullbackCongr hg).hom.app M.obj)
    ((Scheme.Modules.pullbackId (U A)).symm.app ((Scheme.Modules.pullback (f A)).obj M.obj))
    ((Scheme.Modules.pullback (𝟙 (U A))).map (e.hom.hom A).hom)
    ((Scheme.Modules.pullbackId (U A)).hom.app (D.obj A).obj) (e.hom.hom A).hom hn

/-- Pulling an overlap identification back along a further test map
agrees with the identification of the composite pair. -/
theorem markedCotangentOverlapPullback (F : MarkedCurveFamily S n)
    (L : ∀ A : MarkedCotangentChart F, A.U.Modules)
    (τ : ∀ (A B : MarkedCotangentChart F) (g : A.U ⟶ B.U), g ≫ B.f = A.f →
        ((Scheme.Modules.pullback g).obj (L B) ≅ L A))
    (hcomp : ∀ (A B C : MarkedCotangentChart F) (g : A.U ⟶ B.U) (k : B.U ⟶ C.U)
        (hg : g ≫ B.f = A.f) (hk : k ≫ C.f = B.f) (hgk : (g ≫ k) ≫ C.f = A.f),
        (τ A C (g ≫ k) hgk).hom =
          (Scheme.Modules.pullbackComp g k).inv.app (L C) ≫
            (Scheme.Modules.pullback g).map (τ B C k hk).hom ≫ (τ A B g hg).hom)
    (H : ∀ {T : Scheme.{u}} (A B : MarkedCotangentChart F) (a : T ⟶ A.U) (b : T ⟶ B.U),
      b ≫ B.f = a ≫ A.f →
      ((Scheme.Modules.pullback a).obj (L A) ⟶ (Scheme.Modules.pullback b).obj (L B)))
    (hH : ∀ (R A B : MarkedCotangentChart F) (a : R.U ⟶ A.U) (b : R.U ⟶ B.U)
        (ha : a ≫ A.f = R.f) (hb : b ≫ B.f = R.f),
        H A B a b (hb.trans ha.symm) ≫ (τ R B b hb).hom = (τ R A a ha).hom)
    {T T' : Scheme.{u}} (g : T' ⟶ T) (A B : MarkedCotangentChart F)
    (a : T ⟶ A.U) (b : T ⟶ B.U) (e : b ≫ B.f = a ≫ A.f)
    (e' : (g ≫ b) ≫ B.f = (g ≫ a) ≫ A.f) :
    (Scheme.Modules.pullbackComp g a).inv.app (L A) ≫
      (Scheme.Modules.pullback g).map (H A B a b e) ≫
      (Scheme.Modules.pullbackComp g b).hom.app (L B) = H A B (g ≫ a) (g ≫ b) e' := by
  let R := markedCotangentChartPullback A a
  let R' := markedCotangentChartPullback R g
  have eb : b ≫ B.f = R.f := e
  have ega : (g ≫ a) ≫ A.f = R'.f := Category.assoc _ _ _
  have egb : (g ≫ b) ≫ B.f = R'.f := (Category.assoc _ _ _).trans (congrArg (g ≫ ·) eb)
  apply (cancel_mono (τ R' B (g ≫ b) egb).hom).mp
  erw [hH R' A B _ _ ega egb, hcomp R' R B g b rfl eb egb, hcomp R' R A g a rfl rfl ega]
  have aux {X Y Z W V R : T'.Modules} (a : X ⟶ Y) (b : Y ⟶ Z) (d : Z ≅ W)
      (l : Z ⟶ V) (k : V ⟶ R) (m : Y ⟶ V) (h : b ≫ l = m) :
      (a ≫ b ≫ d.hom) ≫ d.inv ≫ l ≫ k = a ≫ m ≫ k := by
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc b, h]
  exact aux ((Scheme.Modules.pullbackComp g a).inv.app (L A))
    ((Scheme.Modules.pullback g).map (H A B a b eb))
    ((Scheme.Modules.pullbackComp g b).app (L B))
    ((Scheme.Modules.pullback g).map (τ R B b eb).hom) (τ R' R g rfl).hom
    ((Scheme.Modules.pullback g).map (τ R A a rfl).hom)
    (((Scheme.Modules.pullback g).map_comp _ _).symm.trans
      (congrArg (Scheme.Modules.pullback g).map (hH R A B a b rfl eb)))

/-- A coherent system of invertible modules on the schematic charts of a marked
family descends with its comparison maps on every chart refinement. -/
theorem markedCotangentChartEffective (F : MarkedCurveFamily S n)
    (L : ∀ A : MarkedCotangentChart F, A.U.Modules)
    (hL : ∀ A, TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.U (L A))
    (τ : ∀ (A B : MarkedCotangentChart F) (g : A.U ⟶ B.U), g ≫ B.f = A.f →
        ((Scheme.Modules.pullback g).obj (L B) ≅ L A))
    (hid : ∀ A, (τ A A (𝟙 _) (Category.id_comp _)).hom =
        (Scheme.Modules.pullbackId A.U).hom.app (L A))
    (hcomp : ∀ (A B C : MarkedCotangentChart F) (g : A.U ⟶ B.U) (k : B.U ⟶ C.U)
        (hg : g ≫ B.f = A.f) (hk : k ≫ C.f = B.f) (hgk : (g ≫ k) ≫ C.f = A.f),
        (τ A C (g ≫ k) hgk).hom =
          (Scheme.Modules.pullbackComp g k).inv.app (L C) ≫
            (Scheme.Modules.pullback g).map (τ B C k hk).hom ≫ (τ A B g hg).hom) :
    ∃ M : InvertibleSheaf S, ∃ α : ∀ A : MarkedCotangentChart F,
      ((Scheme.Modules.pullback A.f).obj M.obj ≅ L A),
      ∀ (A B : MarkedCotangentChart F) (g : A.U ⟶ B.U) (hg : g ≫ B.f = A.f),
        (Scheme.Modules.pullbackComp g B.f).hom.app M.obj ≫
          (Scheme.Modules.pullbackCongr hg).hom.app M.obj ≫ (α A).hom =
        (Scheme.Modules.pullback g).map (α B).hom ≫ (τ A B g hg).hom := by
  obtain ⟨H, hH⟩ := markedCotangentOverlapMaps F L τ hcomp
  let Q (A : MarkedCotangentChart F) : QuasicoherentSheaf A.U :=
    ⟨L A, by have := hL A; change (L A).IsQuasicoherent; infer_instance⟩
  let D : qcohPseudofunctor.DescentData (fun A : MarkedCotangentChart F => A.f) :=
    { obj := Q
      hom := fun _ _ A B a b ha hb => ⟨H A B a b (hb.trans ha.symm)⟩
      hom_self := by
        intro T q A a ha
        apply ObjectProperty.hom_ext
        change H A A a a _ = 𝟙 _
        let R := markedCotangentChartPullback A a
        apply (cancel_mono (τ R A a rfl).hom).mp
        erw [hH R A A a a rfl rfl, Category.id_comp]
      hom_comp := by
        intro T q A B C a b c ha hb hc
        apply ObjectProperty.hom_ext
        change H A B a b _ ≫ H B C b c _ = H A C a c _
        let R := markedCotangentChartPullback A a
        have eb : b ≫ B.f = R.f := hb.trans ha.symm
        have ec : c ≫ C.f = R.f := hc.trans ha.symm
        apply (cancel_mono (τ R C c ec).hom).mp
        erw [Category.assoc, hH R B C b c eb ec, hH R A B a b rfl eb, hH R A C a c rfl ec]
      pullHom_hom := by
        intro T' T g q q' hq A B a b ha hb ga gb hga hgb
        subst ga gb
        apply ObjectProperty.hom_ext
        erw [qcohPseudofunctor_pullHom_hom, modulesPseudofunctor_pullHom]
        simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, Iso.refl_inv]
        exact markedCotangentOverlapPullback F L τ hcomp (@H) hH g A B a b
          (hb.trans ha.symm) (by rw [Category.assoc, Category.assoc, ha, hb]) }
  obtain ⟨M, ⟨e⟩⟩ := exists_invertibleSheaf_nonempty_iso_of_mem_fpqcTopology _
    (markedCotangentChartCover F) D hL
  let α (A : MarkedCotangentChart F) : (Scheme.Modules.pullback A.f).obj M.obj ≅ L A :=
    ((_root_.SheafOfModules.isQuasicoherent A.U.ringCatSheaf).ι).mapIso
      (Pseudofunctor.DescentData.isoApp e A)
  refine ⟨M, α, ?_⟩
  intro A B g hg
  have eq := descentIsoApp_refinement _ _ D e A B g hg
  rw [← hH A B A g (𝟙 _) hg (Category.id_comp _), hid]
  have hα (C : MarkedCotangentChart F) : (α C).hom = (e.hom.hom C).hom :=
    congrArg (fun m => m.hom) (Pseudofunctor.DescentData.isoApp_hom e C)
  erw [hα A, hα B]
  exact eq.symm


/-- A family of isomorphisms on all schematic charts glues as soon as it is
compatible with refinement of charts. -/
theorem markedCotangentChartGlueIso (F : MarkedCurveFamily S n)
    {M N : S.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (m : ∀ A : MarkedCotangentChart F,
      (Scheme.Modules.pullback A.f).obj M ≅ (Scheme.Modules.pullback A.f).obj N)
    (hm : ∀ (R A : MarkedCotangentChart F) (a : R.U ⟶ A.U) (ha : a ≫ A.f = R.f),
      (Scheme.Modules.pullback a).map (m A).hom ≫
        (Scheme.Modules.pullbackComp a A.f).hom.app N ≫
        (Scheme.Modules.pullbackCongr ha).hom.app N =
      (Scheme.Modules.pullbackComp a A.f).hom.app M ≫
        (Scheme.Modules.pullbackCongr ha).hom.app M ≫ (m R).hom) :
    ∃ e : M ≅ N, ∀ A : MarkedCotangentChart F, (Scheme.Modules.pullback A.f).map e.hom =
      (m A).hom := by
  let f := fun A : MarkedCotangentChart F => A.f
  let M' : QuasicoherentSheaf S := ⟨M, inferInstanceAs M.IsQuasicoherent⟩
  let N' : QuasicoherentSheaf S := ⟨N, inferInstanceAs N.IsQuasicoherent⟩
  let D := qcohPseudofunctor.toDescentData f
  have := qcohPseudofunctor.isEquivalence_toDescentData f (markedCotangentChartCover F)
  let t (A : MarkedCotangentChart F) : (D.obj M').obj A ⟶ (D.obj N').obj A := ⟨(m A).hom⟩
  have h (R A : MarkedCotangentChart F) (a : R.U ⟶ A.U) (ha : a ≫ f A = f R) :
      (qcohPseudofunctor.map a.op.toLoc).toFunctor.map (t A) ≫
        (qcohPseudofunctor.mapComp' (f A).op.toLoc a.op.toLoc (f R).op.toLoc
          (by rw [← ha]; rfl)).inv.toNatTrans.app N' =
      (qcohPseudofunctor.mapComp' (f A).op.toLoc a.op.toLoc (f R).op.toLoc
        (by rw [← ha]; rfl)).inv.toNatTrans.app M' ≫ t R := by
    apply ObjectProperty.hom_ext
    have eN := qcohPseudofunctor_mapComp'_inv_toNatTrans_app_hom (f A) a (f R) ha N'
    have eM := qcohPseudofunctor_mapComp'_inv_toNatTrans_app_hom (f A) a (f R) ha M'
    exact (congrArg ((Scheme.Modules.pullback a).map (m A).hom ≫ ·) eN).trans
      ((hm R A a ha).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (m R).hom) eM.symm)))
  let T : D.obj M' ⟶ D.obj N' :=
    { hom := t
      comm := by
        intro U q A B a b ha hb
        subst q
        let R := markedCotangentChartPullback A a
        have h₁ := h R A a rfl
        have h₂ := h R B b hb
        let i := qcohPseudofunctor.mapComp' (f A).op.toLoc a.op.toLoc (f R).op.toLoc rfl
        let j := qcohPseudofunctor.mapComp' (f B).op.toLoc b.op.toLoc (f R).op.toLoc
          (show _ = (f R).op.toLoc from by change _ = (a ≫ f A).op.toLoc; rw [← hb]; rfl)
        let u := (qcohPseudofunctor.map a.op.toLoc).toFunctor.map (t A)
        let v := (qcohPseudofunctor.map b.op.toLoc).toFunctor.map (t B)
        change u ≫ i.inv.toNatTrans.app N' ≫ j.hom.toNatTrans.app N' =
          (i.inv.toNatTrans.app M' ≫ j.hom.toNatTrans.app M') ≫ v
        have aux {X Y Z W V K : QuasicoherentSheaf U} (u : X ⟶ Y) (v : V ⟶ K)
            (i : X ⟶ Z) (i' : Y ⟶ W) (j : Z ⟶ V) (j' : W ⟶ K) (l : V ⟶ Z)
            (l' : K ⟶ W) (k : Z ⟶ W) (h : u ≫ i' = i ≫ k) (h' : v ≫ l' = l ≫ k)
            (hl : j ≫ l = 𝟙 _) (hl' : l' ≫ j' = 𝟙 _) :
            u ≫ i' ≫ j' = (i ≫ j) ≫ v := by
          rw [← Category.assoc, h, Category.assoc, Category.assoc]
          have he : j ≫ v = k ≫ j' := by
            calc
              _ = j ≫ (v ≫ l') ≫ j' := by rw [Category.assoc, hl', Category.comp_id]
              _ = _ := by rw [h', ← Category.assoc, ← Category.assoc, hl, Category.id_comp]
          rw [he]
        exact aux u v (i.inv.toNatTrans.app M') (i.inv.toNatTrans.app N')
          (j.hom.toNatTrans.app M') (j.hom.toNatTrans.app N') (j.inv.toNatTrans.app M')
          (j.inv.toNatTrans.app N') (t R) h₁ h₂
          (congrArg (fun w => w.toNatTrans.app M') j.hom_inv_id)
          (congrArg (fun w => w.toNatTrans.app N') j.inv_hom_id) }
  let e := D.preimage T
  have he (A : MarkedCotangentChart F) :
      (Scheme.Modules.pullback A.f).map e.hom = (m A).hom :=
    congrArg (fun z : D.obj M' ⟶ D.obj N' => (z.hom A).hom) (D.map_preimage T)
  let φ : M ⟶ N := e.hom
  have : IsIso φ := Scheme.Modules.Hom.isIso_of_fpqc (M := M) (N := N)
    e.hom f (markedCotangentChartCover F) (fun A => by
      change IsIso ((Scheme.Modules.pullback A.f).map e.hom)
      rw [he]
      infer_instance)
  exact ⟨asIso φ, he⟩

end HodgeAtoms.Stack
