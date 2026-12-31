module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.pullback_iso_mk
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.dual_cocycle_transport

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The cocycle case for a dual linearization, isolated in its own declaration:
the transported isomorphism satisfies the cocycle law for `lin`. The conclusion
keeps the `cocycle` field's `a`/`q`/`m`/`b`/`r` lets verbatim (at `L.dual.obj`
with `dlIso` for the field's own `pullbackIso`); its three equations are
hypotheses over those lets, so no proof-valued lets are stored in the type. -/
@[blueprint "dual_cocycle_case"]
theorem dualLinearizationCocycleCase
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (L : InvertibleSheaf X)
    (lin : CoherentLinearizationGeneral (G := G) p L.obj)
    (dlIso :
      let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
      let q := (Over.forget S).map (snd G (Over.mk p))
      (Scheme.Modules.pullback a).obj L.dual.obj ≅ (Scheme.Modules.pullback q).obj L.dual.obj)
    (dualAt : ∀ {Y : Scheme} (f : Y ⟶ X),
      (Scheme.Modules.pullback f).obj L.dual.obj ⟶
        (ihom ((Scheme.Modules.pullback f).obj L.obj)).obj (𝟙_ Y.Modules))
    (hPush : ∀ {W : Scheme} (f : W ⟶ (Over.forget S).obj (G ⊗ Over.mk p)),
      (Scheme.Modules.pullbackComp f
          ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))).inv.app
          L.dual.obj ≫
          (Scheme.Modules.pullback f).map dlIso.hom ≫
          (Scheme.Modules.pullbackComp f
            ((Over.forget S).map (snd G (Over.mk p)))).hom.app L.dual.obj ≫
            dualAt (f ≫ (Over.forget S).map (snd G (Over.mk p))) =
        dualAt (f ≫ (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) ≫
          (MonoidalClosed.pre
            (inv ((Scheme.Modules.pullbackComp f
                ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))).inv.app
                L.obj ≫
              (Scheme.Modules.pullback f).map lin.pullbackIso.hom ≫
              (Scheme.Modules.pullbackComp f
                ((Over.forget S).map (snd G (Over.mk p)))).hom.app L.obj))).app
            (𝟙_ W.Modules))
    (hCongr : ∀ {Y : Scheme} {f g : Y ⟶ X} (h : f = g),
      (Scheme.Modules.pullbackCongr h).hom.app L.dual.obj ≫ dualAt g =
        dualAt f ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullbackCongr h).inv.app L.obj)).app
            (𝟙_ Y.Modules))
    (hIso : ∀ {Y : Scheme} (f : Y ⟶ X), IsIso (dualAt f)) :
    let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
    let q := (Over.forget S).map (snd G (Over.mk p))
    let m := (Over.forget S).map (μ[G] ▷ (Over.mk p))
    let b := (Over.forget S).map
      ((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p)))
    let r := (Over.forget S).map ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p)))
    ∀ (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q),
    (Scheme.Modules.pullbackComp m a).inv.app L.dual.obj ≫
      (Scheme.Modules.pullback m).map dlIso.hom ≫
      (Scheme.Modules.pullbackComp m q).hom.app L.dual.obj ≫
      (Scheme.Modules.pullbackCongr hmq).hom.app L.dual.obj =
    (Scheme.Modules.pullbackCongr hma).hom.app L.dual.obj ≫
      (Scheme.Modules.pullbackComp b a).inv.app L.dual.obj ≫
      (Scheme.Modules.pullback b).map dlIso.hom ≫
      (Scheme.Modules.pullbackComp b q).hom.app L.dual.obj ≫
      (Scheme.Modules.pullbackCongr hbq).hom.app L.dual.obj ≫
      (Scheme.Modules.pullbackComp r a).inv.app L.dual.obj ≫
      (Scheme.Modules.pullback r).map dlIso.hom ≫
      (Scheme.Modules.pullbackComp r q).hom.app L.dual.obj := by
  have key : ∀ {P Q R : Prop} {F : P → Q → R → Prop} {a : P} {b : Q} {c : R},
      F a b c → ∀ a' b' c', F a' b' c' :=
    fun h a' b' c' => h
  have h := lin.cocycle
  extract_lets at h
  rename_i a q m b r hma0 hbq0 hmq0
  have hDL := dualCocycleTransport hma0 hbq0 hmq0 lin.pullbackIso dlIso dualAt hPush hCongr hIso h
  intro a' q' m' b' r' hma hbq hmq
  have hDL' := key (P := m ≫ a = b ≫ a) (Q := b ≫ q = r ≫ a) (R := m ≫ q = r ≫ q)
    (F := fun (x : m ≫ a = b ≫ a) (y : b ≫ q = r ≫ a) (z : m ≫ q = r ≫ q) =>
      (Scheme.Modules.pullbackComp m a).inv.app L.dual.obj ≫
        (Scheme.Modules.pullback m).map dlIso.hom ≫
        (Scheme.Modules.pullbackComp m q).hom.app L.dual.obj ≫
        (Scheme.Modules.pullbackCongr z).hom.app L.dual.obj =
      (Scheme.Modules.pullbackCongr x).hom.app L.dual.obj ≫
        (Scheme.Modules.pullbackComp b a).inv.app L.dual.obj ≫
        (Scheme.Modules.pullback b).map dlIso.hom ≫
        (Scheme.Modules.pullbackComp b q).hom.app L.dual.obj ≫
        (Scheme.Modules.pullbackCongr y).hom.app L.dual.obj ≫
        (Scheme.Modules.pullbackComp r a).inv.app L.dual.obj ≫
        (Scheme.Modules.pullback r).map dlIso.hom ≫
        (Scheme.Modules.pullbackComp r q).hom.app L.dual.obj)
    (a := hma0) (b := hbq0) (c := hmq0) hDL hma hbq hmq
  with_reducible exact hDL'



/-- The dual of an invertible sheaf with a coherent linearization inherits a
coherent linearization, characterised by compatibility with evaluation
(precomposition with the inverse linearization isomorphism) under the
pullback-versus-dual comparisons. -/
@[blueprint "dual_linearization_exists"]
theorem dualLinearization_exists
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)] [IsLocallyNoetherian X]
    (L : InvertibleSheaf X)
    (lin : CoherentLinearizationGeneral (G := G) p L.obj) :
    ∃ dl : CoherentLinearizationGeneral (G := G) p L.dual.obj,
      let a := (ModObj.smul (M := G) (X := Over.mk p)).left
      let q := (snd G (Over.mk p)).left
      let unit := 𝟙_ ((Over.forget S).obj (G ⊗ Over.mk p)).Modules
      let dualAt (b : (Over.forget S).obj (G ⊗ Over.mk p) ⟶ X) :=
        (Scheme.Modules.pullback b).map (eqToHom (InvertibleSheaf.dual_obj L)) ≫
          ((Scheme.Modules.pullback b).ihomComparison L.obj).app (𝟙_ X.Modules) ≫
          (ihom ((Scheme.Modules.pullback b).obj L.obj)).map
            (Scheme.Modules.pullbackObjUnitIso b).hom
      dualAt a ≫ (MonoidalClosed.pre lin.pullbackIso.inv).app unit =
        dl.pullbackIso.hom ≫ dualAt q := by
  set eqm : L.dual.obj ⟶ (ihom L.obj).obj (𝟙_ X.Modules) :=
    eqToHom (InvertibleSheaf.dual_obj L) with heqm
  set eqinv : (ihom L.obj).obj (𝟙_ X.Modules) ⟶ L.dual.obj :=
    eqToHom (InvertibleSheaf.dual_obj L).symm with heqinv
  set eqIso : L.dual.obj ≅ (ihom L.obj).obj (𝟙_ X.Modules) :=
    eqToIso (InvertibleSheaf.dual_obj L) with heqIso
  have heqIsoHom : eqIso.hom = eqm := rfl
  let dAt : ∀ {Y Z : Scheme} (b : Y ⟶ Z) (M : Z.Modules),
      (Scheme.Modules.pullback b).obj ((ihom M).obj (𝟙_ Z.Modules)) ⟶
        (ihom ((Scheme.Modules.pullback b).obj M)).obj (𝟙_ Y.Modules) :=
    fun {Y Z} b M => ((Scheme.Modules.pullback b).ihomComparison M).app (𝟙_ Z.Modules) ≫
      (ihom ((Scheme.Modules.pullback b).obj M)).map
        (Scheme.Modules.pullbackObjUnitIso b).hom
  let dualAt : ∀ {Y : Scheme} (b : Y ⟶ X),
      (Scheme.Modules.pullback b).obj L.dual.obj ⟶
        (ihom ((Scheme.Modules.pullback b).obj L.obj)).obj (𝟙_ Y.Modules) :=
    fun b => (Scheme.Modules.pullback b).map eqm ≫ dAt b L.obj
  have hCongrD : ∀ {Y Z : Scheme} {f g : Y ⟶ Z} (h : f = g) (M : Z.Modules),
      (Scheme.Modules.pullbackCongr h).hom.app ((ihom M).obj (𝟙_ Z.Modules)) ≫ dAt g M =
        dAt f M ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullbackCongr h).inv.app M)).app
            (𝟙_ Y.Modules) := by
    intro Y Z f g h M
    subst h
    simp only [Scheme.Modules.pullbackCongr]
    simp
  have hdAtId : ∀ {Z : Scheme} (M : Z.Modules),
      dAt (𝟙 Z) M =
        (Scheme.Modules.pullbackId Z).hom.app ((ihom M).obj (𝟙_ Z.Modules)) ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullbackId Z).hom.app M)).app
            (𝟙_ Z.Modules) := by
    intro Z M
    show ((Scheme.Modules.pullback (𝟙 Z)).ihomComparison M).app (𝟙_ Z.Modules) ≫
        (ihom ((Scheme.Modules.pullback (𝟙 Z)).obj M)).map
          (Scheme.Modules.pullbackObjUnitIso (𝟙 Z)).hom = _
    rw [Scheme.Modules.pullbackObjUnitIso_id,
      TauCeti.AlgebraicGeometry.pullback_ihomComparison_id]
  have hIdD1 : ∀ {Z : Scheme} (M : Z.Modules),
      (Scheme.Modules.pullbackId Z).inv.app ((ihom M).obj (𝟙_ Z.Modules)) ≫ dAt (𝟙 Z) M =
        (MonoidalClosed.pre ((Scheme.Modules.pullbackId Z).hom.app M)).app
          (𝟙_ Z.Modules) := by
    intro Z M
    rw [hdAtId M, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  have hIdD2 : ∀ {Z : Scheme} (M : Z.Modules),
      dAt (𝟙 Z) M ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullbackId Z).inv.app M)).app
            (𝟙_ Z.Modules) =
        (Scheme.Modules.pullbackId Z).hom.app ((ihom M).obj (𝟙_ Z.Modules)) := by
    intro Z M
    rw [hdAtId M, Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
      Iso.inv_hom_id_app, MonoidalClosed.pre_id, NatTrans.id_app]
    exact Category.comp_id _
  have hCompD : ∀ {W Y Z : Scheme} (f : W ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules),
      (Scheme.Modules.pullbackComp f g).inv.app ((ihom M).obj (𝟙_ Z.Modules)) ≫
          (Scheme.Modules.pullback f).map (dAt g M) ≫
          dAt f ((Scheme.Modules.pullback g).obj M) =
        dAt (f ≫ g) M ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullbackComp f g).hom.app M)).app
            (𝟙_ W.Modules) := by
    intro W Y Z f g M
    have hunit : (Scheme.Modules.pullback f).map (Scheme.Modules.pullbackObjUnitIso g).hom ≫
          (Scheme.Modules.pullbackObjUnitIso f).hom =
        (Scheme.Modules.pullbackComp f g).hom.app (𝟙_ Z.Modules) ≫
          (Scheme.Modules.pullbackObjUnitIso (f ≫ g)).hom := by
      have h := Scheme.Modules.pullbackObjUnitIso_comp f g
      calc (Scheme.Modules.pullback f).map (Scheme.Modules.pullbackObjUnitIso g).hom ≫
            (Scheme.Modules.pullbackObjUnitIso f).hom
          = (Scheme.Modules.pullbackComp f g).hom.app (𝟙_ Z.Modules) ≫
              (Scheme.Modules.pullbackComp f g).inv.app (𝟙_ Z.Modules) ≫
              (Scheme.Modules.pullback f).map (Scheme.Modules.pullbackObjUnitIso g).hom ≫
              (Scheme.Modules.pullbackObjUnitIso f).hom := by
            simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Category.id_comp]
        _ = (Scheme.Modules.pullbackComp f g).hom.app (𝟙_ Z.Modules) ≫
              (Scheme.Modules.pullbackObjUnitIso (f ≫ g)).hom := by
            rw [h]
    have hnat := ((Scheme.Modules.pullback f).ihomComparison
      ((Scheme.Modules.pullback g).obj M)).naturality
      (Scheme.Modules.pullbackObjUnitIso g).hom
    simp only [Functor.comp_map] at hnat
    have hpreNat := (MonoidalClosed.pre ((Scheme.Modules.pullbackComp f g).hom.app M)).naturality
      (Scheme.Modules.pullbackObjUnitIso (f ≫ g)).hom
    simp only [Functor.comp_obj] at hpreNat
    show (Scheme.Modules.pullbackComp f g).inv.app ((ihom M).obj (𝟙_ Z.Modules)) ≫
        (Scheme.Modules.pullback f).map
          (((Scheme.Modules.pullback g).ihomComparison M).app (𝟙_ Z.Modules) ≫
            (ihom ((Scheme.Modules.pullback g).obj M)).map
              (Scheme.Modules.pullbackObjUnitIso g).hom) ≫
        (((Scheme.Modules.pullback f).ihomComparison ((Scheme.Modules.pullback g).obj M)).app
            (𝟙_ Y.Modules) ≫
          (ihom ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M))).map
            (Scheme.Modules.pullbackObjUnitIso f).hom) =
      (((Scheme.Modules.pullback (f ≫ g)).ihomComparison M).app (𝟙_ Z.Modules) ≫
          (ihom ((Scheme.Modules.pullback (f ≫ g)).obj M)).map
            (Scheme.Modules.pullbackObjUnitIso (f ≫ g)).hom) ≫
        (MonoidalClosed.pre ((Scheme.Modules.pullbackComp f g).hom.app M)).app
          (𝟙_ W.Modules)
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [reassoc_of% hnat]
    rw [← CategoryTheory.Functor.map_comp, hunit, CategoryTheory.Functor.map_comp]
    rw [TauCeti.AlgebraicGeometry.pullback_ihomComparison_comp_assoc f g M (𝟙_ Z.Modules)
      ((ihom ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M))).map
        (Scheme.Modules.pullbackObjUnitIso (f ≫ g)).hom)]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Category.id_comp]
    rw [hpreNat.symm]
  have hNatPre : ∀ {W Y : Scheme} (f : W ⟶ Y) {A B : Y.Modules} (φ : A ⟶ B),
      (Scheme.Modules.pullback f).map ((MonoidalClosed.pre φ).app (𝟙_ Y.Modules)) ≫
          dAt f A =
        dAt f B ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullback f).map φ)).app (𝟙_ W.Modules) := by
    intro W Y f A B φ
    have hmap := CategoryTheory.Functor.map_pre_app_comp_ihomComparison_app
      (Scheme.Modules.pullback f) φ (𝟙_ Y.Modules)
    have hpre := (MonoidalClosed.pre ((Scheme.Modules.pullback f).map φ)).naturality
      (Scheme.Modules.pullbackObjUnitIso f).hom
    show (Scheme.Modules.pullback f).map ((MonoidalClosed.pre φ).app (𝟙_ Y.Modules)) ≫
        (((Scheme.Modules.pullback f).ihomComparison A).app (𝟙_ Y.Modules) ≫
          (ihom ((Scheme.Modules.pullback f).obj A)).map
            (Scheme.Modules.pullbackObjUnitIso f).hom) =
      (((Scheme.Modules.pullback f).ihomComparison B).app (𝟙_ Y.Modules) ≫
          (ihom ((Scheme.Modules.pullback f).obj B)).map
            (Scheme.Modules.pullbackObjUnitIso f).hom) ≫
        (MonoidalClosed.pre ((Scheme.Modules.pullback f).map φ)).app (𝟙_ W.Modules)
    simp only [Category.assoc]
    rw [reassoc_of% hmap, hpre.symm]
  let dualIso : ∀ {Y : Scheme} (b : Y ⟶ X),
      (Scheme.Modules.pullback b).obj L.dual.obj ≅
        (ihom ((Scheme.Modules.pullback b).obj L.obj)).obj (𝟙_ Y.Modules) :=
    fun {Y} b => (Scheme.Modules.pullback b).mapIso eqIso ≪≫
      ((FiniteLocallyFreeSheaf.pullbackIhomIso
        ⟨L.obj, ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property⟩ b).app
        (𝟙_ X.Modules)) ≪≫
      (ihom ((Scheme.Modules.pullback b).obj L.obj)).mapIso
        (Scheme.Modules.pullbackObjUnitIso b)
  have hdualAtEq : ∀ {Y : Scheme} (b : Y ⟶ X), dualAt b = (dualIso b).hom := by
    intro Y b
    simp only [dualAt, dAt, dualIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
      FiniteLocallyFreeSheaf.pullbackIhomIso_hom, heqIsoHom]
  have hdualAtIso : ∀ {Y : Scheme} (b : Y ⟶ X), IsIso (dualAt b) := by
    intro Y b
    rw [hdualAtEq b]
    infer_instance
  have hCongrDualAt : ∀ {Y : Scheme} {f g : Y ⟶ X} (h : f = g),
      (Scheme.Modules.pullbackCongr h).hom.app L.dual.obj ≫ dualAt g =
        dualAt f ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullbackCongr h).inv.app L.obj)).app
            (𝟙_ Y.Modules) := by
    intro Y f g h
    have hnat := (Scheme.Modules.pullbackCongr h).hom.naturality
      eqm
    show (Scheme.Modules.pullbackCongr h).hom.app L.dual.obj ≫
        ((Scheme.Modules.pullback g).map eqm ≫
          dAt g L.obj) =
      ((Scheme.Modules.pullback f).map eqm ≫
          dAt f L.obj) ≫
        (MonoidalClosed.pre ((Scheme.Modules.pullbackCongr h).inv.app L.obj)).app
          (𝟙_ Y.Modules)
    repeat rw [Category.assoc]
    rw [reassoc_of% hnat.symm, hCongrD h L.obj]
    rfl
  have hIdDualAtInv : (Scheme.Modules.pullbackId X).inv.app L.dual.obj ≫ dualAt (𝟙 X) =
      eqm ≫
        (MonoidalClosed.pre ((Scheme.Modules.pullbackId X).hom.app L.obj)).app
          (𝟙_ X.Modules) := by
    have hnat := (Scheme.Modules.pullbackId X).inv.naturality
      eqm
    show (Scheme.Modules.pullbackId X).inv.app L.dual.obj ≫
        ((Scheme.Modules.pullback (𝟙 X)).map eqm ≫
          dAt (𝟙 X) L.obj) = _
    rw [← Category.assoc, hnat.symm, Category.assoc, hIdD1 L.obj]
    rfl
  have hIdDualAtHom : (Scheme.Modules.pullbackId X).hom.app L.dual.obj =
      dualAt (𝟙 X) ≫
        (MonoidalClosed.pre ((Scheme.Modules.pullbackId X).inv.app L.obj)).app
          (𝟙_ X.Modules) ≫
        eqinv := by
    have hnat := (Scheme.Modules.pullbackId X).hom.naturality
      eqm
    have hmid : dualAt (𝟙 X) ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullbackId X).inv.app L.obj)).app
            (𝟙_ X.Modules) ≫
          eqinv =
        (Scheme.Modules.pullback (𝟙 X)).map eqm ≫
          (Scheme.Modules.pullbackId X).hom.app ((ihom L.obj).obj (𝟙_ X.Modules)) ≫
          eqinv := by
      calc dualAt (𝟙 X) ≫
              (MonoidalClosed.pre ((Scheme.Modules.pullbackId X).inv.app L.obj)).app
                (𝟙_ X.Modules) ≫ eqinv
          = (Scheme.Modules.pullback (𝟙 X)).map eqm ≫
              (dAt (𝟙 X) L.obj ≫
                (MonoidalClosed.pre ((Scheme.Modules.pullbackId X).inv.app L.obj)).app
                  (𝟙_ X.Modules)) ≫ eqinv := by
            simp only [dualAt, Category.assoc]
        _ = (Scheme.Modules.pullback (𝟙 X)).map eqm ≫
              (Scheme.Modules.pullbackId X).hom.app ((ihom L.obj).obj (𝟙_ X.Modules)) ≫
              eqinv := by
            rw [hIdD2 L.obj]
    have heqId : eqm ≫ eqinv = 𝟙 L.dual.obj :=
      (eqToHom_trans (InvertibleSheaf.dual_obj L)
        (InvertibleSheaf.dual_obj L).symm).trans (eqToHom_refl _ _)
    rw [hmid, ← Category.assoc, hnat]
    simp only [Functor.id_map]
    rw [Category.assoc, heqId]
    exact (Category.comp_id _).symm
  have hCompDualAt : ∀ {W Y : Scheme} (f : W ⟶ Y) (g : Y ⟶ X),
      (Scheme.Modules.pullbackComp f g).inv.app L.dual.obj ≫
          (Scheme.Modules.pullback f).map (dualAt g) ≫
          dAt f ((Scheme.Modules.pullback g).obj L.obj) =
        dualAt (f ≫ g) ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullbackComp f g).hom.app L.obj)).app
            (𝟙_ W.Modules) := by
    intro W Y f g
    have heqnat := (Scheme.Modules.pullbackComp f g).inv.naturality
      eqm
    show (Scheme.Modules.pullbackComp f g).inv.app L.dual.obj ≫
        (Scheme.Modules.pullback f).map
          ((Scheme.Modules.pullback g).map eqm ≫
            dAt g L.obj) ≫
        dAt f ((Scheme.Modules.pullback g).obj L.obj) =
      ((Scheme.Modules.pullback (f ≫ g)).map eqm ≫
          dAt (f ≫ g) L.obj) ≫
        (MonoidalClosed.pre ((Scheme.Modules.pullbackComp f g).hom.app L.obj)).app
          (𝟙_ W.Modules)
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% heqnat.symm, hCompD f g L.obj]
  have hInvDualAt : ∀ {W Y : Scheme} (f : W ⟶ Y) (g : Y ⟶ X),
      (Scheme.Modules.pullback f).map (inv (dualAt g)) ≫
          (Scheme.Modules.pullbackComp f g).hom.app L.dual.obj ≫ dualAt (f ≫ g) =
        dAt f ((Scheme.Modules.pullback g).obj L.obj) ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullbackComp f g).inv.app L.obj)).app
            (𝟙_ W.Modules) := by
    intro W Y f g
    haveI : IsIso (dualAt g) := hdualAtIso g
    haveI : IsIso (dualAt (f ≫ g)) := hdualAtIso (f ≫ g)
    have hcomp := hCompDualAt f g
    have hpre : (Scheme.Modules.pullbackComp f g).hom.app L.dual.obj ≫ dualAt (f ≫ g) ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullbackComp f g).hom.app L.obj)).app
            (𝟙_ W.Modules) =
        (Scheme.Modules.pullback f).map (dualAt g) ≫
          dAt f ((Scheme.Modules.pullback g).obj L.obj) := by
      rw [← hcomp]
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Category.id_comp]
    rw [← cancel_mono ((MonoidalClosed.pre ((Scheme.Modules.pullbackComp f g).hom.app L.obj)).app
      (𝟙_ W.Modules))]
    simp only [Category.assoc]
    rw [hpre, IsIso.inv_hom_id_map_assoc]
    simp only [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id_app,
      Iso.hom_inv_id, Functor.comp_obj, MonoidalClosed.pre_id, NatTrans.id_app,
      Category.comp_id]
  haveI : IsIso (dualAt ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))) :=
    hdualAtIso _
  haveI : IsIso (dualAt ((Over.forget S).map (snd G (Over.mk p)))) := hdualAtIso _
  let ca : (Scheme.Modules.pullback ((Over.forget S).map
        (ModObj.smul (M := G) (X := Over.mk p)))).obj L.dual.obj ≅
      (ihom ((Scheme.Modules.pullback ((Over.forget S).map
        (ModObj.smul (M := G) (X := Over.mk p)))).obj L.obj)).obj
        (𝟙_ ((Over.forget S).obj (G ⊗ Over.mk p)).Modules) :=
    asIso (dualAt _)
  let cq : (Scheme.Modules.pullback ((Over.forget S).map
        (snd G (Over.mk p)))).obj L.dual.obj ≅
      (ihom ((Scheme.Modules.pullback ((Over.forget S).map
        (snd G (Over.mk p)))).obj L.obj)).obj
        (𝟙_ ((Over.forget S).obj (G ⊗ Over.mk p)).Modules) :=
    asIso (dualAt _)
  let mid : (ihom ((Scheme.Modules.pullback ((Over.forget S).map
          (ModObj.smul (M := G) (X := Over.mk p)))).obj L.obj)).obj
        (𝟙_ ((Over.forget S).obj (G ⊗ Over.mk p)).Modules) ≅
      (ihom ((Scheme.Modules.pullback ((Over.forget S).map
          (snd G (Over.mk p)))).obj L.obj)).obj
        (𝟙_ ((Over.forget S).obj (G ⊗ Over.mk p)).Modules) :=
    asIso ((MonoidalClosed.pre lin.pullbackIso.inv).app
      (𝟙_ ((Over.forget S).obj (G ⊗ Over.mk p)).Modules))
  let dlIso : (Scheme.Modules.pullback ((Over.forget S).map
        (ModObj.smul (M := G) (X := Over.mk p)))).obj L.dual.obj ≅
      (Scheme.Modules.pullback ((Over.forget S).map
        (snd G (Over.mk p)))).obj L.dual.obj :=
    ca ≪≫ mid ≪≫ cq.symm
  have hdlIsoHom : dlIso.hom =
      dualAt ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) ≫
        (MonoidalClosed.pre lin.pullbackIso.inv).app
          (𝟙_ ((Over.forget S).obj (G ⊗ Over.mk p)).Modules) ≫
        inv (dualAt ((Over.forget S).map (snd G (Over.mk p)))) := by
    simp only [dlIso, ca, cq, mid, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv]
  have hPushStep : ∀ {W : Scheme} (f : W ⟶ (Over.forget S).obj (G ⊗ Over.mk p)),
      (Scheme.Modules.pullbackComp f ((Over.forget S).map
          (ModObj.smul (M := G) (X := Over.mk p)))).inv.app L.dual.obj ≫
          (Scheme.Modules.pullback f).map dlIso.hom ≫
          (Scheme.Modules.pullbackComp f ((Over.forget S).map
            (snd G (Over.mk p)))).hom.app L.dual.obj ≫
          dualAt (f ≫ ((Over.forget S).map (snd G (Over.mk p)))) =
        dualAt (f ≫ ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))) ≫
          (MonoidalClosed.pre
            (inv ((Scheme.Modules.pullbackComp f ((Over.forget S).map
                  (ModObj.smul (M := G) (X := Over.mk p)))).inv.app L.obj ≫
                (Scheme.Modules.pullback f).map lin.pullbackIso.hom ≫
                (Scheme.Modules.pullbackComp f ((Over.forget S).map
                  (snd G (Over.mk p)))).hom.app L.obj))).app (𝟙_ W.Modules) := by
    intro W f
    haveI : IsIso (dualAt ((Over.forget S).map (snd G (Over.mk p)))) := hdualAtIso _
    rw [hdlIsoHom]
    simp only [Functor.map_comp, Category.assoc]
    rw [hInvDualAt f ((Over.forget S).map (snd G (Over.mk p))),
      reassoc_of% hNatPre f lin.pullbackIso.inv,
      reassoc_of% hCompDualAt f ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))]
    simp only [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    congr 1
    congr 1
    congr 1
    apply IsIso.eq_inv_of_hom_inv_id
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
    rw [← Category.assoc ((Scheme.Modules.pullback f).map lin.pullbackIso.hom)
      ((Scheme.Modules.pullback f).map lin.pullbackIso.inv)
      ((Scheme.Modules.pullbackComp f ((Over.forget S).map
        (ModObj.smul (M := G) (X := Over.mk p)))).hom.app L.obj),
      ← Functor.map_comp, Iso.hom_inv_id]
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
      Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]
  have heqId : eqm ≫ eqinv = 𝟙 L.dual.obj :=
    (eqToHom_trans (InvertibleSheaf.dual_obj L)
      (InvertibleSheaf.dual_obj L).symm).trans (eqToHom_refl _ _)
  refine ⟨{ pullbackIso := dlIso
            isCoherent := qc_finite_type_is_coherent_module L.dual.obj
            unit := ?_
            cocycle := ?_ }, ?_⟩
  · -- unit law, transported from `lin.unit`
    let u : X ⟶ (Over.forget S).obj (G ⊗ Over.mk p) :=
      (Over.forget S).map ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ (Over.mk p)))
    have hua : u ≫ (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) = 𝟙 X := by
      change ((((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) ≫
          ModObj.smul (M := G) (X := Over.mk p)).left) = 𝟙 X
      rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
      rfl
    have huq : u ≫ (Over.forget S).map (snd G (Over.mk p)) = 𝟙 X := by
      change ((((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) ≫
          snd G (Over.mk p)).left) = 𝟙 X
      rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
      rfl
    have hφ : (Scheme.Modules.pullbackId X).inv.app L.obj ≫
          (Scheme.Modules.pullbackCongr hua.symm).hom.app L.obj ≫
          (Scheme.Modules.pullbackComp u ((Over.forget S).map
            (ModObj.smul (M := G) (X := Over.mk p)))).inv.app L.obj ≫
          (Scheme.Modules.pullback u).map lin.pullbackIso.hom ≫
          (Scheme.Modules.pullbackComp u ((Over.forget S).map
            (snd G (Over.mk p)))).hom.app L.obj ≫
          (Scheme.Modules.pullbackCongr huq).hom.app L.obj ≫
          (Scheme.Modules.pullbackId X).hom.app L.obj = 𝟙 L.obj :=
      lin.unit
    have hStep : (Scheme.Modules.pullbackId X).inv.app L.dual.obj ≫
          (Scheme.Modules.pullbackCongr hua.symm).hom.app L.dual.obj ≫
          (Scheme.Modules.pullbackComp u ((Over.forget S).map
            (ModObj.smul (M := G) (X := Over.mk p)))).inv.app L.dual.obj ≫
          (Scheme.Modules.pullback u).map dlIso.hom ≫
          (Scheme.Modules.pullbackComp u ((Over.forget S).map
            (snd G (Over.mk p)))).hom.app L.dual.obj ≫
          (Scheme.Modules.pullbackCongr huq).hom.app L.dual.obj ≫
          (Scheme.Modules.pullbackId X).hom.app L.dual.obj =
        eqm ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullbackId X).hom.app L.obj)).app
            (𝟙_ X.Modules) ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullbackCongr hua.symm).inv.app L.obj)).app
            (𝟙_ X.Modules) ≫
          (MonoidalClosed.pre
            (inv ((Scheme.Modules.pullbackComp u ((Over.forget S).map
                  (ModObj.smul (M := G) (X := Over.mk p)))).inv.app L.obj ≫
                (Scheme.Modules.pullback u).map lin.pullbackIso.hom ≫
                (Scheme.Modules.pullbackComp u ((Over.forget S).map
                  (snd G (Over.mk p)))).hom.app L.obj))).app (𝟙_ X.Modules) ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullbackCongr huq).inv.app L.obj)).app
            (𝟙_ X.Modules) ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullbackId X).inv.app L.obj)).app
            (𝟙_ X.Modules) ≫
          eqinv := by
      rw [hIdDualAtHom, reassoc_of% hCongrDualAt huq, reassoc_of% hPushStep u,
        reassoc_of% hCongrDualAt hua.symm, reassoc_of% hIdDualAtInv]
    refine hStep.trans ?_
    have hInvφ : inv ((Scheme.Modules.pullbackId X).inv.app L.obj ≫
          (Scheme.Modules.pullbackCongr hua.symm).hom.app L.obj ≫
          (Scheme.Modules.pullbackComp u ((Over.forget S).map
            (ModObj.smul (M := G) (X := Over.mk p)))).inv.app L.obj ≫
          (Scheme.Modules.pullback u).map lin.pullbackIso.hom ≫
          (Scheme.Modules.pullbackComp u ((Over.forget S).map
            (snd G (Over.mk p)))).hom.app L.obj ≫
          (Scheme.Modules.pullbackCongr huq).hom.app L.obj ≫
          (Scheme.Modules.pullbackId X).hom.app L.obj) = 𝟙 L.obj := by
      rw [← IsIso.inv_id (X := L.obj)]
      exact IsIso.inv_eq_inv.mpr hφ
    have hC_U : (((((Scheme.Modules.pullbackId X).inv.app L.obj ≫
          (Scheme.Modules.pullbackCongr huq).inv.app L.obj) ≫
          inv ((Scheme.Modules.pullbackComp u ((Over.forget S).map
              (ModObj.smul (M := G) (X := Over.mk p)))).inv.app L.obj ≫
            (Scheme.Modules.pullback u).map lin.pullbackIso.hom ≫
            (Scheme.Modules.pullbackComp u ((Over.forget S).map
              (snd G (Over.mk p)))).hom.app L.obj)) ≫
          (Scheme.Modules.pullbackCongr hua.symm).inv.app L.obj) ≫
          (Scheme.Modules.pullbackId X).hom.app L.obj) =
        inv ((Scheme.Modules.pullbackId X).inv.app L.obj ≫
          (Scheme.Modules.pullbackCongr hua.symm).hom.app L.obj ≫
          (Scheme.Modules.pullbackComp u ((Over.forget S).map
            (ModObj.smul (M := G) (X := Over.mk p)))).inv.app L.obj ≫
          (Scheme.Modules.pullback u).map lin.pullbackIso.hom ≫
          (Scheme.Modules.pullbackComp u ((Over.forget S).map
            (snd G (Over.mk p)))).hom.app L.obj ≫
          (Scheme.Modules.pullbackCongr huq).hom.app L.obj ≫
          (Scheme.Modules.pullbackId X).hom.app L.obj) := by
      simp [Category.assoc, IsIso.inv_comp]
    haveI : IsIso eqinv :=
      (eqToIso (InvertibleSheaf.dual_obj L).symm).isIso_hom
    have hPres : (MonoidalClosed.pre ((Scheme.Modules.pullbackId X).hom.app L.obj)).app
          (𝟙_ X.Modules) ≫
        (MonoidalClosed.pre ((Scheme.Modules.pullbackCongr hua.symm).inv.app L.obj)).app
          (𝟙_ X.Modules) ≫
        (MonoidalClosed.pre
          (inv ((Scheme.Modules.pullbackComp u ((Over.forget S).map
                (ModObj.smul (M := G) (X := Over.mk p)))).inv.app L.obj ≫
              (Scheme.Modules.pullback u).map lin.pullbackIso.hom ≫
              (Scheme.Modules.pullbackComp u ((Over.forget S).map
                (snd G (Over.mk p)))).hom.app L.obj))).app (𝟙_ X.Modules) ≫
        (MonoidalClosed.pre ((Scheme.Modules.pullbackCongr huq).inv.app L.obj)).app
          (𝟙_ X.Modules) ≫
        (MonoidalClosed.pre ((Scheme.Modules.pullbackId X).inv.app L.obj)).app
          (𝟙_ X.Modules) = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.comp_app,
        ← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← MonoidalClosed.pre_map,
        ← MonoidalClosed.pre_map, ← MonoidalClosed.pre_map, hC_U, hInvφ]
      exact (congrArg (fun α => α.app (𝟙_ X.Modules))
        (MonoidalClosed.pre_id L.obj)).trans (NatTrans.id_app _ _)
    refine (congrArg (fun φ => eqm ≫ φ ≫ eqinv) hPres).trans ?_
    exact (congrArg (fun φ => φ ≫ eqinv) (Category.comp_id eqm)).trans heqId
  · -- cocycle law, transported from `lin.cocycle` via the isolated helper:
    -- the helper keeps the `cocycle` field's data lets verbatim with its three
    -- equations over them, so after introducing the goal's lets it applies to
    -- the introduced hypotheses directly; clear the let-values of the
    -- transported data so the check does not unfold `dlIso`/`dualAt`
    clear_value dlIso dualAt ca cq mid dAt
    intro a q m b r hma hbq hmq
    with_reducible exact dualLinearizationCocycleCase p L lin dlIso dualAt hPushStep hCongrDualAt hdualAtIso hma hbq hmq
  · -- duality equation
    show dualAt ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) ≫
        (MonoidalClosed.pre lin.pullbackIso.inv).app
          (𝟙_ ((Over.forget S).obj (G ⊗ Over.mk p)).Modules) =
      dlIso.hom ≫ dualAt ((Over.forget S).map (snd G (Over.mk p)))
    haveI : IsIso (dualAt ((Over.forget S).map (snd G (Over.mk p)))) := hdualAtIso _
    rw [hdlIsoHom]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]

end HodgeAtoms
