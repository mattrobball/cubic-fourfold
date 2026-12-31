module
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarIterate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public noncomputable section
open CategoryTheory Bicategory MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (ι map)
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)

variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}

open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
variable {Y W : StackInGroupoids.{0}}
    {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z π pX)
    (B : PointedContractingA1Action Y W ρ pY)
    (q : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    (L : StructureSheafLinearPicardStack J O P)
    (n : Z.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) [n.Full] [n.Faithful]
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ D) [E.Faithful]
    (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (o : q ≫ π ≅ ρ ≫ u)
    (hn : n ⋙ Pseudofunctor.CoGrothendieck.forget P = map π ⋙ E)
    (R : D ⥤ P.CoGrothendieck)
    (s : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) → O.obj.obj (op (n.obj z).base))
    (c : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
      let y := n.obj z
      n.obj ⟨z.base, (A.m z.base r).obj z.fiber⟩ ≅
        ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩)
    (d : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (r : Γ(w.base, ⊤)),
      let y := n.obj ((map q).obj w)
      n.obj ((map q).obj ⟨w.base, (B.m w.base r).obj w.fiber⟩) ≅
        ⟨y.base, (L.scalar y.base (s ((map q).obj w) r)).obj y.fiber⟩)
    (c₀ : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj z
      letI := L.monoidal y.base
      n.obj ⟨z.base, (A.zeroSection.app ⟨op z.base⟩).toFunctor.obj
        ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)
    (d₀ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj ((map q).obj w)
      letI := L.monoidal y.base
      n.obj ((map q).obj ⟨w.base, (B.zeroSection.app ⟨op w.base⟩).toFunctor.obj
        ((ρ.app ⟨op w.base⟩).toFunctor.obj w.fiber)⟩) ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)

universe u v w t s t' s'

theorem chartForwardLiftScalarCells_projAux
    {C : Type u} [Category.{v} C] {D : Type t} [Category.{s} D]
    {B : Type t'} [Category.{s'} B]
    {G X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u}} (π : G ⟶ X)
    (m : G.CoGrothendieck ⥤ D) [m.Full] [m.Faithful] (r : D ⥤ B)
    (b : X.CoGrothendieck ⥤ B) [b.Faithful] (h : m ⋙ r = map π ⋙ b)
    {y₁ y₂ : G.CoGrothendieck} (e : m.obj y₁ ≅ m.obj y₂)
    (δ : (map π).obj y₁ ⟶ (map π).obj y₂)
    (he : r.map e.hom = eqToHom (Functor.congr_obj h y₁) ≫ b.map δ ≫
      eqToHom (Functor.congr_obj h y₂).symm) :
    (map π).map (m.preimage e.hom) = δ := by
  apply b.map_injective
  have eq := Functor.congr_hom h (m.preimage e.hom)
  rw [Functor.comp_map, m.map_preimage, he, Functor.comp_map] at eq
  exact (cancel_mono _).mp ((cancel_epi _).mp eq.symm)


def chartForwardLiftScalarCells_aApp (hbase : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      (n.preimageIso ((d w t) ≪≫ (c ((map q).obj w) t).symm)).hom.base = 𝟙 w.base)
    (T : Scheme.{0}) (r : Γ(T, ⊤)) (x : W.toSchPseudofunctor.obj ⟨op T⟩) :
    (B.m T r ⋙ atTest(q, T)).obj x ⟶ (atTest(q, T) ⋙ A.m T r).obj x :=
  (n.preimageIso ((d ⟨T, x⟩ r) ≪≫ (c ((map q).obj ⟨T, x⟩) r).symm)).hom.fiber ≫
    eqToHom (by
      have hb := hbase ⟨T, x⟩ r
      rw [hb]
      rfl) ≫
    (Z.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
      ((atTest(q, T) ⋙ A.m T r).obj x)

def chartForwardLiftScalarCells_aInv (hbaseInv : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)) (x : W.toSchPseudofunctor.obj ⟨op T⟩),
      (n.preimageIso ((d ⟨T, x⟩ r) ≪≫ (c ((map q).obj ⟨T, x⟩) r).symm)).inv.base = 𝟙 T)
    (T : Scheme.{0}) (r : Γ(T, ⊤)) (x : W.toSchPseudofunctor.obj ⟨op T⟩) :
    (atTest(q, T) ⋙ A.m T r).obj x ⟶ (B.m T r ⋙ atTest(q, T)).obj x :=
  (n.preimageIso ((d ⟨T, x⟩ r) ≪≫ (c ((map q).obj ⟨T, x⟩) r).symm)).inv.fiber ≫
    eqToHom (by
      have hb := hbaseInv T r x
      rw [hb]
      rfl) ≫
    (Z.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
      ((B.m T r ⋙ atTest(q, T)).obj x)

theorem chartForwardLiftScalarCells_proj
    (hc : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
      (c z r).hom.base ≫ (eqToIso hn).hom.app z =
        (eqToIso hn).hom.app ⟨z.base, (A.m z.base r).obj z.fiber⟩ ≫
          E.map ((ι X.toSchPseudofunctor z.base).map
            (scalarOverAt π pX A.action A.action_over z.base r z.fiber)))
    (hd : ∀ w t, (d w t).hom.base ≫ ((chartForwardBaseIso q n E u o hn) w).hom =
        ((chartForwardBaseIso q n E u o hn) ⟨w.base, (B.m w.base t).obj w.fiber⟩).hom ≫
          E.map ((ι X.toSchPseudofunctor w.base).map
            (atTest(u,w.base).map (scalarOverAt ρ pY B.action B.action_over w.base t w.fiber)))) :
    ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      (map π).map (n.preimageIso ((d w t) ≪≫ (c ((map q).obj w) t).symm)).hom =
        (ι X.toSchPseudofunctor w.base).map
          (onTest(o, w.base) ((B.m w.base t).obj w.fiber) ≫
            atTest(u, w.base).map
              (scalarOverAt ρ pY B.action B.action_over w.base t w.fiber) ≫
            onTest(o.symm, w.base) w.fiber ≫
            ((A.action_over.inv.as.app ⟨op w.base⟩).toNatTrans.app ((scalarSectionOnTest π pX w.base t).obj ((map q).obj w).fiber))) := by
  have hEqGen : ∀ {F G : Z.toSchPseudofunctor.CoGrothendieck ⥤ D} (h : F = G)
      (z : Z.toSchPseudofunctor.CoGrothendieck),
      (eqToIso h).hom.app z = eqToHom (Functor.congr_obj h z) := by
    intro F G h z
    subst h
    simp
  have hEqInvGen : ∀ {F G : Z.toSchPseudofunctor.CoGrothendieck ⥤ D} (h : F = G)
      (z : Z.toSchPseudofunctor.CoGrothendieck),
      (eqToIso h).inv.app z = eqToHom (Functor.congr_obj h z).symm := by
    intro F G h z
    subst h
    simp
  have hnα : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      n.map (n.preimageIso ((d w t) ≪≫ (c ((map q).obj w) t).symm)).hom =
        (d w t).hom ≫ (c ((map q).obj w) t).inv := by
    intro w t
    rw [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom]
  intro w t
  have hcinvGen : ∀ {P Q S T : D} (hom : P ⟶ Q) (inv : Q ⟶ P)
      (hih : inv ≫ hom = 𝟙 Q) (eqz : Q ⟶ S) (eqt : P ⟶ T) (e1 : T ⟶ S) (e2 : S ⟶ T) [Mono e1],
      hom ≫ eqz = eqt ≫ e1 → e2 ≫ e1 = 𝟙 S → inv ≫ eqt = eqz ≫ e2 := by
    intro P Q S T hom inv hih eqz eqt e1 e2 _ hc' h21
    apply (cancel_mono e1).mp
    rw [Category.assoc, ← hc', ← Category.assoc, hih, Category.id_comp,
      Category.assoc, h21, Category.comp_id]
  have hcinv : (c ((map q).obj w) t).inv.base ≫
      (eqToIso hn).hom.app
        ⟨((map q).obj w).base, (A.m ((map q).obj w).base t).obj ((map q).obj w).fiber⟩ =
    (eqToIso hn).hom.app ((map q).obj w) ≫
      E.map ((ι X.toSchPseudofunctor w.base).map
        (((A.action_over.inv.as.app ⟨op w.base⟩).toNatTrans.app ((scalarSectionOnTest π pX w.base t).obj ((map q).obj w).fiber)))) := by
    have hih : (c ((map q).obj w) t).inv.base ≫ (c ((map q).obj w) t).hom.base = 𝟙 _ :=
      congrArg Pseudofunctor.CoGrothendieck.Hom.base (c ((map q).obj w) t).inv_hom_id
    have hid2' : ((A.action_over.inv.as.app ⟨op w.base⟩).toNatTrans.app
          ((scalarSectionOnTest π pX w.base t).obj ((map q).obj w).fiber)) ≫
        scalarOverAt π pX A.action A.action_over w.base t ((map q).obj w).fiber = 𝟙 _ := by
      have h := Cat.Hom.inv_hom_id_toNatTrans_app
        (Pseudofunctor.StrongTrans.isoApp A.action_over ⟨op w.base⟩)
        ((scalarSectionOnTest π pX w.base t).obj ((map q).obj w).fiber)
      rwa [Pseudofunctor.StrongTrans.isoApp_inv,
        Pseudofunctor.StrongTrans.isoApp_hom] at h
    have mapPair : ∀ {C : Type 1} [Category.{0} C] {C' : Type 1} [Category.{0} C']
        (I : C ⥤ C') (G : C' ⥤ D) {a b : C} (i : a ⟶ b) (j : b ⟶ a),
        i ≫ j = 𝟙 a → G.map (I.map i) ≫ G.map (I.map j) = 𝟙 _ := by
      intro C _ C' _ I G a b i j hij
      rw [← Functor.map_comp, ← Functor.map_comp, hij, I.map_id, G.map_id]
    have h21 : E.map ((ι X.toSchPseudofunctor w.base).map
          ((A.action_over.inv.as.app ⟨op w.base⟩).toNatTrans.app
            ((scalarSectionOnTest π pX w.base t).obj ((map q).obj w).fiber))) ≫
        E.map ((ι X.toSchPseudofunctor ((map q).obj w).base).map
          (scalarOverAt π pX A.action A.action_over ((map q).obj w).base t
            ((map q).obj w).fiber)) = 𝟙 _ := by
      exact mapPair (ι X.toSchPseudofunctor w.base) E _ _ hid2'
    exact hcinvGen _ _ hih _ _ _ _ (hc ((map q).obj w) t) h21
  have hdkey : (d w t).hom.base ≫ (eqToIso hn).hom.app ((map q).obj w) =
      (eqToIso hn).hom.app ((map q).obj ⟨w.base, (B.m w.base t).obj w.fiber⟩) ≫
        E.map ((ι X.toSchPseudofunctor w.base).map
          (onTest(o, w.base) ((B.m w.base t).obj w.fiber) ≫
            atTest(u, w.base).map
              (scalarOverAt ρ pY B.action B.action_over w.base t w.fiber) ≫
            onTest(o.symm, w.base) w.fiber)) := by
    have hidO : onTest(o.symm, w.base) w.fiber ≫ onTest(o, w.base) w.fiber = 𝟙 _ := by
      have h := Cat.Hom.inv_hom_id_toNatTrans_app
        (Pseudofunctor.StrongTrans.isoApp o ⟨op w.base⟩) w.fiber
      rwa [Pseudofunctor.StrongTrans.isoApp_inv,
        Pseudofunctor.StrongTrans.isoApp_hom] at h
    have hψ : (onTest(o, w.base) ((B.m w.base t).obj w.fiber) ≫
          atTest(u, w.base).map
            (scalarOverAt ρ pY B.action B.action_over w.base t w.fiber) ≫
          onTest(o.symm, w.base) w.fiber) ≫ onTest(o, w.base) w.fiber =
        onTest(o, w.base) ((B.m w.base t).obj w.fiber) ≫
          atTest(u, w.base).map
            (scalarOverAt ρ pY B.action B.action_over w.base t w.fiber) := by
      erw [Category.assoc, Category.assoc, hidO, Category.comp_id]
    apply (cancel_mono (E.map ((ι X.toSchPseudofunctor w.base).map
      (onTest(o, w.base) w.fiber)))).mp
    rw [Category.assoc, ← chartForwardBaseIso_hom q n E u o hn w, hd w t,
      chartForwardBaseIso_hom q n E u o hn ⟨w.base, (B.m w.base t).obj w.fiber⟩,
      Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_comp, hψ]
  have he : (Pseudofunctor.CoGrothendieck.forget P).map
      (n.map (n.preimageIso ((d w t) ≪≫ (c ((map q).obj w) t).symm)).hom) =
    eqToHom (Functor.congr_obj hn ((map q).obj ⟨w.base, (B.m w.base t).obj w.fiber⟩)) ≫
      E.map ((ι X.toSchPseudofunctor w.base).map
        (onTest(o, w.base) ((B.m w.base t).obj w.fiber) ≫
          atTest(u, w.base).map
            (scalarOverAt ρ pY B.action B.action_over w.base t w.fiber) ≫
          onTest(o.symm, w.base) w.fiber ≫
          ((A.action_over.inv.as.app ⟨op w.base⟩).toNatTrans.app ((scalarSectionOnTest π pX w.base t).obj ((map q).obj w).fiber)))) ≫
      eqToHom (Functor.congr_obj hn
        ⟨((map q).obj w).base, (A.m ((map q).obj w).base t).obj
          ((map q).obj w).fiber⟩).symm := by
    rw [hnα w t]
    show (d w t).hom.base ≫ (c ((map q).obj w) t).inv.base = _
    rw [← hEqGen hn ((map q).obj ⟨w.base, (B.m w.base t).obj w.fiber⟩),
      ← hEqInvGen hn ⟨((map q).obj w).base, (A.m ((map q).obj w).base t).obj
        ((map q).obj w).fiber⟩,
      ← Iso.app_inv, ← Category.assoc, Iso.eq_comp_inv, Iso.app_hom,
      Category.assoc, hcinv, ← Category.assoc, hdkey, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp]
    simp only [Category.assoc]
  have he' : (Pseudofunctor.CoGrothendieck.forget P).map
      ((d w t).hom ≫ (c ((map q).obj w) t).inv) =
      eqToHom (Functor.congr_obj hn ((map q).obj ⟨w.base, (B.m w.base t).obj w.fiber⟩)) ≫
        E.map ((ι X.toSchPseudofunctor w.base).map
          (onTest(o, w.base) ((B.m w.base t).obj w.fiber) ≫
            atTest(u, w.base).map
              (scalarOverAt ρ pY B.action B.action_over w.base t w.fiber) ≫
            onTest(o.symm, w.base) w.fiber ≫
            ((A.action_over.inv.as.app ⟨op w.base⟩).toNatTrans.app ((scalarSectionOnTest π pX w.base t).obj ((map q).obj w).fiber)))) ≫
        eqToHom (Functor.congr_obj hn
          ⟨((map q).obj w).base, (A.m ((map q).obj w).base t).obj
            ((map q).obj w).fiber⟩).symm := by
    rw [← hnα w t]
    exact he
  exact chartForwardLiftScalarCells_projAux π n (Pseudofunctor.CoGrothendieck.forget P) E hn
    ((d w t) ≪≫ (c ((map q).obj w) t).symm)
    ((ι X.toSchPseudofunctor w.base).map
      (onTest(o, w.base) ((B.m w.base t).obj w.fiber) ≫
        atTest(u, w.base).map
          (scalarOverAt ρ pY B.action B.action_over w.base t w.fiber) ≫
        onTest(o.symm, w.base) w.fiber ≫
        ((A.action_over.inv.as.app ⟨op w.base⟩).toNatTrans.app ((scalarSectionOnTest π pX w.base t).obj ((map q).obj w).fiber)))) he'

theorem chartForwardLiftScalarCells_imap (hbase : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      (n.preimageIso ((d w t) ≪≫ (c ((map q).obj w) t).symm)).hom.base = 𝟙 w.base)
    (T : Scheme.{0}) (r : Γ(T, ⊤)) (x : W.toSchPseudofunctor.obj ⟨op T⟩) :
    (ι Z.toSchPseudofunctor T).map (chartForwardLiftScalarCells_aApp A B q L n s c d hbase T r x) =
      (n.preimageIso ((d ⟨T, x⟩ r) ≪≫ (c ((map q).obj ⟨T, x⟩) r).symm)).hom := by
    refine CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.ext _ _ (hbase ⟨T, x⟩ r).symm ?_
    rw [show chartForwardLiftScalarCells_aApp A B q L n s c d hbase T r x =
        ((n.preimageIso ((d ⟨T, x⟩ r) ≪≫ (c ((map q).obj ⟨T, x⟩) r).symm)).hom.fiber ≫
          eqToHom (by
            have hb := hbase ⟨T, x⟩ r
            rw [hb]
            rfl) ≫
          (Z.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
            ((atTest(q, T) ⋙ A.m T r).obj x)) from rfl,
      CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_fiber, Category.assoc, Category.assoc,
      Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]

theorem chartForwardLiftScalarCells_imapInv (hbaseInv : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)) (x : W.toSchPseudofunctor.obj ⟨op T⟩),
      (n.preimageIso ((d ⟨T, x⟩ r) ≪≫ (c ((map q).obj ⟨T, x⟩) r).symm)).inv.base = 𝟙 T)
    (T : Scheme.{0}) (r : Γ(T, ⊤)) (x : W.toSchPseudofunctor.obj ⟨op T⟩) :
    (ι Z.toSchPseudofunctor T).map (chartForwardLiftScalarCells_aInv A B q L n s c d hbaseInv T r x) =
      (n.preimageIso ((d ⟨T, x⟩ r) ≪≫ (c ((map q).obj ⟨T, x⟩) r).symm)).inv := by
    refine CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.ext _ _ (hbaseInv T r x).symm ?_
    rw [show chartForwardLiftScalarCells_aInv A B q L n s c d hbaseInv T r x =
        ((n.preimageIso ((d ⟨T, x⟩ r) ≪≫ (c ((map q).obj ⟨T, x⟩) r).symm)).inv.fiber ≫
          eqToHom (by
            have hb := hbaseInv T r x
            rw [hb]
            rfl) ≫
          (Z.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
            ((B.m T r ⋙ atTest(q, T)).obj x)) from rfl,
      CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_fiber, Category.assoc, Category.assoc,
      Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]

theorem chartForwardLiftScalarCells_nat (hbase : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      (n.preimageIso ((d w t) ≪≫ (c ((map q).obj w) t).symm)).hom.base = 𝟙 w.base)
    (hιmap : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)) (x : W.toSchPseudofunctor.obj ⟨op T⟩),
      (ι Z.toSchPseudofunctor T).map (chartForwardLiftScalarCells_aApp A B q L n s c d hbase T r x) =
        (n.preimageIso ((d ⟨T, x⟩ r) ≪≫ (c ((map q).obj ⟨T, x⟩) r).symm)).hom)
    (hnα : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      n.map (n.preimageIso ((d w t) ≪≫ (c ((map q).obj w) t).symm)).hom =
        (d w t).hom ≫ (c ((map q).obj w) t).inv)
    (hA : normalGlobalScalarCoherence A L n s c c₀)
    (hB : normalGlobalScalarCoherence B L (map q ⋙ n) (fun w => s ((map q).obj w)) d d₀)
    (T : Scheme.{0}) (r : Γ(T, ⊤)) {x y : W.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ y) :
    atTest(q, T).map ((B.m T r).map f) ≫ chartForwardLiftScalarCells_aApp A B q L n s c d hbase T r y =
      chartForwardLiftScalarCells_aApp A B q L n s c d hbase T r x ≫ (A.m T r).map (atTest(q, T).map f) := by
    obtain ⟨hB', eB⟩ := chartActionScalarVerticalNaturality B L (map q ⋙ n)
      (fun w => s ((map q).obj w)) d d₀ hB T r f
    obtain ⟨hA', eA⟩ := chartActionScalarVerticalNaturality A L n s c c₀ hA T r
      (atTest(q, T).map f)
    have hscaled : normalPicardScaledArrowFrom L
        ((map q ⋙ n).map ((ι W.toSchPseudofunctor T).map f))
        (s ((map q).obj ⟨T, y⟩) r) (s ((map q).obj ⟨T, x⟩) r) hB' =
      normalPicardScaledArrowFrom L
        (n.map ((ι Z.toSchPseudofunctor T).map (atTest(q, T).map f)))
        (s ⟨T, atTest(q, T).obj y⟩ r) (s ⟨T, atTest(q, T).obj x⟩ r) hA' := by
      congr 1
      rw [Functor.comp_map,
        Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
    rw [Functor.comp_map] at eB
    let := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful
      (F := Z.toSchPseudofunctor) T
    apply (ι Z.toSchPseudofunctor T).map_injective
    apply n.map_injective
    have hcyi : (c ((map q).obj ⟨T, y⟩) r).inv =
        (c ⟨T, atTest(q, T).obj y⟩ r).inv := rfl
    have hcxi : (c ((map q).obj ⟨T, x⟩) r).inv =
        (c ⟨T, atTest(q, T).obj x⟩ r).inv := rfl
    rw [Functor.map_comp (ι Z.toSchPseudofunctor T)
        (atTest(q, T).map ((B.m T r).map f)) (chartForwardLiftScalarCells_aApp A B q L n s c d hbase T r y),
      Functor.map_comp (ι Z.toSchPseudofunctor T) (chartForwardLiftScalarCells_aApp A B q L n s c d hbase T r x)
        ((A.m T r).map (atTest(q, T).map f)),
      hιmap, hιmap,
      ← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
      Functor.map_comp, Functor.map_comp,
      hnα ⟨T, y⟩ r, hnα ⟨T, x⟩ r, hcyi, hcxi]
    apply (cancel_mono (c ⟨T, atTest(q, T).obj y⟩ r).hom).mp
    have stepLgen : ∀ {A₁ B₁ C₁ D₁ : P.CoGrothendieck} (a : A₁ ⟶ B₁) (d₁ : B₁ ⟶ C₁)
        (i : D₁ ≅ C₁),
        (a ≫ (d₁ ≫ i.inv)) ≫ i.hom = a ≫ d₁ := by
      intro A₁ B₁ C₁ D₁ a d₁ i
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have stepRgen : ∀ {A₁ B₁ C₁ D₁ E₁ : P.CoGrothendieck} (d₁ : A₁ ⟶ B₁) (i : C₁ ≅ B₁)
        (a : C₁ ⟶ D₁) (j : D₁ ≅ E₁) (t : B₁ ⟶ E₁), a ≫ j.hom = i.hom ≫ t →
        (((d₁ ≫ i.inv) ≫ a) ≫ j.hom) = d₁ ≫ t := by
      intro A₁ B₁ C₁ D₁ E₁ d₁ i a j t h
      rw [Category.assoc, Category.assoc, h, ← Category.assoc i.inv i.hom t,
        Iso.inv_hom_id, Category.id_comp]
    have stepL : (n.map ((map q).map ((ι W.toSchPseudofunctor T).map ((B.m T r).map f))) ≫
          ((d ⟨T, y⟩ r).hom ≫ (c ⟨T, atTest(q, T).obj y⟩ r).inv)) ≫
          (c ⟨T, atTest(q, T).obj y⟩ r).hom =
        (d ⟨T, x⟩ r).hom ≫ normalPicardScaledArrowFrom L
          (n.map ((ι Z.toSchPseudofunctor T).map (atTest(q, T).map f)))
          (s ⟨T, atTest(q, T).obj y⟩ r) (s ⟨T, atTest(q, T).obj x⟩ r) hA' :=
      calc (n.map ((map q).map ((ι W.toSchPseudofunctor T).map ((B.m T r).map f))) ≫
            ((d ⟨T, y⟩ r).hom ≫ (c ⟨T, atTest(q, T).obj y⟩ r).inv)) ≫
            (c ⟨T, atTest(q, T).obj y⟩ r).hom
          = n.map ((map q).map ((ι W.toSchPseudofunctor T).map ((B.m T r).map f))) ≫
            (d ⟨T, y⟩ r).hom := stepLgen _ _ _
        _ = (d ⟨T, x⟩ r).hom ≫ normalPicardScaledArrowFrom L
            ((map q ⋙ n).map ((ι W.toSchPseudofunctor T).map f))
            (s ((map q).obj ⟨T, y⟩) r) (s ((map q).obj ⟨T, x⟩) r) hB' := eB
        _ = (d ⟨T, x⟩ r).hom ≫ normalPicardScaledArrowFrom L
            (n.map ((ι Z.toSchPseudofunctor T).map (atTest(q, T).map f)))
            (s ⟨T, atTest(q, T).obj y⟩ r) (s ⟨T, atTest(q, T).obj x⟩ r) hA' :=
          congrArg _ hscaled
    have stepR : (((d ⟨T, x⟩ r).hom ≫ (c ⟨T, atTest(q, T).obj x⟩ r).inv) ≫
          n.map ((ι Z.toSchPseudofunctor T).map ((A.m T r).map (atTest(q, T).map f)))) ≫
          (c ⟨T, atTest(q, T).obj y⟩ r).hom =
        (d ⟨T, x⟩ r).hom ≫ normalPicardScaledArrowFrom L
          (n.map ((ι Z.toSchPseudofunctor T).map (atTest(q, T).map f)))
          (s ⟨T, atTest(q, T).obj y⟩ r) (s ⟨T, atTest(q, T).obj x⟩ r) hA' :=
      stepRgen _ _ _ _ _ eA
    exact stepL.trans stepR.symm

theorem chartForwardLiftScalarCells_over (hbase : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      (n.preimageIso ((d w t) ≪≫ (c ((map q).obj w) t).symm)).hom.base = 𝟙 w.base)
    (hιmap : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)) (x : W.toSchPseudofunctor.obj ⟨op T⟩),
      (ι Z.toSchPseudofunctor T).map (chartForwardLiftScalarCells_aApp A B q L n s c d hbase T r x) =
        (n.preimageIso ((d ⟨T, x⟩ r) ≪≫ (c ((map q).obj ⟨T, x⟩) r).symm)).hom)
    (hc : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
      (c z r).hom.base ≫ (eqToIso hn).hom.app z =
        (eqToIso hn).hom.app ⟨z.base, (A.m z.base r).obj z.fiber⟩ ≫
          E.map ((ι X.toSchPseudofunctor z.base).map
            (scalarOverAt π pX A.action A.action_over z.base r z.fiber)))
    (hd : ∀ w t, (d w t).hom.base ≫ ((chartForwardBaseIso q n E u o hn) w).hom =
        ((chartForwardBaseIso q n E u o hn) ⟨w.base, (B.m w.base t).obj w.fiber⟩).hom ≫
          E.map ((ι X.toSchPseudofunctor w.base).map
            (atTest(u,w.base).map (scalarOverAt ρ pY B.action B.action_over w.base t w.fiber))))
    (T : Scheme.{0}) (r : Γ(T, ⊤)) (x : W.toSchPseudofunctor.obj ⟨op T⟩) :
    atTest(π, T).map (chartForwardLiftScalarCells_aApp A B q L n s c d hbase T r x) ≫
        scalarOverAt π pX A.action A.action_over T r (atTest(q, T).obj x) ≫
        onTest(o, T) x =
      onTest(o, T) ((B.m T r).obj x) ≫
        atTest(u, T).map (scalarOverAt ρ pY B.action B.action_over T r x) := by
    have hproj := chartForwardLiftScalarCells_proj A B q L n E u o hn s c d hc hd
    have hπ : atTest(π, T).map (chartForwardLiftScalarCells_aApp A B q L n s c d hbase T r x) =
      onTest(o, T) ((B.m T r).obj x) ≫
        atTest(u, T).map (scalarOverAt ρ pY B.action B.action_over T r x) ≫
        onTest(o.symm, T) x ≫
        ((A.action_over.inv.as.app ⟨op T⟩).toNatTrans.app
          ((scalarSectionOnTest π pX T r).obj (atTest(q, T).obj x))) := by
      let := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful
        (F := X.toSchPseudofunctor) T
      apply (ι X.toSchPseudofunctor T).map_injective
      rw [← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, hιmap, hproj]
      rfl
    rw [hπ]
    have h₁ := Cat.Hom.inv_hom_id_toNatTrans_app
      (Pseudofunctor.StrongTrans.isoApp A.action_over ⟨op T⟩)
      ((scalarSectionOnTest π pX T r).obj (atTest(q, T).obj x))
    have h₂ := Cat.Hom.inv_hom_id_toNatTrans_app
      (Pseudofunctor.StrongTrans.isoApp o ⟨op T⟩) x
    rw [Pseudofunctor.StrongTrans.isoApp_inv, Pseudofunctor.StrongTrans.isoApp_hom] at h₁ h₂
    have alg : ∀ {P Q R S U : X.toSchPseudofunctor.obj ⟨op T⟩}
        (a : P ⟶ Q) (b : Q ⟶ R) (i : R ⟶ S) (j : S ⟶ U)
        (f : U ⟶ S) (g : S ⟶ R), j ≫ f = 𝟙 _ → i ≫ g = 𝟙 _ →
        (a ≫ b ≫ i ≫ j) ≫ f ≫ g = a ≫ b := by
      intro P Q R S U a b i j f g hj hi
      simp only [Category.assoc]
      rw [← Category.assoc j f g, hj, Category.id_comp, hi, Category.comp_id]
    exact alg _ _ _ _ _ _ h₁ h₂

theorem chartForwardLiftScalarCells_cell (hbase : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      (n.preimageIso ((d w t) ≪≫ (c ((map q).obj w) t).symm)).hom.base = 𝟙 w.base)
    (hιmap : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)) (x : W.toSchPseudofunctor.obj ⟨op T⟩),
      (ι Z.toSchPseudofunctor T).map (chartForwardLiftScalarCells_aApp A B q L n s c d hbase T r x) =
        (n.preimageIso ((d ⟨T, x⟩ r) ≪≫ (c ((map q).obj ⟨T, x⟩) r).symm)).hom)
    (hnα : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      n.map (n.preimageIso ((d w t) ≪≫ (c ((map q).obj w) t).symm)).hom =
        (d w t).hom ≫ (c ((map q).obj w) t).inv)
    (w : W.toSchPseudofunctor.CoGrothendieck) (r : Γ(w.base, ⊤)) :
    n.map ((ι Z.toSchPseudofunctor w.base).map (chartForwardLiftScalarCells_aApp A B q L n s c d hbase w.base r w.fiber)) ≫
        (c ((map q).obj w) r).hom = (d w r).hom := by
    rw [hιmap]
    show n.map (n.preimageIso ((d w r) ≪≫ (c ((map q).obj w) r).symm)).hom ≫
      (c ((map q).obj w) r).hom = (d w r).hom
    rw [hnα w r, Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardLiftScalarCells
    (hc : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
      (c z r).hom.base ≫ (eqToIso hn).hom.app z =
        (eqToIso hn).hom.app ⟨z.base, (A.m z.base r).obj z.fiber⟩ ≫
          E.map ((ι X.toSchPseudofunctor z.base).map
            (scalarOverAt π pX A.action A.action_over z.base r z.fiber)))
    (hd : ∀ w t, (d w t).hom.base ≫ ((chartForwardBaseIso q n E u o hn) w).hom =
        ((chartForwardBaseIso q n E u o hn) ⟨w.base, (B.m w.base t).obj w.fiber⟩).hom ≫
          E.map ((ι X.toSchPseudofunctor w.base).map
            (atTest(u,w.base).map (scalarOverAt ρ pY B.action B.action_over w.base t w.fiber))))
    (hA : normalGlobalScalarCoherence A L n s c c₀)
    (hB : normalGlobalScalarCoherence B L (map q ⋙ n) (fun w => s ((map q).obj w)) d d₀) :
    ∃ a : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)),
        B.m T r ⋙ atTest(q,T) ≅ atTest(q,T) ⋙ A.m T r,
      (∀ (T : Scheme.{0}) (r : Γ(T, ⊤)) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
        atTest(π,T).map ((a T r).hom.app w) ≫
          scalarOverAt π pX A.action A.action_over T r (atTest(q,T).obj w) ≫ onTest(o,T) w =
          onTest(o,T) ((B.m T r).obj w) ≫
            atTest(u,T).map (scalarOverAt ρ pY B.action B.action_over T r w)) ∧
      ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (r : Γ(w.base, ⊤)),
        n.map ((ι Z.toSchPseudofunctor w.base).map ((a w.base r).hom.app w.fiber)) ≫
          (c ((map q).obj w) r).hom = (d w r).hom := by
  have hproj := chartForwardLiftScalarCells_proj A B q L n E u o hn s c d hc hd
  have hbase : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      (n.preimageIso ((d w t) ≪≫ (c ((map q).obj w) t).symm)).hom.base = 𝟙 w.base := by
    intro w t
    have hb := congrArg Pseudofunctor.CoGrothendieck.Hom.base (hproj w t)
    exact hb
  have hbaseInv : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)) (x : W.toSchPseudofunctor.obj ⟨op T⟩),
      (n.preimageIso ((d ⟨T, x⟩ r) ≪≫ (c ((map q).obj ⟨T, x⟩) r).symm)).inv.base =
        𝟙 T := by
    intro T r x
    have h2 : (n.preimageIso ((d ⟨T, x⟩ r) ≪≫ (c ((map q).obj ⟨T, x⟩) r).symm)).hom.base ≫
        (n.preimageIso ((d ⟨T, x⟩ r) ≪≫ (c ((map q).obj ⟨T, x⟩) r).symm)).inv.base =
        𝟙 T :=
      congrArg Pseudofunctor.CoGrothendieck.Hom.base
        (n.preimageIso ((d ⟨T, x⟩ r) ≪≫ (c ((map q).obj ⟨T, x⟩) r).symm)).hom_inv_id
    rw [hbase ⟨T, x⟩ r] at h2
    exact (Category.id_comp _).symm.trans h2
  have hnα : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      n.map (n.preimageIso ((d w t) ≪≫ (c ((map q).obj w) t).symm)).hom =
        (d w t).hom ≫ (c ((map q).obj w) t).inv := by
    intro w t
    rw [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom]
  have hιmap := chartForwardLiftScalarCells_imap A B q L n s c d hbase
  have hιmapInv := chartForwardLiftScalarCells_imapInv A B q L n s c d hbaseInv
  refine ⟨fun T r => NatIso.ofComponents (fun x => {
    hom := chartForwardLiftScalarCells_aApp A B q L n s c d hbase T r x
    inv := chartForwardLiftScalarCells_aInv A B q L n s c d hbaseInv T r x
    hom_inv_id := ?_
    inv_hom_id := ?_ }) ?_, ?_, ?_⟩
  · let := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful
      (F := Z.toSchPseudofunctor) T
    apply (ι Z.toSchPseudofunctor T).map_injective
    rw [Functor.map_comp, hιmap, hιmapInv, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  · let := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful
      (F := Z.toSchPseudofunctor) T
    apply (ι Z.toSchPseudofunctor T).map_injective
    rw [Functor.map_comp, hιmap, hιmapInv, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  · intro x y f
    exact chartForwardLiftScalarCells_nat A B q L n s c d c₀ d₀ hbase hιmap hnα hA hB T r f
  · intro T r x
    exact chartForwardLiftScalarCells_over A B q L n E u o hn s c d hbase hιmap hc hd T r x
  · intro w r
    exact chartForwardLiftScalarCells_cell A B q L n s c d hbase hιmap hnα w r

end HodgeAtoms.Stack.CotangentLocal
