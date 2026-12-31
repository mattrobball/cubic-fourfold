module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom_lift
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom_lift

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.chart_action_of_lift.presents_chart.total_map_naturality

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe u

set_option backward.isDefEq.respectTransparency false

section Comparison
variable {S : Scheme.{u}} {F H : FppfSliceStack S}
  (f : StackOver.Hom (StackOver.ofSlice F.val F.property.1 F.property.2)
    (StackOver.ofSlice H.val H.property.1 H.property.2)) (α : F.val ⟶ H.val)


variable (e : ∀ (U : Over S) (x : F.val.obj ⟨op U⟩),
    (sliceLeftFun f U.left).obj ((inclFibre (F := F.val) U.left U.hom).obj x) ≅
      (inclFibre (F := H.val) U.left U.hom).obj ((α.app ⟨op U⟩).toFunctor.obj x))

def sliceMapComparisonApp (U : Over S) (x : F.val.obj ⟨op U⟩) :
    (sliceMapFun f U).obj x ≅ (α.app ⟨op U⟩).toFunctor.obj x :=
  (inclFibre (F := H.val) U.left U.hom).preimageIso (eqToIso (sliceMapMkObj f U x) ≪≫ e U x)

lemma map_sliceMapComparisonApp (U : Over S) (x : F.val.obj ⟨op U⟩) :
    (inclFibre (F := H.val) U.left U.hom).map (sliceMapComparisonApp f α e U x).hom =
      eqToHom (sliceMapMkObj f U x) ≫ (e U x).hom :=
  Functor.map_preimage _ _

lemma sliceMapComparisonApp_naturality (U : Over S) {x y : F.val.obj ⟨op U⟩} (φ : x ⟶ y)
    (he : (sliceLeftFun f U.left).map ((inclFibre (F := F.val) U.left U.hom).map φ) ≫ (e U y).hom =
      (e U x).hom ≫ (inclFibre (F := H.val) U.left U.hom).map ((α.app ⟨op U⟩).toFunctor.map φ)) :
    (sliceMapFun f U).map φ ≫ (sliceMapComparisonApp f α e U y).hom =
      (sliceMapComparisonApp f α e U x).hom ≫ (α.app ⟨op U⟩).toFunctor.map φ := by
  apply (inclFibre (F := H.val) U.left U.hom).map_injective
  rw [Functor.map_comp, Functor.map_comp, map_sliceMapComparisonApp, map_sliceMapComparisonApp,
    sliceMapFun_map, map_sliceMapMor]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, he]



lemma sliceMapComparisonApp_pull {U V : Over S} (h : V ⟶ U) (x : F.val.obj ⟨op U⟩)
    (he : (sliceLeftFun f V.left).map (isoP (F := F.val) h x).hom ≫
        (sliceLeftNat f h ((inclFibre (F := F.val) U.left U.hom).obj x)).hom ≫
        (SliceExtension.pull h.left).map (e U x).hom =
      (e V ((F.val.map h.op.toLoc).toFunctor.obj x)).hom ≫
        (inclFibre (F := H.val) V.left V.hom).map ((α.naturality h.op.toLoc).hom.toNatTrans.app x) ≫
        (isoP (F := H.val) h ((α.app ⟨op U⟩).toFunctor.obj x)).hom) :
    (sliceMapComparisonApp f α e V ((F.val.map h.op.toLoc).toFunctor.obj x)).hom ≫
        (α.naturality h.op.toLoc).hom.toNatTrans.app x =
      (sliceMapNatApp f h x).hom ≫ (H.val.map h.op.toLoc).toFunctor.map
        (sliceMapComparisonApp f α e U x).hom := by
  let P := SliceExtension.pull (F := H.val) h.left
  have hm := sliceMapIsoP_naturality_Hv (Hv := H.val) h
    (sliceMapComparisonApp f α e U x).hom
  have hc : P.map (eqToHom (sliceMapMkObj f U x).symm) ≫
      P.map ((inclFibre (F := H.val) U.left U.hom).map (sliceMapComparisonApp f α e U x).hom) = P.map (e U x).hom := by
    rw [← P.map_comp, map_sliceMapComparisonApp, ← Category.assoc,
      eqToHom_symm_comp_self, Category.id_comp]
  apply (inclFibre (F := H.val) V.left V.hom).map_injective
  apply (cancel_mono (isoP (F := H.val) h ((α.app ⟨op U⟩).toFunctor.obj x)).hom).mp
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ← hm,
    ← Category.assoc _ (isoP (F := H.val) h ((sliceMapFun f U).obj x)).hom,
    sliceMapNatApp_fac, map_sliceMapComparisonApp]
  repeat rw [Category.assoc]
  erw [hc, he]

/-- A comparison of the original fibre functors with a slice map that respects pullback
identifies the lifted transformation with that slice map. -/
def sliceMapOfStackOverHom_isoOfComponents
    (hn : ∀ (U : Over S) {x y : F.val.obj ⟨op U⟩} (φ : x ⟶ y),
      (sliceLeftFun f U.left).map ((inclFibre (F := F.val) U.left U.hom).map φ) ≫ (e U y).hom =
        (e U x).hom ≫ (inclFibre (F := H.val) U.left U.hom).map ((α.app ⟨op U⟩).toFunctor.map φ))
    (hp : ∀ {U V : Over S} (h : V ⟶ U) (x : F.val.obj ⟨op U⟩),
      (sliceLeftFun f V.left).map (isoP (F := F.val) h x).hom ≫
          (sliceLeftNat f h ((inclFibre (F := F.val) U.left U.hom).obj x)).hom ≫
          (SliceExtension.pull h.left).map (e U x).hom =
        (e V ((F.val.map h.op.toLoc).toFunctor.obj x)).hom ≫
          (inclFibre (F := H.val) V.left V.hom).map ((α.naturality h.op.toLoc).hom.toNatTrans.app x) ≫
          (isoP (F := H.val) h ((α.app ⟨op U⟩).toFunctor.obj x)).hom) :
    sliceMapOfStackOverHom (F := F) (H := H) f ≅ α := by
  refine Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk
    (NatIso.ofComponents (sliceMapComparisonApp f α e a.as.unop)
      (fun φ => sliceMapComparisonApp_naturality f α e a.as.unop φ (hn _ φ)))) ?_
  intro a b q
  apply Cat.Hom₂.ext
  ext x
  change _ ≫ (α.naturality q).hom.toNatTrans.app x =
    (sliceMapNatIso f q.as.unop).hom.toNatTrans.app x ≫ _
  rw [sliceMapNatIso_hom_toNatTrans_app]
  exact sliceMapComparisonApp_pull f α e q.as.unop x (hp _ _)


end Comparison

section Isos

variable {S : Scheme.{u}} {F H : FppfSliceStack S}


/-- Lifting the extension of a slice transformation recovers it up to isomorphism. -/
def sliceMapOfStackOverHom_ofSliceMap_iso (α : F.val ⟶ H.val) :
    sliceMapOfStackOverHom (F := F) (H := H)
      (StackOver.ofSliceMap F.property.1 H.property.1 F.property.2 H.property.2 α) ≅ α := by
  let f := StackOver.ofSliceMap F.property.1 H.property.1 F.property.2 H.property.2 α
  have hf : f.left = sliceExtensionMap α :=
    StackOver.ofSliceMap_left F.property.1 H.property.1 F.property.2 H.property.2 α
  have hfun (U : Over S) : (inclFibre (F := F.val) U.left U.hom) ⋙ sliceLeftFun f U.left =
      (α.app ⟨op U⟩).toFunctor ⋙ (inclFibre (F := H.val) U.left U.hom) := by
    rw [sliceLeftFun_apply, hf]
    exact sliceMap_inclFibre_eq α U.left U.hom
  refine sliceMapOfStackOverHom_isoOfComponents (F := F) (H := H) f α
    (fun U x => eqToIso (Functor.congr_obj (hfun U) x)) ?_ ?_
  · intro U x y φ
    simpa only [eqToIso.hom, eqToHom_app, Functor.comp_map] using (eqToIso (hfun U)).hom.naturality φ
  · intro U V h x
    have hh : ∃ h₁ h₂, (sliceLeftNat f h ((inclFibre (F := F.val) U.left U.hom).obj x)).hom =
        eqToHom h₁ ≫ (inclFibre (F := H.val) V.left V.hom).map ((α.naturality h.op.toLoc).hom.toNatTrans.app x) ≫ eqToHom h₂ := by
      change ∃ h₁ h₂, (f.left.naturality h.left.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F.val) U.left U.hom).obj x) =
        eqToHom h₁ ≫ (inclFibre (F := H.val) V.left V.hom).map ((α.naturality h.op.toLoc).hom.toNatTrans.app x) ≫ eqToHom h₂
      rw [hf]
      exact sliceExtensionMap_naturality_inclFibre α h x
    obtain ⟨h₁,h₂,hh⟩ := hh
    rw [hh, isoP_hom, isoP_hom, eqToIso.hom, eqToIso.hom, eqToHom_map, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

variable {f g : StackOver.Hom (StackOver.ofSlice F.val F.property.1 F.property.2)
    (StackOver.ofSlice H.val H.property.1 H.property.2)}
  (θ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := (StackOver.ofSlice F.val F.property.1 F.property.2).X.toSchPseudofunctor)
    (G := (StackOver.ofSlice H.val H.property.1 H.property.2).X.toSchPseudofunctor))
    f.left g.left)

def sliceLeftIso (T : Scheme.{u}) : sliceLeftFun f T ≅ sliceLeftFun g T :=
  Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op T⟩)

lemma sliceLeftIso_pull {U V : Over S} (h : V ⟶ U) (a : (totalProj F.val).Fiber U.left) :
    (sliceLeftIso (F := F) (H := H) (f := f) (g := g) θ V.left).hom.app ((SliceExtension.pull h.left).obj a) ≫
        (sliceLeftNat g h a).hom =
      (sliceLeftNat f h a).hom ≫
        (SliceExtension.pull h.left).map ((sliceLeftIso (F := F) (H := H) (f := f) (g := g) θ U.left).hom.app a) :=
  by
    simp only [sliceLeftIso, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    exact congrArg (fun t => t.toNatTrans.app a) (θ.hom.as.naturality h.left.op.toLoc)

/-- An invertible modification between maps over the base induces one on their lifts. -/
def sliceMapOfStackOverHom_iso_of_iso :
    sliceMapOfStackOverHom (F := F) (H := H) f ≅
      sliceMapOfStackOverHom (F := F) (H := H) g := by
  refine sliceMapOfStackOverHom_isoOfComponents (F := F) (H := H) f
    (sliceMapOfStackOverHom (F := F) (H := H) g)
    (fun U x => (sliceLeftIso (F := F) (H := H) (f := f) (g := g) θ U.left).app ((inclFibre (F := F.val) U.left U.hom).obj x) ≪≫
      (eqToIso (sliceMapMkObj g U x)).symm) ?_ ?_
  · intro U x y φ
    change _ ≫ _ = _ ≫ (inclFibre (F := H.val) U.left U.hom).map (sliceMapMor g U φ)
    rw [map_sliceMapMor, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
      eqToIso.inv, eqToIso.inv]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.app_hom]
    rw [← Category.assoc, (sliceLeftIso (F := F) (H := H) (f := f) (g := g) θ U.left).hom.naturality, Category.assoc]
  · intro U V h x
    change _ ≫ _ ≫ _ = _ ≫ (inclFibre (F := H.val) V.left V.hom).map ((sliceMapNatIso g h).hom.toNatTrans.app x) ≫
      (isoP (F := H.val) h ((sliceMapFun g U).obj x)).hom
    rw [sliceMapNatIso_hom_toNatTrans_app, sliceMapNatApp_fac, Iso.trans_hom, Iso.trans_hom,
      Iso.symm_hom, Iso.symm_hom, eqToIso.inv, eqToIso.inv, Functor.map_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.app_hom]
    rw [← Category.assoc (sliceLeftNat f h _).hom, ← sliceLeftIso_pull θ h,
      ← Category.assoc, ← Category.assoc]
    erw [(sliceLeftIso (F := F) (H := H) (f := f) (g := g) θ V.left).hom.naturality (isoP (F := F.val) h x).hom]
    repeat rw [Category.assoc]
    rfl

end Isos


section Extend

variable {S : Scheme.{u}} {F H : FppfSliceStack S}

lemma sliceFibreFunctor_ext {T : Scheme.{u}}
    (K L : (totalProj F.val).Fiber T ⥤ (totalProj H.val).Fiber T)
    (h : ∀ g : T ⟶ S, (inclFibre (F := F.val) T g) ⋙ K = (inclFibre (F := F.val) T g) ⋙ L) :
    K = L := by
  have obj (a : (totalProj F.val).Fiber T) : K.obj a = L.obj a := by
    let g := SliceExtension.g a
    let x := sliceMapUnmk (U := Over.mk g) a rfl
    have hx : (inclFibre (F := F.val) T g).obj x = a := sliceMapMkUnmk (U := Over.mk g) a rfl
    exact (congrArg K.obj hx.symm).trans ((Functor.congr_obj (h g) x).trans (congrArg L.obj hx))
  refine CategoryTheory.Functor.ext obj ?_
  intro a b φ
  let g := SliceExtension.g a
  have hg : SliceExtension.g b = g := (SliceExtension.g_eq_of_hom φ).symm
  have images : ∃ x y, (inclFibre (F := F.val) T g).obj x = a ∧
      (inclFibre (F := F.val) T g).obj y = b :=
    ⟨sliceMapUnmk (U := Over.mk g) a rfl, sliceMapUnmk (U := Over.mk g) b hg,
      sliceMapMkUnmk (U := Over.mk g) a rfl, sliceMapMkUnmk (U := Over.mk g) b hg⟩
  generalize g = g' at images
  obtain ⟨x,y,hx,hy⟩ := images
  clear hg
  subst a
  subst b
  obtain ⟨u, rfl⟩ := (inclFibre (F := F.val) T g').map_surjective φ
  exact Functor.congr_hom (h g') u

variable (f : StackOver.Hom (StackOver.ofSlice F.val F.property.1 F.property.2)
    (StackOver.ofSlice H.val H.property.1 H.property.2))

lemma sliceMapExtension_app (T : Scheme.{u}) :
    ((sliceExtensionMap (sliceMapOfStackOverHom (F := F) (H := H) f)).app ⟨op T⟩).toFunctor =
      (f.left.app ⟨op T⟩).toFunctor := by
  apply sliceFibreFunctor_ext (F := F) (H := H)
  intro g
  rw [sliceMap_inclFibre_eq]
  refine CategoryTheory.Functor.ext (fun x => sliceMapMkObj f (Over.mk g) x) ?_
  intro x y φ
  exact map_sliceMapMor f (Over.mk g) φ

lemma sliceMapExtension_naturality {T T' : Scheme.{u}} (h : T' ⟶ T)
    (a : (totalProj F.val).Fiber T) :
    ∃ p q, ((sliceExtensionMap (sliceMapOfStackOverHom (F := F) (H := H) f)).naturality
      h.op.toLoc).hom.toNatTrans.app a =
      eqToHom p ≫ (f.left.naturality h.op.toLoc).hom.toNatTrans.app a ≫ eqToHom q := by
  obtain ⟨g,x,rfl⟩ : ∃ (g : T ⟶ S) (x : F.val.obj ⟨op (Over.mk g)⟩),
      (inclFibre (F := F.val) T g).obj x = a :=
    ⟨SliceExtension.g a, sliceMapUnmk (U := Over.mk (SliceExtension.g a)) a rfl,
      sliceMapMkUnmk (U := Over.mk (SliceExtension.g a)) a rfl⟩
  let k : Over.mk (h ≫ g) ⟶ Over.mk g := Over.homMk h rfl
  obtain ⟨p,q,hpq⟩ := sliceExtensionMap_naturality_inclFibre
    (sliceMapOfStackOverHom (F := F) (H := H) f) k x
  change _ = eqToHom p ≫ (inclFibre (F := H.val) T' (h ≫ g)).map
    ((sliceMapNatIso f k).hom.toNatTrans.app x) ≫ eqToHom q at hpq
  erw [sliceMapNatIso_hom_toNatTrans_app f k x, map_sliceMapNatApp f k x, sliceMapNatFibre_hom f k x,
    isoP_hom, isoP_inv, eqToHom_map, eqToHom_map] at hpq
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hpq
  exact ⟨_, _, hpq⟩

theorem ofSliceMap_sliceMapOfStackOverHom_iso :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (StackOver.ofSlice F.val F.property.1 F.property.2).X.toSchPseudofunctor)
      (G := (StackOver.ofSlice H.val H.property.1 H.property.2).X.toSchPseudofunctor))
      (StackOver.ofSliceMap F.property.1 H.property.1 F.property.2 H.property.2
        (sliceMapOfStackOverHom (F := F) (H := H) f)).left f.left) := by
  rw [StackOver.ofSliceMap_left]
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun a =>
    Cat.Hom.isoMk (eqToIso (sliceMapExtension_app (F := F) (H := H) f a.as.unop))) ?_⟩
  intro a b h
  apply Cat.Hom₂.ext
  ext x
  obtain ⟨p,q,hpq⟩ := sliceMapExtension_naturality (F := F) (H := H) f h.as.unop x
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.Hom.isoMk_hom,
    NatTrans.toCatHom₂_toNatTrans, eqToIso.hom, eqToHom_app, eqToHom_map]
  erw [hpq]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

end Extend

end HodgeAtoms.Stack
