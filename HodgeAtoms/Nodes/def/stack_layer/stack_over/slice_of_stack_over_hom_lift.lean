module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom_aux
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullId_hom_app
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe u

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}}
section SliceMap

variable {Fv Hv : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Fv.obj ⟨U⟩)}
  {hFS : Fv.IsStack (Scheme.fppfTopology.over S)}
  {hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Hv.obj ⟨U⟩)}
  {hHS : Hv.IsStack (Scheme.fppfTopology.over S)}

variable (f : StackOver.Hom (StackOver.ofSlice Fv hFG hFS) (StackOver.ofSlice Hv hHG hHS))

lemma sliceMapNatApp_fac {U V : Over S} (h : V ⟶ U) (x : Fv.obj ⟨op U⟩) :
    (inclFibre (F := Hv) V.left V.hom).map (sliceMapNatApp f h x).hom ≫
        (isoP (F := Hv) h ((sliceMapFun f U).obj x)).hom =
      eqToHom (sliceMapMkObj f V ((Fv.map h.op.toLoc).toFunctor.obj x)) ≫
        (sliceLeftFun f V.left).map (isoP (F := Fv) h x).hom ≫
        (sliceLeftNat f h ((inclFibre (F := Fv) U.left U.hom).obj x)).hom ≫
        (SliceExtension.pull (F := Hv) h.left).map (eqToHom (sliceMapMkObj f U x).symm) := by
  rw [map_sliceMapNatApp, sliceMapNatFibre_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma sliceMapUnitPaste {C : Type*} [Category* C]
    {A B D E F G H K : C} {n : A ⟶ B} {b : B ⟶ D} {p : B ⟶ E} {c : E ⟶ D}
    {e : A ⟶ F} {u : F ⟶ G} {l : G ⟶ H} {v : H ⟶ E}
    {d : H ⟶ K} {z : K ⟶ D} {k : G ⟶ K} {a : F ⟶ K}
    (h₀ : n ≫ p = e ≫ u ≫ l ≫ v) (h₁ : p ≫ c = b)
    (h₂ : v ≫ c = d ≫ z) (h₃ : l ≫ d = k) (h₄ : u ≫ k = a) :
    n ≫ b = e ≫ a ≫ z := by
  rw [← h₁, ← Category.assoc, h₀]
  simp only [Category.assoc]
  rw [h₂, ← Category.assoc l, h₃, ← Category.assoc u, h₄]

lemma sliceMapNatApp_unit (U : Over S) (x : Fv.obj ⟨op U⟩) :
    (sliceMapNatApp f (𝟙 U) x).hom ≫
        (Hv.mapId ⟨op U⟩).hom.toNatTrans.app ((sliceMapFun f U).obj x) =
      (sliceMapFun f U).map ((Fv.mapId ⟨op U⟩).hom.toNatTrans.app x) := by
  let I := inclFibre (F := Fv) U.left U.hom
  let J := inclFibre (F := Hv) U.left U.hom
  let G := sliceLeftFun f U.left
  have nat := (SliceExtension.pullId (F := Hv) U.left).hom.naturality
    (eqToHom (sliceMapMkObj f U x).symm)
  rw [SliceExtension.pullId_hom_app, SliceExtension.pullId_hom_app, Functor.id_map] at nat
  have src := G.congr_map (pullIdApp_mk_gen (F := Fv) U.hom x)
  rw [Functor.map_comp] at src
  apply J.map_injective
  rw [J.map_comp]
  refine Eq.trans ?_ (map_sliceMapMor f U ((Fv.mapId ⟨op U⟩).hom.toNatTrans.app x)).symm
  exact sliceMapUnitPaste (sliceMapNatApp_fac f (𝟙 U) x)
    (pullIdApp_mk_gen (F := Hv) U.hom ((sliceMapFun f U).obj x))
    nat (sliceLeftNat_id_coherence f (U := U) (I.obj x)) src

private lemma sliceLeftPaste {C : Type*} [Category* C]
    {G H I J K L M N O : C}
    {u : G ⟶ H} {l : H ⟶ I} {d : I ⟶ J} {k : H ⟶ K} {l' : K ⟶ L} {j : L ⟶ J}
    {a : G ⟶ M} {u₂ : M ⟶ N} {w : N ⟶ K} {l₂ : N ⟶ O} {u₁ : O ⟶ L}
    (h₃ : l ≫ d = k ≫ l' ≫ j) (h₄ : u ≫ k = a ≫ u₂ ≫ w)
    (h₅ : w ≫ l' = l₂ ≫ u₁) :
    u ≫ l ≫ d = a ≫ u₂ ≫ l₂ ≫ u₁ ≫ j := by
  rw [h₃, ← Category.assoc u, h₄]
  simp only [Category.assoc]
  rw [← Category.assoc w, h₅, Category.assoc]

lemma sliceLeftNat_comp_isoP {U V W : Over S} (h : V ⟶ U) (g : W ⟶ V)
    (x : Fv.obj ⟨op U⟩) :
    let I := inclFibre (F := Fv) U.left U.hom
    let G := sliceLeftFun f W.left
    let P := SliceExtension.pull (F := Hv) g.left
    let y := (Fv.map h.op.toLoc).toFunctor.obj x
    G.map (isoP (F := Fv) (g ≫ h) x).hom ≫
        (sliceLeftNat f (g ≫ h) (I.obj x)).hom ≫
        (SliceExtension.pullCompComponent (F := Hv) h.left g.left
          ((sliceLeftFun f U.left).obj (I.obj x))).hom =
      G.map ((inclFibre (F := Fv) W.left W.hom).map
        ((Fv.mapComp h.op.toLoc g.op.toLoc).hom.toNatTrans.app x)) ≫
      G.map (isoP (F := Fv) g y).hom ≫
      (sliceLeftNat f g ((inclFibre (F := Fv) V.left V.hom).obj y)).hom ≫
      P.map ((sliceLeftFun f V.left).map (isoP (F := Fv) h x).hom) ≫
      P.map (sliceLeftNat f h (I.obj x)).hom := by
  intro I G P y
  have src := G.congr_map (pullCompComponent_mk_gen (F := Fv) h g x)
  rw [G.map_comp, G.map_comp, G.map_comp] at src
  have hn := sliceLeftNat_naturality f g (isoP (F := Fv) h x).hom
  exact sliceLeftPaste (sliceLeftNat_comp_coherence f h g (I.obj x)) src hn

private lemma sliceRightPaste {C : Type*} [Category* C]
    {C₁ E F J L M N O P Q R : C}
    {s : C₁ ⟶ F} {t : F ⟶ E} {z : J ⟶ E} {j : L ⟶ J}
    {u₂ : M ⟶ N} {l₂ : N ⟶ O} {u₁ : O ⟶ L}
    {e₂ : P ⟶ M} {n₂ : P ⟶ Q} {p₂ : Q ⟶ R} {v₂ : O ⟶ R}
    {r : Q ⟶ C₁} {n₁ : R ⟶ F}
    (h₇ : n₂ ≫ p₂ = e₂ ≫ u₂ ≫ l₂ ≫ v₂)
    (h₈ : p₂ ≫ n₁ = r ≫ s) (h₉ : v₂ ≫ n₁ ≫ t = u₁ ≫ j ≫ z) :
    n₂ ≫ r ≫ s ≫ t = e₂ ≫ u₂ ≫ l₂ ≫ u₁ ≫ j ≫ z := by
  rw [← Category.assoc r, ← h₈, Category.assoc p₂, ← Category.assoc n₂, h₇]
  simp only [Category.assoc, h₉]

lemma sliceMapNatApp_comp_right {U V W : Over S} (h : V ⟶ U) (g : W ⟶ V)
    (x : Fv.obj ⟨op U⟩) :
    let y := (Fv.map h.op.toLoc).toFunctor.obj x
    let z := (sliceMapFun f U).obj x
    let J := inclFibre (F := Hv) W.left W.hom
    let P := SliceExtension.pull (F := Hv) g.left
    J.map (sliceMapNatApp f g y).hom ≫
        J.map ((Hv.map g.op.toLoc).toFunctor.map (sliceMapNatApp f h x).hom) ≫
        (isoP (F := Hv) g ((Hv.map h.op.toLoc).toFunctor.obj z)).hom ≫
        P.map (isoP (F := Hv) h z).hom =
      eqToHom (sliceMapMkObj f W ((Fv.map g.op.toLoc).toFunctor.obj y)) ≫
      (sliceLeftFun f W.left).map (isoP (F := Fv) g y).hom ≫
      (sliceLeftNat f g ((inclFibre (F := Fv) V.left V.hom).obj y)).hom ≫
      P.map ((sliceLeftFun f V.left).map (isoP (F := Fv) h x).hom) ≫
      P.map (sliceLeftNat f h ((inclFibre (F := Fv) U.left U.hom).obj x)).hom ≫
      P.map ((SliceExtension.pull h.left).map (eqToHom (sliceMapMkObj f U x).symm)) := by
  intro y z J P
  have last := congrArg (fun m => eqToHom (sliceMapMkObj f V y).symm ≫ m)
    (sliceMapNatApp_fac f h x)
  rw [← Category.assoc _ (eqToHom (sliceMapMkObj f V y)), eqToHom_symm_comp_self, Category.id_comp] at last
  have mapped := P.congr_map last
  rw [P.map_comp, P.map_comp, P.map_comp, P.map_comp] at mapped
  exact sliceRightPaste (sliceMapNatApp_fac f g y)
    (sliceMapIsoP_naturality_Hv (Hv := Hv) g (sliceMapNatApp f h x).hom) mapped

private lemma sliceMapCompPaste {C : Type*} [Category* C]
    {A B C₁ D E F G H I J L M N O P Q : C}
    {n : A ⟶ B} {b : B ⟶ C₁} {p : B ⟶ D} {c : D ⟶ E}
    {s : C₁ ⟶ F} {t : F ⟶ E} [Mono s] (ht : Mono t)
    {e : A ⟶ G} {u : G ⟶ H} {l : H ⟶ I} {v : I ⟶ D}
    {d : I ⟶ J} {z : J ⟶ E} {j : L ⟶ J}
    {a : G ⟶ M} {u₂ : M ⟶ N} {l₂ : N ⟶ O} {u₁ : O ⟶ L}
    {m : A ⟶ P} {e₂ : P ⟶ M} {n₂ : P ⟶ Q}
    {r : Q ⟶ C₁}
    (h₀ : n ≫ p = e ≫ u ≫ l ≫ v) (h₁ : p ≫ c = b ≫ s ≫ t)
    (h₂ : v ≫ c = d ≫ z) (h₃ : u ≫ l ≫ d = a ≫ u₂ ≫ l₂ ≫ u₁ ≫ j)
    (h₆ : m ≫ e₂ = e ≫ a) (h₇ : n₂ ≫ r ≫ s ≫ t = e₂ ≫ u₂ ≫ l₂ ≫ u₁ ≫ j ≫ z) :
    n ≫ b = m ≫ n₂ ≫ r := by
  apply (cancel_mono s).mp
  apply (cancel_mono t).mp
  simp only [Category.assoc]
  rw [← h₁, ← Category.assoc n, h₀, h₇, ← Category.assoc m, h₆]
  simp only [Category.assoc]
  rw [h₂, ← Category.assoc l, ← Category.assoc u, h₃]
  simp only [Category.assoc]

lemma sliceMapNatApp_comp {U V W : Over S} (h : V ⟶ U) (g : W ⟶ V) (x : Fv.obj ⟨op U⟩) :
    (sliceMapNatApp f (g ≫ h) x).hom ≫
        (Hv.mapComp h.op.toLoc g.op.toLoc).hom.toNatTrans.app ((sliceMapFun f U).obj x) =
      (sliceMapFun f W).map ((Fv.mapComp h.op.toLoc g.op.toLoc).hom.toNatTrans.app x) ≫
        (sliceMapNatApp f g ((Fv.map h.op.toLoc).toFunctor.obj x)).hom ≫
        (Hv.map g.op.toLoc).toFunctor.map (sliceMapNatApp f h x).hom := by
  let I := inclFibre (F := Fv) U.left U.hom
  let J := inclFibre (F := Hv) W.left W.hom
  let G := sliceLeftFun f W.left
  let P := SliceExtension.pull (F := Hv) g.left
  let y := (Fv.map h.op.toLoc).toFunctor.obj x
  let q := (Fv.mapComp h.op.toLoc g.op.toLoc).hom.toNatTrans.app x
  have nat := (SliceExtension.pullComp (F := Hv) h.left g.left).hom.naturality
    (eqToHom (sliceMapMkObj f U x).symm)
  rw [SliceExtension.pullComp_hom_app, SliceExtension.pullComp_hom_app, Functor.comp_map] at nat
  have mor : J.map ((sliceMapFun f W).map q) ≫ eqToHom (sliceMapMkObj f W
      ((Fv.map g.op.toLoc).toFunctor.obj y)) =
      eqToHom (sliceMapMkObj f W ((Fv.map (g ≫ h).op.toLoc).toFunctor.obj x)) ≫
        G.map ((inclFibre (F := Fv) W.left W.hom).map q) := by
    change J.map (sliceMapMor f W q) ≫ _ = _
    rw [map_sliceMapMor f W q]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl
  apply J.map_injective
  rw [J.map_comp, J.map_comp, J.map_comp]
  have ht : Mono (P.map (isoP (F := Hv) h ((sliceMapFun f U).obj x)).hom) :=
    inferInstanceAs (Mono (P.mapIso (isoP (F := Hv) h ((sliceMapFun f U).obj x))).hom)
  exact sliceMapCompPaste ht (sliceMapNatApp_fac f (g ≫ h) x)
    (pullCompComponent_mk_gen (F := Hv) h g ((sliceMapFun f U).obj x))
    nat (sliceLeftNat_comp_isoP f h g x) mor (sliceMapNatApp_comp_right f h g x)

noncomputable def sliceMapOfStackOverHomAux : Fv ⟶ Hv where
  app a := (sliceMapFun f a.as.unop).toCatHom
  naturality {a b} (q : a ⟶ b) := by
    exact sliceMapNatIso f q.as.unop
  naturality_naturality {a b f g} η := by
    obtain rfl : f = g := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    simp only [PrelaxFunctor.map₂_id]
    ext x
    simp
  naturality_id a := by
    apply Cat.Hom₂.ext
    ext x
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app,
      eqToHom_refl, Category.comp_id, sliceMapNatIso_hom_toNatTrans_app]
    exact sliceMapNatApp_unit f a.as.unop x
  naturality_comp p q := by
    apply Cat.Hom₂.ext
    ext x
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app,
      eqToHom_refl, Category.comp_id, Category.id_comp, sliceMapNatIso_hom_toNatTrans_app]
    exact sliceMapNatApp_comp f p.as.unop q.as.unop x
end SliceMap

noncomputable def sliceMapOfStackOverHom {F H : FppfSliceStack S}
    (f : StackOver.Hom (StackOver.ofSlice F.val F.property.1 F.property.2)
      (StackOver.ofSlice H.val H.property.1 H.property.2)) :
    F.val ⟶ H.val :=
  sliceMapOfStackOverHomAux f

theorem sliceMapOfStackOverHom_isEquivalence {F H : FppfSliceStack S}
    (f : StackOver.Hom (StackOver.ofSlice F.val F.property.1 F.property.2)
      (StackOver.ofSlice H.val H.property.1 H.property.2))
    (hf : ∀ U : Scheme.{u}ᵒᵖ, (f.left.app ⟨U⟩).toFunctor.IsEquivalence) :
    ∀ U : (Over S)ᵒᵖ, ((sliceMapOfStackOverHom f).app ⟨U⟩).toFunctor.IsEquivalence := by
  intro U
  let V : Over S := U.unop
  let T := V.left
  let g := V.hom
  let I := inclFibre (F := F.val) T g
  let J := inclFibre (F := H.val) T g
  let G := sliceLeftFun f T
  change (sliceMapFun f V).IsEquivalence
  have he : G.IsEquivalence := by
    unfold G
    rw [sliceLeftFun_apply]
    exact hf (op T)
  let : G.Faithful := he.faithful
  let : G.Full := he.full
  let : G.EssSurj := he.essSurj
  let : I.Faithful := inferInstance
  let : I.Full := inferInstance
  let : J.Faithful := inferInstance
  let : J.Full := inferInstance
  have hmap : ∀ {x y : F.val.obj ⟨op V⟩} (φ : x ⟶ y),
      J.map ((sliceMapFun f V).map φ) =
        eqToHom (sliceMapMkObj f V x) ≫ G.map (I.map φ) ≫
          eqToHom (sliceMapMkObj f V y).symm := by
    intro x y φ
    change J.map (sliceMapMor f V φ) = _
    exact map_sliceMapMor f V φ
  have cancelL : ∀ {a b c : (totalProj H.val).Fiber T} (h : a = b) (u : b ⟶ c),
      eqToHom h.symm ≫ eqToHom h ≫ u = u := by
    intro a b c h u
    rw [← Category.assoc, eqToHom_symm_comp_self h, Category.id_comp]
  have cancelR : ∀ {a b c : (totalProj H.val).Fiber T} (h : a = b) (u : c ⟶ b),
      u ≫ eqToHom h.symm ≫ eqToHom h = u := by
    intro a b c h u
    rw [show eqToHom h.symm ≫ eqToHom h = 𝟙 b from eqToHom_symm_comp_self h, Category.comp_id]
  have cancelLh : ∀ {a b c : (totalProj H.val).Fiber T} (h : a = b) (u : a ⟶ c),
      eqToHom h ≫ eqToHom h.symm ≫ u = u := by
    intro a b c h u
    rw [← Category.assoc, eqToHom_comp_symm_self h, Category.id_comp]
  have cancelRh : ∀ {a b c : (totalProj H.val).Fiber T} (h : a = b) (u : c ⟶ a),
      u ≫ eqToHom h ≫ eqToHom h.symm = u := by
    intro a b c h u
    rw [show eqToHom h ≫ eqToHom h.symm = 𝟙 a from eqToHom_comp_symm_self h, Category.comp_id]
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro x y p q hpq
    apply I.map_injective
    apply G.map_injective
    have hp := hmap p
    have hq := hmap q
    have hJeq : J.map ((sliceMapFun f V).map p) = J.map ((sliceMapFun f V).map q) := by
      rw [hpq]
    rw [hp, hq] at hJeq
    have hcomp := congrArg (fun m =>
      eqToHom (sliceMapMkObj f V x).symm ≫ m ≫ eqToHom (sliceMapMkObj f V y)) hJeq
    simp only [Category.assoc] at hcomp
    rw [cancelL (sliceMapMkObj f V x)] at hcomp
    rw [cancelL (sliceMapMkObj f V x)] at hcomp
    rw [cancelR (sliceMapMkObj f V y)] at hcomp
    rw [cancelR (sliceMapMkObj f V y)] at hcomp
    exact hcomp
  · intro x y p
    let q : G.obj (I.obj x) ⟶ G.obj (I.obj y) :=
      eqToHom (sliceMapMkObj f V x).symm ≫ J.map p ≫ eqToHom (sliceMapMkObj f V y)
    obtain ⟨r, hr⟩ := G.map_surjective q
    obtain ⟨φ, hφ⟩ := I.map_surjective r
    refine ⟨φ, ?_⟩
    apply J.map_injective
    rw [hmap φ, hφ, hr]
    change eqToHom (sliceMapMkObj f V x) ≫
      (eqToHom (sliceMapMkObj f V x).symm ≫ J.map p ≫
        eqToHom (sliceMapMkObj f V y)) ≫
      eqToHom (sliceMapMkObj f V y).symm = J.map p
    simp only [Category.assoc]
    rw [cancelLh (sliceMapMkObj f V x)]
    rw [cancelRh (sliceMapMkObj f V y)]
  · intro y
    let a : (totalProj F.val).Fiber T := G.objPreimage (J.obj y)
    let e : G.obj a ≅ J.obj y := G.objObjPreimageIso (J.obj y)
    have hg1 : SliceExtension.g (G.obj a) = SliceExtension.g a := by
      exact sliceMapStr_g f T a
    have hg2 : SliceExtension.g (J.obj y) = V.hom := SliceExtension.mk_g V.hom y
    have hgiso : SliceExtension.g (G.obj a) = SliceExtension.g (J.obj y) :=
      SliceExtension.g_eq_of_hom e.hom
    have hga : SliceExtension.g a = V.hom := hg1.symm.trans (hgiso.trans hg2)
    let x : F.val.obj ⟨op V⟩ := sliceMapUnmk (Hv := F.val) (U := V) a hga
    have hIeq : I.obj x = a := by
      change SliceExtension.mk V.hom x = a
      exact sliceMapMkUnmk a hga
    refine ⟨x, ⟨J.preimageIso (eqToIso (sliceMapMkObj f V x) ≪≫
      G.mapIso (eqToIso hIeq) ≪≫ e)⟩⟩

end HodgeAtoms.Stack
