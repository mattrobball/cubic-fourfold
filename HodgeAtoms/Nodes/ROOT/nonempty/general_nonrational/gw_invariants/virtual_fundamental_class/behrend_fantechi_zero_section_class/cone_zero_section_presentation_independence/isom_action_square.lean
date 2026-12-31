module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsBigFppfRepresentable
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.isom_pointwise_comp

public section

open CategoryTheory Limits Opposite AlgebraicGeometry Bicategory Pseudofunctor HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open HodgeAtoms.Stack.StacksBridge

attribute [local instance] CategoryTheory.uliftCategory

/-- Pulling back `pullHom α` along maps with prescribed endpoints depends on the
chosen endpoints only by the equality casts. -/
theorem pullHom_cast {X : TauCeti.AlgebraicGeometry.SchPseudofunctor.{0}}
    {C1 H : Scheme.{0}} {ξ : X.obj (.mk (op C1))} {pr act : H ⟶ C1}
    (α : (X.map pr.op.toLoc).toFunctor.obj ξ ⟶ (X.map act.op.toLoc).toFunctor.obj ξ)
    {V : Scheme.{0}} {g : V ⟶ H} {x x' y y' : V ⟶ C1} (hx : x = x') (hy : y = y')
    (h1 : g ≫ pr = x) (h2 : g ≫ act = y) (h1' : g ≫ pr = x') (h2' : g ≫ act = y') :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom α g x y h1 h2 =
      eqToHom (congrArg (fun q => (X.map q.op.toLoc).toFunctor.obj ξ) hx) ≫
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom α g x' y' h1' h2' ≫
        eqToHom (congrArg (fun q => (X.map q.op.toLoc).toFunctor.obj ξ) hy).symm := by
  cases hx
  cases hy
  simp

/-- The comparison isomorphism of a strong transformation at a composite map
`φ ≫ x` is the composite of the comparisons at `φ` and at `x`, up to the
composition isomorphism of the pseudofunctor. -/
theorem appCompIso_comp_id_hom {X : TauCeti.AlgebraicGeometry.SchPseudofunctor.{0}}
    {C1 : Scheme.{0}} (t : (schemeStack C1).toSchPseudofunctor.StrongTrans X)
    {V V' : Scheme.{0}} (φ : V' ⟶ V) (x : V ⟶ C1) :
    (appCompIso t φ x).hom ≫
        (X.map φ.op.toLoc).toFunctor.map (appCompIso t x (𝟙 C1)).hom ≫
        (X.mapComp' x.op.toLoc φ.op.toLoc (φ ≫ x).op.toLoc (by rfl)).inv.toNatTrans.app
          ((t.app (.mk (op C1))).toFunctor.obj (mapObj (𝟙 C1))) =
      eqToHom (congrArg ((t.app (.mk (op V'))).toFunctor.obj)
          (congrArg mapObj (Category.comp_id (φ ≫ x)).symm)) ≫
        (appCompIso t (φ ≫ x) (𝟙 C1)).hom := by
  have happ := congrArg (fun η => η.toNatTrans.app (mapObj (𝟙 C1)))
    (t.naturality_comp x.op.toLoc φ.op.toLoc)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans, Functor.associator_hom_app,
    Functor.associator_inv_app] at happ
  simp only [appCompIso_hom]
  show (eqToHom (congrArg ((t.app (.mk (op V'))).toFunctor.obj)
        (schemeStack_map_toLoc_mapObj φ.op x)).symm ≫
        (t.naturality φ.op.toLoc).hom.toNatTrans.app (mapObj x)) ≫
      (X.map φ.op.toLoc).toFunctor.map
        (eqToHom (congrArg ((t.app (.mk (op V))).toFunctor.obj)
          (schemeStack_map_toLoc_mapObj x.op (𝟙 C1))).symm ≫
          (t.naturality x.op.toLoc).hom.toNatTrans.app (mapObj (𝟙 C1))) ≫
      (X.mapComp' x.op.toLoc φ.op.toLoc (x.op.toLoc ≫ φ.op.toLoc) (by rfl)).inv.toNatTrans.app
        ((t.app (.mk (op C1))).toFunctor.obj (mapObj (𝟙 C1))) =
    eqToHom (congrArg ((t.app (.mk (op V'))).toFunctor.obj)
        (congrArg mapObj (Category.comp_id (φ ≫ x)).symm)) ≫
      eqToHom (congrArg ((t.app (.mk (op V'))).toFunctor.obj)
        (schemeStack_map_toLoc_mapObj (φ ≫ x).op (𝟙 C1))).symm ≫
        (t.naturality (x.op.toLoc ≫ φ.op.toLoc)).hom.toNatTrans.app (mapObj (𝟙 C1))
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  simp only [Category.assoc]
  apply (cancel_mono ((X.mapComp x.op.toLoc φ.op.toLoc).hom.toNatTrans.app
    ((t.app (.mk (op C1))).toFunctor.obj (mapObj (𝟙 C1))))).mp
  simp only [Category.assoc, ← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app]
  rw [Category.assoc
    (eqToHom (congrArg ((t.app (.mk (op V'))).toFunctor.obj)
      (schemeStack_map_toLoc_mapObj (φ ≫ x).op (𝟙 C1))).symm)
    ((t.naturality (x.op.toLoc ≫ φ.op.toLoc)).hom.toNatTrans.app (mapObj (𝟙 C1)))
    ((X.mapComp x.op.toLoc φ.op.toLoc).hom.toNatTrans.app
      ((t.app (.mk (op C1))).toFunctor.obj (mapObj (𝟙 C1))))]
  erw [happ]
  simp [Functor.map_comp]
  have hmap : ∀ {A B : (schemeStack C1).toSchPseudofunctor.obj (.mk (op V'))} (h : A = B)
      (f : A ⟶ B), (t.app (.mk (op V'))).toFunctor.map f =
        eqToHom (congrArg ((t.app (.mk (op V'))).toFunctor.obj) h) := by
    intro A B h f
    cases h
    simp only [eqToHom_refl, ← CategoryTheory.Functor.map_id]
    congr 1
  have hprefix : eqToHom (congrArg ((t.app (.mk (op V'))).toFunctor.obj)
        (congrArg mapObj (Category.comp_id (φ ≫ x)).symm)) ≫
      eqToHom (congrArg ((t.app (.mk (op V'))).toFunctor.obj)
        (schemeStack_map_toLoc_mapObj (φ ≫ x).op (𝟙 C1))).symm ≫
      (t.app (.mk (op V'))).toFunctor.map
        (((schemeStack C1).toSchPseudofunctor.mapComp x.op.toLoc
          φ.op.toLoc).hom.toNatTrans.app (mapObj (𝟙 C1))) =
    eqToHom ((congrArg ((t.app (.mk (op V'))).toFunctor.obj)
        (schemeStack_map_toLoc_mapObj φ.op x)).symm.trans
      (congrArg ((((schemeStack C1).toSchPseudofunctor.map φ.op.toLoc ≫
            (t.app (.mk (op V')))).toFunctor).obj)
          ((congrArg mapObj (Category.comp_id x).symm).trans
            (schemeStack_map_toLoc_mapObj x.op (𝟙 C1)).symm))) := by
    erw [hmap ((schemeStack_map_toLoc_mapObj (x.op ≫ φ.op) (𝟙 C1)).trans
      ((congrArg mapObj (Category.assoc φ x (𝟙 C1))).trans
        (schemeStack_map_map_comp_toLoc_mapObj x.op φ.op (𝟙 C1)).symm))]
    simp only [eqToHom_trans]
  have hnat' : (t.naturality φ.op.toLoc).hom.toNatTrans.app (mapObj x) ≫
        eqToHom (congrArg ((X.map φ.op.toLoc).toFunctor.obj)
          ((congrArg ((t.app (.mk (op V))).toFunctor.obj)
            (schemeStack_map_toLoc_mapObj x.op (𝟙 C1))).symm)) =
      eqToHom (congrArg ((((schemeStack C1).toSchPseudofunctor.map φ.op.toLoc ≫
            (t.app (.mk (op V')))).toFunctor).obj)
          ((congrArg mapObj (Category.comp_id x).symm).trans
            (schemeStack_map_toLoc_mapObj x.op (𝟙 C1)).symm)) ≫
        (t.naturality φ.op.toLoc).hom.toNatTrans.app
          (((schemeStack C1).toSchPseudofunctor.map x.op.toLoc).toFunctor.obj
            (mapObj (𝟙 C1))) :=
    eqToHom_naturality _ ((congrArg mapObj (Category.comp_id x).symm).trans
      (schemeStack_map_toLoc_mapObj x.op (𝟙 C1)).symm)
  calc eqToHom (congrArg ((t.app (.mk (op V'))).toFunctor.obj)
          (schemeStack_map_toLoc_mapObj φ.op x)).symm ≫
        (t.naturality φ.op.toLoc).hom.toNatTrans.app (mapObj x) ≫
        (X.map φ.op.toLoc).toFunctor.map
          (eqToHom (congrArg ((t.app (.mk (op V))).toFunctor.obj)
            (schemeStack_map_toLoc_mapObj x.op (𝟙 C1))).symm) ≫
        (X.map φ.op.toLoc).toFunctor.map
          ((t.naturality x.op.toLoc).hom.toNatTrans.app (mapObj (𝟙 C1)))
      = eqToHom (congrArg ((t.app (.mk (op V'))).toFunctor.obj)
            (schemeStack_map_toLoc_mapObj φ.op x)).symm ≫
          ((t.naturality φ.op.toLoc).hom.toNatTrans.app (mapObj x) ≫
            eqToHom (congrArg ((X.map φ.op.toLoc).toFunctor.obj)
              ((congrArg ((t.app (.mk (op V))).toFunctor.obj)
                (schemeStack_map_toLoc_mapObj x.op (𝟙 C1))).symm))) ≫
          (X.map φ.op.toLoc).toFunctor.map
            ((t.naturality x.op.toLoc).hom.toNatTrans.app (mapObj (𝟙 C1))) := by
        erw [eqToHom_map]
        simp only [Category.assoc]
    _ = eqToHom (congrArg ((t.app (.mk (op V'))).toFunctor.obj)
            (schemeStack_map_toLoc_mapObj φ.op x)).symm ≫
          (eqToHom (congrArg ((((schemeStack C1).toSchPseudofunctor.map φ.op.toLoc ≫
                (t.app (.mk (op V')))).toFunctor).obj)
              ((congrArg mapObj (Category.comp_id x).symm).trans
                (schemeStack_map_toLoc_mapObj x.op (𝟙 C1)).symm)) ≫
            (t.naturality φ.op.toLoc).hom.toNatTrans.app
              (((schemeStack C1).toSchPseudofunctor.map x.op.toLoc).toFunctor.obj
                (mapObj (𝟙 C1)))) ≫
          (X.map φ.op.toLoc).toFunctor.map
            ((t.naturality x.op.toLoc).hom.toNatTrans.app (mapObj (𝟙 C1))) := by
        rw [hnat']
    _ = eqToHom (congrArg ((t.app (.mk (op V'))).toFunctor.obj)
            (congrArg mapObj (Category.comp_id (φ ≫ x)).symm)) ≫
          eqToHom (congrArg ((t.app (.mk (op V'))).toFunctor.obj)
            (schemeStack_map_toLoc_mapObj (φ ≫ x).op (𝟙 C1))).symm ≫
          (t.app (.mk (op V'))).toFunctor.map
            (((schemeStack C1).toSchPseudofunctor.mapComp x.op.toLoc
              φ.op.toLoc).hom.toNatTrans.app (mapObj (𝟙 C1))) ≫
          (t.naturality φ.op.toLoc).hom.toNatTrans.app
            (((schemeStack C1).toSchPseudofunctor.map x.op.toLoc).toFunctor.obj
              (mapObj (𝟙 C1))) ≫
          (X.map φ.op.toLoc).toFunctor.map
            ((t.naturality x.op.toLoc).hom.toNatTrans.app (mapObj (𝟙 C1))) := by
        simp only [← Category.assoc, eqToHom_trans]
        rw [← hprefix]
        simp only [← Category.assoc, eqToHom_trans]

variable {X : TauCeti.AlgebraicGeometry.SchPseudofunctor.{0}} {C1 H Q W B2 : Scheme.{0}}
  {ξ : X.obj (.mk (op C1))} {pr act : H ⟶ C1} {xa xb : W ⟶ C1} {e : W ⟶ Q} {p1 p2 : C1 ⟶ B2}
  (aa bb : (schemeStack Q).toSchPseudofunctor.StrongTrans X)
  (txa : (schemeStack C1).toSchPseudofunctor.StrongTrans X)
  (hξ : (txa.app (.mk (op C1))).toFunctor.obj (mapObj (𝟙 C1)) = ξ)
  (α : (X.map pr.op.toLoc).toFunctor.obj ξ ⟶ (X.map act.op.toLoc).toFunctor.obj ξ) [IsIso α]
  (hbij : ∀ (T : Scheme.{0}) (x y : T ⟶ C1),
    Function.Bijective (fun g : {g : T ⟶ H // g ≫ pr = x ∧ g ≫ act = y} =>
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom α g.1 x y g.2.1 g.2.2))
  (ia : (aa.app (.mk (op W))).toFunctor.obj (mapObj e) ≅
    (txa.app (.mk (op W))).toFunctor.obj (mapObj xa))
  (ib : (bb.app (.mk (op W))).toFunctor.obj (mapObj e) ≅
    (txa.app (.mk (op W))).toFunctor.obj (mapObj xb))

/-- The fibre identification for `txa` at a point `x : V ⟶ C1`, through the
comparison isomorphism at `x` and the identification at the identity. -/
noncomputable def htIso {V : Scheme.{0}} (x : V ⟶ C1) :
    (txa.app (.mk (op V))).toFunctor.obj (mapObj x) ≅
      (X.map x.op.toLoc).toFunctor.obj ξ :=
  eqToIso (congrArg ((txa.app (.mk (op V))).toFunctor.obj)
      (congrArg mapObj (Category.comp_id x).symm)) ≪≫
    appCompIso txa x (𝟙 C1) ≪≫
    eqToIso (congrArg ((X.map x.op.toLoc).toFunctor.obj) hξ)

/-- The fibre identification is compatible with restriction: it is the
comparison isomorphism at the composite, by `appCompIso_comp_id_hom`. -/
theorem htIso_coherence {V V' : Scheme.{0}} (φ : V' ⟶ V) (x : V ⟶ C1) :
    htIso txa hξ (φ ≫ x) =
      appCompIso txa φ x ≪≫ (X.map φ.op.toLoc).toFunctor.mapIso (htIso txa hξ x) ≪≫
        asIso ((X.mapComp' x.op.toLoc φ.op.toLoc (φ ≫ x).op.toLoc (by rfl)).inv.toNatTrans.app
          ξ) := by
  apply Iso.ext
  have hnat := (X.mapComp' x.op.toLoc φ.op.toLoc (φ ≫ x).op.toLoc (by rfl)).inv.toNatTrans.naturality
    (eqToHom hξ)
  simp only [Cat.Hom.comp_toFunctor, Functor.comp_map, eqToHom_map] at hnat
  have hcomp := appCompIso_comp_id_hom txa φ x
  have hc1 : eqToHom (congrArg ((X.map φ.op.toLoc).toFunctor.obj)
        (congrArg ((txa.app (.mk (op V))).toFunctor.obj)
          (congrArg mapObj (Category.comp_id x).symm))) = 𝟙 _ :=
    eqToHom_refl _ _
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, CategoryTheory.asIso_hom,
    Functor.mapIso_hom, htIso, Functor.map_comp, eqToHom_map, Category.assoc]
  rw [hnat, hc1]
  erw (occs := [2]) [Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ eqToHom (congrArg ((X.map (φ ≫ x).op.toLoc).toFunctor.obj) hξ)) hcomp).symm.trans
      ((Category.assoc _ _ _).trans
        (congrArg ((appCompIso txa φ x).hom ≫ ·) (Category.assoc _ _ _))))

/-- The fibre identification at equal points differs by the equality casts. -/
theorem htIso_cast {V : Scheme.{0}} {x x' : V ⟶ C1} (hx : x = x') :
    htIso txa hξ x' =
      eqToIso (congrArg ((txa.app (.mk (op V))).toFunctor.obj) (congrArg mapObj hx.symm)) ≪≫
        htIso txa hξ x ≪≫
        eqToIso (congrArg (fun q => (X.map q.op.toLoc).toFunctor.obj ξ) hx) := by
  cases hx
  simp [htIso]

/-- The arrow of the action groupoid at a point, transported to the fibres of
`txa` by the fibre identifications. -/
noncomputable def pullHomT {V : Scheme.{0}} (g : V ⟶ H) (x y : V ⟶ C1)
    (h1 : g ≫ pr = x) (h2 : g ≫ act = y) :
    (txa.app (.mk (op V))).toFunctor.obj (mapObj x) ≅
      (txa.app (.mk (op V))).toFunctor.obj (mapObj y) :=
  htIso txa hξ x ≪≫ asIso (Pseudofunctor.LocallyDiscreteOpToCat.pullHom α g x y h1 h2) ≪≫
    (htIso txa hξ y).symm

/-- The transported arrow at equal endpoints differs by the equality casts. -/
theorem pullHomT_cast {V : Scheme.{0}} {g : V ⟶ H} {x x' y y' : V ⟶ C1} (hx : x = x')
    (hy : y = y') (h1 : g ≫ pr = x) (h2 : g ≫ act = y) (h1' : g ≫ pr = x')
    (h2' : g ≫ act = y') :
    pullHomT txa hξ α g x y h1 h2 =
      eqToIso (congrArg ((txa.app (.mk (op V))).toFunctor.obj) (congrArg mapObj hx)) ≪≫
        pullHomT txa hξ α g x' y' h1' h2' ≪≫
        (eqToIso (congrArg ((txa.app (.mk (op V))).toFunctor.obj) (congrArg mapObj hy))).symm := by
  cases hx
  cases hy
  simp [pullHomT]

/-- Restricting the transported arrow along `φ` is the transported arrow of the
restricted point, by pullback of `pullHom` and coherence of `htIso`. -/
theorem transpIso_pullHomT {V V' : Scheme.{0}} (φ : V' ⟶ V) (g : V ⟶ H) (x y : V ⟶ C1)
    (h1 : g ≫ pr = x) (h2 : g ≫ act = y) :
    transpIso (α := txa) (β := txa) φ (pullHomT txa hξ α g x y h1 h2) =
      pullHomT txa hξ α (φ ≫ g) (φ ≫ x) (φ ≫ y)
        (by rw [Category.assoc, h1]) (by rw [Category.assoc, h2]) := by
  apply Iso.ext
  have hcx := congrArg Iso.hom (htIso_coherence txa hξ φ x)
  have hcy := congrArg Iso.inv (htIso_coherence txa hξ φ y)
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, CategoryTheory.asIso_hom,
    CategoryTheory.asIso_inv, Functor.mapIso_hom, Functor.mapIso_inv] at hcx hcy
  simp only [transpIso_hom, pullHomT, Iso.trans_hom, Iso.symm_hom, CategoryTheory.asIso_hom,
    Functor.map_comp]
  have hinv : ∀ (I : (X.map (φ ≫ y).op.toLoc) ≅ (X.map y.op.toLoc ≫ X.map φ.op.toLoc))
      (ξ' : X.obj (.mk (op C1))), inv (I.inv.toNatTrans.app ξ') = I.hom.toNatTrans.app ξ' := by
    intro I ξ'
    apply IsIso.inv_eq_of_hom_inv_id
    rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
    rfl
  rw [Pseudofunctor.LocallyDiscreteOpToCat.map_eq_pullHom _ φ (φ ≫ x) (φ ≫ y) rfl rfl,
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom, hcx, hcy, hinv]
  simp only [Category.assoc]
  try congr 2

/-- Restriction of `ia` along a point of `W`. -/
noncomputable def restrictIa {V : Scheme.{0}} (f : V ⟶ W) :
    (aa.app (.mk (op V))).toFunctor.obj (mapObj (f ≫ e)) ≅
      (txa.app (.mk (op V))).toFunctor.obj (mapObj (f ≫ xa)) :=
  transpIso (α := aa) (β := txa) f ia

/-- Restriction of `ib` along a point of `W`. -/
noncomputable def restrictIb {V : Scheme.{0}} (f : V ⟶ W) :
    (bb.app (.mk (op V))).toFunctor.obj (mapObj (f ≫ e)) ≅
      (txa.app (.mk (op V))).toFunctor.obj (mapObj (f ≫ xb)) :=
  transpIso (α := bb) (β := txa) f ib

/-- Restriction of `ia` at equal points differs by the equality casts. -/
theorem restrictIa_cast {V : Scheme.{0}} {f f' : V ⟶ W} (hf : f = f') :
    restrictIa aa txa ia f' =
      (eqToIso (congrArg (fun q => (aa.app (.mk (op V))).toFunctor.obj (mapObj q))
          (congrArg (· ≫ e) hf))).symm ≪≫ restrictIa aa txa ia f ≪≫
        eqToIso (congrArg (fun q => (txa.app (.mk (op V))).toFunctor.obj (mapObj q))
          (congrArg (· ≫ xa) hf)) := by
  cases hf
  simp [restrictIa]

variable (hW : xa ≫ p1 = xb ≫ p2) (hH : pr ≫ p1 = act ≫ p2)

/-- Restricting the composite isomorphism over the pullback square along `φ`
disperses into the restrictions of its three factors. -/
theorem transpIso_isoZ {V : Scheme.{0}} (φ : V ⟶ pullback (pullback.lift xa xb hW)
      (pullback.lift pr act hH))
    (h1Z : pullback.snd (pullback.lift xa xb hW) (pullback.lift pr act hH) ≫ pr =
      pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH) ≫ xa)
    (h2Z : pullback.snd (pullback.lift xa xb hW) (pullback.lift pr act hH) ≫ act =
      pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH) ≫ xb) :
    transpIso (α := aa) (β := bb) φ
        (restrictIa aa txa ia (pullback.fst (pullback.lift xa xb hW)
            (pullback.lift pr act hH)) ≪≫
          pullHomT txa hξ α (pullback.snd (pullback.lift xa xb hW)
              (pullback.lift pr act hH))
            (pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH) ≫ xa)
            (pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH) ≫ xb) h1Z h2Z ≪≫
          (restrictIa bb txa ib (pullback.fst (pullback.lift xa xb hW)
            (pullback.lift pr act hH))).symm) =
      (eqToIso (congrArg (fun q => (aa.app (.mk (op V))).toFunctor.obj (mapObj q))
          (Category.assoc φ (pullback.fst (pullback.lift xa xb hW)
            (pullback.lift pr act hH)) e))).symm ≪≫
        restrictIa aa txa ia (φ ≫ pullback.fst (pullback.lift xa xb hW)
          (pullback.lift pr act hH)) ≪≫
        pullHomT txa hξ α (φ ≫ pullback.snd (pullback.lift xa xb hW)
            (pullback.lift pr act hH))
          ((φ ≫ pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH)) ≫ xa)
          ((φ ≫ pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH)) ≫ xb)
          (by rw [Category.assoc, h1Z, ← Category.assoc])
          (by rw [Category.assoc, h2Z, ← Category.assoc]) ≪≫
        (restrictIa bb txa ib (φ ≫ pullback.fst (pullback.lift xa xb hW)
          (pullback.lift pr act hH))).symm ≪≫
        eqToIso (congrArg (fun q => (bb.app (.mk (op V))).toFunctor.obj (mapObj q))
          (Category.assoc φ (pullback.fst (pullback.lift xa xb hW)
            (pullback.lift pr act hH)) e)) := by
  apply Iso.ext
  have hc1 : (transpIso (α := aa) (β := txa) φ
        (transpIso (α := aa) (β := txa)
          (pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH)) ia)).hom =
      eqToHom (congrArg (fun q => (aa.app (.mk (op V))).toFunctor.obj (mapObj q))
          (Category.assoc φ (pullback.fst (pullback.lift xa xb hW)
            (pullback.lift pr act hH)) e)).symm ≫
        (transpIso (α := aa) (β := txa)
          (φ ≫ pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH)) ia).hom ≫
        eqToHom (congrArg (fun q => (txa.app (.mk (op V))).toFunctor.obj (mapObj q))
          (Category.assoc φ (pullback.fst (pullback.lift xa xb hW)
            (pullback.lift pr act hH)) xa)) :=
    congrArg Iso.hom (transpIso_comp_iso (pullback.fst (pullback.lift xa xb hW)
      (pullback.lift pr act hH)).op φ.op ia)
  have hc2 : (transpIso (α := txa) (β := txa) φ
        (pullHomT txa hξ α (pullback.snd (pullback.lift xa xb hW)
            (pullback.lift pr act hH))
          (pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH) ≫ xa)
          (pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH) ≫ xb)
          h1Z h2Z)).hom =
      eqToHom (congrArg (fun q => (txa.app (.mk (op V))).toFunctor.obj (mapObj q))
          (Category.assoc φ (pullback.fst (pullback.lift xa xb hW)
            (pullback.lift pr act hH)) xa).symm) ≫
        (pullHomT txa hξ α (φ ≫ pullback.snd (pullback.lift xa xb hW)
            (pullback.lift pr act hH))
          ((φ ≫ pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH)) ≫ xa)
          ((φ ≫ pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH)) ≫ xb)
          (by rw [Category.assoc, h1Z, ← Category.assoc])
          (by rw [Category.assoc, h2Z, ← Category.assoc])).hom ≫
        eqToHom (congrArg (fun q => (txa.app (.mk (op V))).toFunctor.obj (mapObj q))
          (Category.assoc φ (pullback.fst (pullback.lift xa xb hW)
            (pullback.lift pr act hH)) xb)) := by
    rw [transpIso_pullHomT txa hξ α φ _ _ _ h1Z h2Z,
      pullHomT_cast txa hξ α (Category.assoc φ (pullback.fst (pullback.lift xa xb hW)
            (pullback.lift pr act hH)) xa).symm
          (Category.assoc φ (pullback.fst (pullback.lift xa xb hW)
            (pullback.lift pr act hH)) xb).symm
          (by rw [Category.assoc, h1Z]) (by rw [Category.assoc, h2Z])
          (by rw [Category.assoc, h1Z, ← Category.assoc])
          (by rw [Category.assoc, h2Z, ← Category.assoc])]
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv]
  have hc3 : (transpIso (α := txa) (β := bb) φ
        ((transpIso (α := bb) (β := txa)
          (pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH)) ib).symm)).hom =
      eqToHom (congrArg (fun q => (txa.app (.mk (op V))).toFunctor.obj (mapObj q))
          (Category.assoc φ (pullback.fst (pullback.lift xa xb hW)
            (pullback.lift pr act hH)) xb)).symm ≫
        (transpIso (α := bb) (β := txa)
          (φ ≫ pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH)) ib).inv ≫
        eqToHom (congrArg (fun q => (bb.app (.mk (op V))).toFunctor.obj (mapObj q))
          (Category.assoc φ (pullback.fst (pullback.lift xa xb hW)
            (pullback.lift pr act hH)) e)) := by
    rw [transpIso_symmIso]
    simp only [Iso.symm_hom]
    erw [transpIso_comp_iso (pullback.fst (pullback.lift xa xb hW)
      (pullback.lift pr act hH)).op φ.op ib]
    simp only [Iso.trans_inv, Iso.symm_inv, eqToIso.hom, eqToIso.inv, Quiver.Hom.unop_op,
      unop_comp]
    simp only [Category.assoc]
  calc (transpIso (α := aa) (β := bb) φ
          (restrictIa aa txa ia (pullback.fst (pullback.lift xa xb hW)
              (pullback.lift pr act hH)) ≪≫
            pullHomT txa hξ α (pullback.snd (pullback.lift xa xb hW)
                (pullback.lift pr act hH))
              (pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH) ≫ xa)
              (pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH) ≫ xb)
              h1Z h2Z ≪≫
            (restrictIa bb txa ib (pullback.fst (pullback.lift xa xb hW)
              (pullback.lift pr act hH))).symm)).hom
      = ((transpIso (α := aa) (β := txa) φ
            (transpIso (α := aa) (β := txa)
              (pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH)) ia)).hom) ≫
          ((transpIso (α := txa) (β := txa) φ
            (pullHomT txa hξ α (pullback.snd (pullback.lift xa xb hW)
                (pullback.lift pr act hH))
              (pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH) ≫ xa)
              (pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH) ≫ xb)
              h1Z h2Z)).hom) ≫
          ((transpIso (α := txa) (β := bb) φ
            ((transpIso (α := bb) (β := txa)
              (pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH))
              ib).symm)).hom) := by
        simp only [transpIso_hom, Iso.trans_hom, Iso.symm_hom, restrictIa, restrictIb,
          Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id,
          Category.id_comp]
    _ = eqToHom (congrArg (fun q => (aa.app (.mk (op V))).toFunctor.obj (mapObj q))
            (Category.assoc φ (pullback.fst (pullback.lift xa xb hW)
              (pullback.lift pr act hH)) e)).symm ≫
          (transpIso (α := aa) (β := txa)
            (φ ≫ pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH)) ia).hom ≫
          eqToHom (congrArg (fun q => (txa.app (.mk (op V))).toFunctor.obj (mapObj q))
            (Category.assoc φ (pullback.fst (pullback.lift xa xb hW)
              (pullback.lift pr act hH)) xa)) ≫
          eqToHom (congrArg (fun q => (txa.app (.mk (op V))).toFunctor.obj (mapObj q))
            (Category.assoc φ (pullback.fst (pullback.lift xa xb hW)
              (pullback.lift pr act hH)) xa)).symm ≫
          (pullHomT txa hξ α (φ ≫ pullback.snd (pullback.lift xa xb hW)
              (pullback.lift pr act hH))
            ((φ ≫ pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH)) ≫ xa)
            ((φ ≫ pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH)) ≫ xb)
            (by rw [Category.assoc, h1Z, ← Category.assoc])
            (by rw [Category.assoc, h2Z, ← Category.assoc])).hom ≫
          eqToHom (congrArg (fun q => (txa.app (.mk (op V))).toFunctor.obj (mapObj q))
            (Category.assoc φ (pullback.fst (pullback.lift xa xb hW)
              (pullback.lift pr act hH)) xb)) ≫
          eqToHom (congrArg (fun q => (txa.app (.mk (op V))).toFunctor.obj (mapObj q))
            (Category.assoc φ (pullback.fst (pullback.lift xa xb hW)
              (pullback.lift pr act hH)) xb)).symm ≫
          (transpIso (α := bb) (β := txa)
            (φ ≫ pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH)) ib).inv ≫
          eqToHom (congrArg (fun q => (bb.app (.mk (op V))).toFunctor.obj (mapObj q))
            (Category.assoc φ (pullback.fst (pullback.lift xa xb hW)
              (pullback.lift pr act hH)) e)) := by
        rw [hc1, hc2, hc3]
        simp only [Category.assoc]
    _ = eqToHom (congrArg (fun q => (aa.app (.mk (op V))).toFunctor.obj (mapObj q))
            (Category.assoc φ (pullback.fst (pullback.lift xa xb hW)
              (pullback.lift pr act hH)) e)).symm ≫
          (transpIso (α := aa) (β := txa)
            (φ ≫ pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH)) ia).hom ≫
          (pullHomT txa hξ α (φ ≫ pullback.snd (pullback.lift xa xb hW)
              (pullback.lift pr act hH))
            ((φ ≫ pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH)) ≫ xa)
            ((φ ≫ pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH)) ≫ xb)
            (by rw [Category.assoc, h1Z, ← Category.assoc])
            (by rw [Category.assoc, h2Z, ← Category.assoc])).hom ≫
          (transpIso (α := bb) (β := txa)
            (φ ≫ pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH)) ib).inv ≫
          eqToHom (congrArg (fun q => (bb.app (.mk (op V))).toFunctor.obj (mapObj q))
            (Category.assoc φ (pullback.fst (pullback.lift xa xb hW)
              (pullback.lift pr act hH)) e)) := by
        simp [← Category.assoc, eqToHom_trans]

/-- If the action arrow at `g` is the composite built from `i`, then conjugating
it by the fibre identifications `restrictIa` and `restrictIb` recovers `i`. -/
private theorem restrictIa_trans_pullHomT_trans_restrictIb_symm_eq
    {V : Scheme.{0}} {f : V ⟶ W} {g : V ⟶ H}
    (h1 : g ≫ pr = f ≫ xa) (h2 : g ≫ act = f ≫ xb)
    {i : (aa.app (.mk (op V))).toFunctor.obj (mapObj (f ≫ e)) ≅
      (bb.app (.mk (op V))).toFunctor.obj (mapObj (f ≫ e))}
    (hg : Pseudofunctor.LocallyDiscreteOpToCat.pullHom α g (f ≫ xa) (f ≫ xb) h1 h2 =
      (htIso txa hξ (f ≫ xa)).inv ≫ (restrictIa aa txa ia f).inv ≫ i.hom ≫
        (restrictIa bb txa ib f).hom ≫ (htIso txa hξ (f ≫ xb)).hom) :
    restrictIa aa txa ia f ≪≫ pullHomT txa hξ α g (f ≫ xa) (f ≫ xb) h1 h2 ≪≫
      (restrictIa bb txa ib f).symm = i := by
  apply Iso.ext
  simp only [pullHomT, Iso.trans_hom, Iso.symm_hom, asIso_hom, hg, Category.assoc,
    Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id, Category.id_comp]

/-- The transported action arrow does not depend on the chosen arrow to `H`
when its endpoints agree. -/
private theorem pullHomT_congr_g {V : Scheme.{0}} {g g' : V ⟶ H} (hg : g = g')
    {x y : V ⟶ C1} (h1 : g ≫ pr = x) (h2 : g ≫ act = y)
    (h1' : g' ≫ pr = x) (h2' : g' ≫ act = y) :
    pullHomT txa hξ α g x y h1 h2 = pullHomT txa hξ α g' x y h1' h2' := by
  cases hg
  rfl

/-- Equality of the composites built from two action arrows with the same
endpoints forces the arrows to agree, by bijectivity of `pullHom`. -/
private theorem eq_of_restrictIa_trans_pullHomT_trans_restrictIb_symm_heq
    (hbij : ∀ (T : Scheme.{0}) (x y : T ⟶ C1),
      Function.Bijective (fun g : {g : T ⟶ H // g ≫ pr = x ∧ g ≫ act = y} =>
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom α g.1 x y g.2.1 g.2.2))
    {V : Scheme.{0}} {f f' : V ⟶ W} {g g' : V ⟶ H}
    (h1 : g ≫ pr = f ≫ xa) (h2 : g ≫ act = f ≫ xb)
    (h1' : g' ≫ pr = f' ≫ xa) (h2' : g' ≫ act = f' ≫ xb) (hf : f = f')
    (hiso : HEq (restrictIa aa txa ia f ≪≫
        pullHomT txa hξ α g (f ≫ xa) (f ≫ xb) h1 h2 ≪≫
          (restrictIa bb txa ib f).symm)
      (restrictIa aa txa ia f' ≪≫
        pullHomT txa hξ α g' (f' ≫ xa) (f' ≫ xb) h1' h2' ≪≫
          (restrictIa bb txa ib f').symm)) :
    g = g' := by
  subst hf
  have hEq : restrictIa aa txa ia f ≪≫
        pullHomT txa hξ α g (f ≫ xa) (f ≫ xb) h1 h2 ≪≫
          (restrictIa bb txa ib f).symm =
      restrictIa aa txa ia f ≪≫
        pullHomT txa hξ α g' (f ≫ xa) (f ≫ xb) h1' h2' ≪≫
          (restrictIa bb txa ib f).symm :=
    eq_of_heq hiso
  have hmid : pullHomT txa hξ α g (f ≫ xa) (f ≫ xb) h1 h2 =
      pullHomT txa hξ α g' (f ≫ xa) (f ≫ xb) h1' h2' := by
    apply Iso.ext
    have hh := congrArg Iso.hom hEq
    simp only [Iso.trans_hom, Iso.symm_hom] at hh
    exact (cancel_mono _).mp ((cancel_epi _).mp hh)
  have hpull : Pseudofunctor.LocallyDiscreteOpToCat.pullHom α g (f ≫ xa) (f ≫ xb) h1 h2 =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom α g' (f ≫ xa) (f ≫ xb) h1' h2' := by
    have hh := congrArg Iso.hom hmid
    simp only [pullHomT, Iso.trans_hom, Iso.symm_hom, asIso_hom] at hh
    exact (cancel_mono _).mp ((cancel_epi _).mp hh)
  have hsub := (hbij V (f ≫ xa) (f ≫ xb)).1 (a₁ := ⟨g, h1, h2⟩) (a₂ := ⟨g', h1', h2'⟩) hpull
  exact congrArg Subtype.val hsub

/-- The pullback of the pointwise isomorphism presheaf of `aa` and `bb` along
`e : W ⟶ Q` is the scheme of action arrows between the two lifts, compatibly
with the projections to `W`. -/
theorem isom_action_square_iso
    (txa : (schemeStack C1).toSchPseudofunctor.StrongTrans X)
    (hξ : (txa.app (.mk (op C1))).toFunctor.obj (mapObj (𝟙 C1)) = ξ)
    (α : (X.map pr.op.toLoc).toFunctor.obj ξ ⟶ (X.map act.op.toLoc).toFunctor.obj ξ) [IsIso α]
    (hbij : ∀ (T : Scheme.{0}) (x y : T ⟶ C1),
      Function.Bijective (fun g : {g : T ⟶ H // g ≫ pr = x ∧ g ≫ act = y} =>
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom α g.1 x y g.2.1 g.2.2))
    (ia : (aa.app (.mk (op W))).toFunctor.obj (mapObj e) ≅
      (txa.app (.mk (op W))).toFunctor.obj (mapObj xa))
    (ib : (bb.app (.mk (op W))).toFunctor.obj (mapObj e) ≅
      (txa.app (.mk (op W))).toFunctor.obj (mapObj xb)) :
    ∃ e' : pullback (StacksBridge.isomPointwiseToBase aa bb) (yoneda.map e) ≅
        yoneda.obj (pullback (pullback.lift xa xb hW) (pullback.lift pr act hH)),
      e'.hom ≫ yoneda.map (pullback.fst (pullback.lift xa xb hW)
          (pullback.lift pr act hH)) =
        pullback.snd (StacksBridge.isomPointwiseToBase aa bb) (yoneda.map e) := by
  classical
  set Z := pullback (pullback.lift xa xb hW) (pullback.lift pr act hH) with hZdef
  set f0 := pullback.fst (pullback.lift xa xb hW) (pullback.lift pr act hH) with hf0def
  set h0 := pullback.snd (pullback.lift xa xb hW) (pullback.lift pr act hH) with hh0def
  have h1Z : h0 ≫ pr = f0 ≫ xa := by
    have h := congrArg (· ≫ pullback.fst p1 p2)
      (pullback.condition (f := pullback.lift xa xb hW) (g := pullback.lift pr act hH))
    simp only [Category.assoc, pullback.lift_fst, ← hf0def, ← hh0def] at h
    exact h.symm
  have h2Z : h0 ≫ act = f0 ≫ xb := by
    have h := congrArg (· ≫ pullback.snd p1 p2)
      (pullback.condition (f := pullback.lift xa xb hW) (g := pullback.lift pr act hH))
    simp only [Category.assoc, pullback.lift_snd, ← hf0def, ← hh0def] at h
    exact h.symm
  set isoZ : (aa.app (.mk (op Z))).toFunctor.obj (mapObj (f0 ≫ e)) ≅
      (bb.app (.mk (op Z))).toFunctor.obj (mapObj (f0 ≫ e)) :=
    restrictIa aa txa ia f0 ≪≫ pullHomT txa hξ α h0 (f0 ≫ xa) (f0 ≫ xb) h1Z h2Z ≪≫
      (restrictIa bb txa ib f0).symm with hisoZdef
  set t : CategoryTheory.yoneda.obj Z ⟶ StacksBridge.isomPointwise aa bb :=
    CategoryTheory.yonedaEquiv.symm ⟨f0 ≫ e, isoZ⟩ with htdef
  have ht_app : ∀ {V : Scheme.{0}} (φ : V ⟶ Z),
      t.app (op V) φ = ⟨φ ≫ (f0 ≫ e), transpIso (α := aa) (β := bb) φ isoZ⟩ :=
    fun φ => rfl
  have htr : ∀ {V : Scheme.{0}} (φ : V ⟶ Z),
      transpIso (α := aa) (β := bb) φ isoZ =
        (eqToIso (congrArg (fun q => (aa.app (.mk (op V))).toFunctor.obj (mapObj q))
          (Category.assoc φ f0 e))).symm ≪≫
          restrictIa aa txa ia (φ ≫ f0) ≪≫
            pullHomT txa hξ α (φ ≫ h0) ((φ ≫ f0) ≫ xa) ((φ ≫ f0) ≫ xb)
              (by rw [Category.assoc, h1Z, ← Category.assoc])
              (by rw [Category.assoc, h2Z, ← Category.assoc]) ≪≫
            (restrictIa bb txa ib (φ ≫ f0)).symm ≪≫
          eqToIso (congrArg (fun q => (bb.app (.mk (op V))).toFunctor.obj (mapObj q))
            (Category.assoc φ f0 e)) :=
    fun φ => transpIso_isoZ aa bb txa hξ α ia ib hW hH φ h1Z h2Z
  have hw : t ≫ StacksBridge.isomPointwiseToBase aa bb =
      yoneda.map f0 ≫ yoneda.map e := by
    ext V φ
    obtain ⟨W⟩ := V
    show (StacksBridge.isomPointwiseToBase aa bb).app (op W) (t.app (op W) φ) = (φ ≫ f0) ≫ e
    rw [ht_app, StacksBridge.isomPointwiseToBase_app]
    exact (Category.assoc φ f0 e).symm
  have hpb : IsPullback t (yoneda.map f0) (StacksBridge.isomPointwiseToBase aa bb)
      (yoneda.map e) := by
    refine Stacks.CategoryTheory.Presheaf.isPullback_of_forall_app hw (fun Vop => ?_)
    obtain ⟨V⟩ := Vop
    rw [CategoryTheory.Limits.Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext φ
      show (StacksBridge.isomPointwiseToBase aa bb).app (op V) (t.app (op V) φ) = (φ ≫ f0) ≫ e
      rw [ht_app, StacksBridge.isomPointwiseToBase_app]
      exact (Category.assoc φ f0 e).symm
    · intro φ φ' h
      obtain ⟨ht, hf0eq⟩ := h
      have hf0eq' : φ ≫ f0 = φ' ≫ f0 := hf0eq
      rw [ht_app, ht_app] at ht
      obtain ⟨hp, hheq⟩ := Sigma.mk.inj_iff.mp ht
      have hcast : cast (congrArg (fun q =>
            (aa.app (.mk (op V))).toFunctor.obj (mapObj q) ≅
              (bb.app (.mk (op V))).toFunctor.obj (mapObj q)) hp)
          (transpIso (α := aa) (β := bb) φ isoZ) =
          transpIso (α := aa) (β := bb) φ' isoZ :=
        (cast_eq_iff_heq).mpr hheq
      rw [cast_iso_congr (A := fun q => (aa.app (.mk (op V))).toFunctor.obj (mapObj q))
          (B := fun q => (bb.app (.mk (op V))).toFunctor.obj (mapObj q)) hp, htr φ, htr φ'] at hcast
      have hMeq : cast (congrArg (fun q =>
            (aa.app (.mk (op V))).toFunctor.obj (mapObj q) ≅
              (bb.app (.mk (op V))).toFunctor.obj (mapObj q))
            (congrArg (· ≫ e) hf0eq'))
          (restrictIa aa txa ia (φ ≫ f0) ≪≫
            pullHomT txa hξ α (φ ≫ h0) ((φ ≫ f0) ≫ xa) ((φ ≫ f0) ≫ xb)
              (by rw [Category.assoc, h1Z, ← Category.assoc])
              (by rw [Category.assoc, h2Z, ← Category.assoc]) ≪≫
            (restrictIa bb txa ib (φ ≫ f0)).symm) =
          restrictIa aa txa ia (φ' ≫ f0) ≪≫
            pullHomT txa hξ α (φ' ≫ h0) ((φ' ≫ f0) ≫ xa) ((φ' ≫ f0) ≫ xb)
              (by rw [Category.assoc, h1Z, ← Category.assoc])
              (by rw [Category.assoc, h2Z, ← Category.assoc]) ≪≫
            (restrictIa bb txa ib (φ' ≫ f0)).symm := by
        rw [cast_iso_congr (A := fun q => (aa.app (.mk (op V))).toFunctor.obj (mapObj q))
          (B := fun q => (bb.app (.mk (op V))).toFunctor.obj (mapObj q))
          (congrArg (· ≫ e) hf0eq')]
        apply Iso.ext
        have hh := congrArg Iso.hom hcast
        have hh2 := congrArg (fun k =>
          eqToHom (congrArg (fun q => (aa.app (.mk (op V))).toFunctor.obj (mapObj q))
              (Category.assoc φ' f0 e)) ≫ k ≫
            eqToHom (congrArg (fun q => (bb.app (.mk (op V))).toFunctor.obj (mapObj q))
              (Category.assoc φ' f0 e)).symm) hh.symm
        simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, eqToHom_trans,
          eqToHom_trans_assoc, Category.assoc, eqToHom_refl, Category.id_comp,
          Category.comp_id] at hh2
        simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, eqToHom_trans,
          eqToHom_trans_assoc, Category.assoc] at ⊢
        exact hh2.symm
      have hMheq : HEq (restrictIa aa txa ia (φ ≫ f0) ≪≫
            pullHomT txa hξ α (φ ≫ h0) ((φ ≫ f0) ≫ xa) ((φ ≫ f0) ≫ xb)
              (by rw [Category.assoc, h1Z, ← Category.assoc])
              (by rw [Category.assoc, h2Z, ← Category.assoc]) ≪≫
            (restrictIa bb txa ib (φ ≫ f0)).symm)
          (restrictIa aa txa ia (φ' ≫ f0) ≪≫
            pullHomT txa hξ α (φ' ≫ h0) ((φ' ≫ f0) ≫ xa) ((φ' ≫ f0) ≫ xb)
              (by rw [Category.assoc, h1Z, ← Category.assoc])
              (by rw [Category.assoc, h2Z, ← Category.assoc]) ≪≫
            (restrictIa bb txa ib (φ' ≫ f0)).symm) :=
        (cast_heq _ _).symm.trans (heq_of_eq hMeq)
      have hg : φ ≫ h0 = φ' ≫ h0 :=
        eq_of_restrictIa_trans_pullHomT_trans_restrictIb_symm_heq aa bb txa hξ α ia ib hbij
          (by rw [Category.assoc, h1Z, ← Category.assoc])
          (by rw [Category.assoc, h2Z, ← Category.assoc])
          (by rw [Category.assoc, h1Z, ← Category.assoc])
          (by rw [Category.assoc, h2Z, ← Category.assoc])
          hf0eq' hMheq
      exact pullback.hom_ext hf0eq' hg
    · intro x₂ x₃ hx
      obtain ⟨p, i⟩ := x₂
      have hp : p = x₃ ≫ e := by
        rw [StacksBridge.isomPointwiseToBase_app] at hx
        exact hx
      subst hp
      obtain ⟨g, hg⟩ := (hbij V (x₃ ≫ xa) (x₃ ≫ xb)).2
        ((htIso txa hξ (x₃ ≫ xa)).inv ≫ (restrictIa aa txa ia x₃).inv ≫ i.hom ≫
          (restrictIa bb txa ib x₃).hom ≫ (htIso txa hξ (x₃ ≫ xb)).hom)
      have hφproof : x₃ ≫ pullback.lift xa xb hW = g.1 ≫ pullback.lift pr act hH := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst]
          exact g.2.1.symm
        · simp only [Category.assoc, pullback.lift_snd]
          exact g.2.2.symm
      set φ := pullback.lift x₃ g.1 hφproof with hφdef
      have hf0 : φ ≫ f0 = x₃ := pullback.lift_fst x₃ g.1 hφproof
      have hg0 : φ ≫ h0 = g.1 := pullback.lift_snd x₃ g.1 hφproof
      refine ⟨φ, ?_, hf0⟩
      rw [ht_app]
      have hpφ : φ ≫ (f0 ≫ e) = x₃ ≫ e := by rw [← Category.assoc, hf0]
      have hcasti : cast (congrArg (fun q =>
            (aa.app (.mk (op V))).toFunctor.obj (mapObj q) ≅
              (bb.app (.mk (op V))).toFunctor.obj (mapObj q)) hpφ)
          (transpIso (α := aa) (β := bb) φ isoZ) = i := by
        rw [cast_iso_congr (A := fun q => (aa.app (.mk (op V))).toFunctor.obj (mapObj q))
            (B := fun q => (bb.app (.mk (op V))).toFunctor.obj (mapObj q)) hpφ,
          htr φ, restrictIa_cast aa txa ia hf0.symm,
          restrictIa_cast bb txa ib hf0.symm,
          pullHomT_cast txa hξ α (congrArg (· ≫ xa) hf0) (congrArg (· ≫ xb) hf0)
            (by rw [Category.assoc, h1Z, ← Category.assoc])
            (by rw [Category.assoc, h2Z, ← Category.assoc])
            (by rw [Category.assoc, h1Z, ← Category.assoc, hf0])
            (by rw [Category.assoc, h2Z, ← Category.assoc, hf0]),
          pullHomT_congr_g txa hξ α hg0
            (by rw [Category.assoc, h1Z, ← Category.assoc, hf0])
            (by rw [Category.assoc, h2Z, ← Category.assoc, hf0])
            g.2.1 g.2.2]
        apply Iso.ext
        have hL1 := congrArg Iso.hom
          (restrictIa_trans_pullHomT_trans_restrictIb_symm_eq aa bb txa hξ α ia ib
            g.2.1 g.2.2 hg)
        simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, eqToIso.hom,
          eqToIso.inv, eqToHom_trans, eqToHom_trans_assoc, Category.assoc, eqToHom_refl,
          Category.id_comp, Category.comp_id] at hL1 ⊢
        exact hL1
      rw [Sigma.mk.inj_iff]
      exact ⟨hpφ, (cast_heq _ _).symm.trans (heq_of_eq hcasti)⟩
  exact ⟨hpb.isoPullback.symm, IsPullback.isoPullback_inv_snd hpb⟩





end HodgeAtoms.Stack
