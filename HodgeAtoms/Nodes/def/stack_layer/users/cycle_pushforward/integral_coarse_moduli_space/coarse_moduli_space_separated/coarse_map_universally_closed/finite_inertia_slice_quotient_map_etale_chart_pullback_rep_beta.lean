module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans

/-!
# The map from the representation of the atlas pullback to the composite representation
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- The map `beta` from the representation `Srep` of `h_U' ×_{W0} h_T'` (for `a0` and the point
`c.fst`) to the representation `B` of `h_U' ×_X h_T` (for `a0` followed by `f0`): on points it
sends `y` to the point of `B` attached to the composite object (first component that of
`Srep.objOf y`, second component that of `c` restricted along `Srep.toBase y`, comparison the
composite of `f0` applied to `(Srep.objOf y).iso`, transport along the identification of the
pointTrans object with the restricted `c.fst`, and the comparison of the restricted `c`). -/
@[blueprint "finite_inertia_slice_quotient_map_etale_chart_pullback_rep_beta"]
theorem finiteInertia_sliceQuotientMapEtaleChartPullbackRepBeta (X W0 : StackInGroupoids.{u})
    (U' : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (f0 : StackInGroupoids.Hom W0 X)
    (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (B : SpaceRep (a0.vcomp f0) t)
    (T' : Scheme.{u})
    (c : CategoricalPullback (f0.app ⟨op T'⟩).toFunctor (t.app ⟨op T'⟩).toFunctor)
    (Srep : SpaceRep a0 (pointTrans W0.toSchPseudofunctor T' c.fst)) :
    ∃ β : Srep.space ⟶ B.space, ∀ {b : Scheme.{u}ᵒᵖ} (y : Srep.space.obj b),
      β.app b y = B.pointOf ⟨(Srep.objOf y).fst,
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
          (Srep.toBase.app b y).op).obj c).snd),
        ((f0.app ⟨b⟩).toFunctor.mapIso (Srep.objOf y).iso) ≪≫
          eqToIso (congrArg (f0.app ⟨b⟩).toFunctor.obj
            (by rw [TauCeti.Stack.twoFiberProduct.map_obj_fst]
                exact CategoryTheory.Pseudofunctor.yonedaPullbackApp_toFunctor_obj
                  W0.toSchPseudofunctor T' c.fst ⟨b⟩ (Srep.objOf y).snd)) ≪≫
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
            (Srep.toBase.app b y).op).obj c).iso)⟩ := by
-- Objects of a scheme fibre are determined by their underlying morphism.
  have hdisc_eq : ∀ {U : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩},
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b x =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b y → x = y :=
    fun h => (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj _) _).injective h
  have hdisc_hom : ∀ {U : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩} (φ : x ⟶ y),
      φ = eqToHom (hdisc_eq (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U) φ)) :=
    fun _ => Discrete.hom_eq
  -- The point-trans object at a scheme point is the restriction of `c.fst`.
  have hpt_gen : ∀ {b : Scheme.{u}ᵒᵖ}
      (s : (schemeStack T').toSchPseudofunctor.obj ⟨b⟩),
      ((pointTrans W0.toSchPseudofunctor T' c.fst).app ⟨b⟩).toFunctor.obj s =
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T') b s).op).obj c).fst) := by
    intro b s
    rw [TauCeti.Stack.twoFiberProduct.map_obj_fst]
    exact CategoryTheory.Pseudofunctor.yonedaPullbackApp_toFunctor_obj
      W0.toSchPseudofunctor T' c.fst ⟨b⟩ s
  -- The composite object in the `B` fibre attached to a point of `Srep`.
  let dOf : ∀ {b : Scheme.{u}ᵒᵖ} (y : Srep.space.obj b),
      CategoricalPullback ((a0.vcomp f0).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    fun {b} y => ⟨(Srep.objOf y).fst,
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
        (Srep.toBase.app b y).op).obj c).snd,
      ((f0.app ⟨b⟩).toFunctor.mapIso (Srep.objOf y).iso) ≪≫
        eqToIso (congrArg (f0.app ⟨b⟩).toFunctor.obj (hpt_gen (Srep.objOf y).snd)) ≪≫
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
          (Srep.toBase.app b y).op).obj c).iso)⟩
  have hdOf_fst : ∀ {b : Scheme.{u}ᵒᵖ} (y : Srep.space.obj b),
      (dOf y).fst = (Srep.objOf y).fst := fun y => rfl
  have hdOf_snd : ∀ {b : Scheme.{u}ᵒᵖ} (y : Srep.space.obj b),
      (dOf y).snd = (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
        (Srep.toBase.app b y).op).obj c).snd) := fun y => rfl
  have hdOf_iso_hom : ∀ {b : Scheme.{u}ᵒᵖ} (y : Srep.space.obj b),
      (dOf y).iso.hom =
        (f0.app ⟨b⟩).toFunctor.map (Srep.objOf y).iso.hom ≫
          eqToHom (congrArg (f0.app ⟨b⟩).toFunctor.obj (hpt_gen (Srep.objOf y).snd)) ≫
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
            (Srep.toBase.app b y).op).obj c).iso).hom := fun y => rfl
  have hβnat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (y : Srep.space.obj b),
      B.pointOf (dOf (Srep.space.map v y)) =
        B.space.map v (B.pointOf (dOf y)) := by
    intro b b' v y
    rw [← B.pointOf_restrict v (dOf y)]
    apply B.pointOf_eq_iff.mpr
    have hτ' : Srep.toBase.app b' (Srep.space.map v y) =
        v.unop ≫ Srep.toBase.app b y := NatTrans.naturality_apply Srep.toBase v y
    have hτ'_op : (Srep.toBase.app b' (Srep.space.map v y)).op =
        (Srep.toBase.app b y).op ≫ v := by
      rw [hτ']
      simp
    obtain ⟨α⟩ : Nonempty (Srep.objOf (Srep.space.map v y) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0
          (pointTrans W0.toSchPseudofunctor T' c.fst) v).obj (Srep.objOf y)) :=
      ⟨(Srep.naturality v).app ⟨⟨y⟩⟩⟩
    set μ := (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f0 t
      (Srep.toBase.app b y).op v
      (Srep.toBase.app b' (Srep.space.map v y)).op hτ'_op.symm).app c with hμdef
    have hfst_eq : (dOf (Srep.space.map v y)).fst =
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a0.vcomp f0) t v).obj
          (dOf y)).fst) :=
      hdisc_eq (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U') α.hom.fst)
    have hsnd_eq : (dOf (Srep.space.map v y)).snd =
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a0.vcomp f0) t v).obj
          (dOf y)).snd) := by
      apply hdisc_eq
      have step1 : ∀ {bb bb' : Scheme.{u}ᵒᵖ} (τ : bb.unop ⟶ bb'.unop)
          (s : (schemeStack T).toSchPseudofunctor.obj ⟨bb'⟩),
          Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) bb
            (((schemeStack T).toSchPseudofunctor.map τ.op.toLoc).toFunctor.obj s) =
          τ ≫ Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) bb' s :=
        fun τ s => Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj τ.op.toLoc s
      calc Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b'
            (dOf (Srep.space.map v y)).snd
          = Srep.toBase.app b' (Srep.space.map v y) ≫
              Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T') c.snd := by
            rw [hdOf_snd, TauCeti.Stack.twoFiberProduct.map_obj_snd]
            exact step1 _ _
        _ = v.unop ≫ (Srep.toBase.app b y ≫
              Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T') c.snd) := by
            rw [hτ', Category.assoc]
        _ = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b'
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a0.vcomp f0) t v).obj
              (dOf y)).snd) := by
            rw [TauCeti.Stack.twoFiberProduct.map_obj_snd, hdOf_snd,
              TauCeti.Stack.twoFiberProduct.map_obj_snd]
            exact (congrArg (fun z => v.unop ≫ z) (step1 (Srep.toBase.app b y) c.snd)).symm.trans
              (step1 v.unop _).symm
    have hsnd_αeq : (Srep.objOf (Srep.space.map v y)).snd =
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0
          (pointTrans W0.toSchPseudofunctor T' c.fst) v).obj (Srep.objOf y)).snd) :=
      hdisc_eq (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T') α.hom.snd)
    have hαs : α.hom.snd = eqToHom hsnd_αeq := hdisc_hom α.hom.snd
    have hsnd_μeq : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
          (Srep.toBase.app b' (Srep.space.map v y)).op).obj c).snd) =
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t v).obj
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
            (Srep.toBase.app b y).op).obj c)).snd) :=
      hdisc_eq (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) μ.hom.snd)
    have hμs : μ.hom.snd = eqToHom hsnd_μeq := hdisc_hom μ.hom.snd
    have hvcomp : ∀ z : (schemeStack U').toSchPseudofunctor.obj ⟨b⟩,
        ((a0.vcomp f0).naturality v.toLoc).hom.toNatTrans.app z =
        (f0.app ⟨b'⟩).toFunctor.map
          ((a0.naturality v.toLoc).hom.toNatTrans.app z) ≫
          (f0.naturality v.toLoc).hom.toNatTrans.app
            ((a0.app ⟨b⟩).toFunctor.obj z) := by
      intro z
      let m := (f0.app ⟨b'⟩).toFunctor.map ((a0.naturality v.toLoc).hom.toNatTrans.app z)
      let n := (f0.naturality v.toLoc).hom.toNatTrans.app ((a0.app ⟨b⟩).toFunctor.obj z)
      first
      | change (𝟙 _ ≫ m ≫ 𝟙 _ ≫ n ≫ 𝟙 _) = m ≫ n
      | change (𝟙 _ ≫ m ≫ n ≫ 𝟙 _) = m ≫ n
      | change (((𝟙 _ ≫ m) ≫ 𝟙 _) ≫ n) ≫ 𝟙 _ = m ≫ n
      simp only [Category.id_comp, Category.comp_id]
    have hE1d : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a0.vcomp f0) t v).obj
          (dOf y)).iso).hom =
        ((a0.vcomp f0).naturality v.toLoc).hom.toNatTrans.app (dOf y).fst ≫
          (X.toSchPseudofunctor.map v.toLoc).toFunctor.map (dOf y).iso.hom ≫
          (t.naturality v.toLoc).inv.toNatTrans.app (dOf y).snd :=
      twoFibreProduct_map_obj_iso_hom (a0.vcomp f0) t v (dOf y)
    have hE1rc : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t v).obj
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
            (Srep.toBase.app b y).op).obj c)).iso).hom =
        (f0.naturality v.toLoc).hom.toNatTrans.app
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
            (Srep.toBase.app b y).op).obj c).fst) ≫
          (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
              (Srep.toBase.app b y).op).obj c).iso).hom ≫
          (t.naturality v.toLoc).inv.toNatTrans.app
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
              (Srep.toBase.app b y).op).obj c).snd) :=
      twoFibreProduct_map_obj_iso_hom f0 t v _
    have hE1o : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0
          (pointTrans W0.toSchPseudofunctor T' c.fst) v).obj
          (Srep.objOf y)).iso).hom =
        (a0.naturality v.toLoc).hom.toNatTrans.app (Srep.objOf y).fst ≫
          (W0.toSchPseudofunctor.map v.toLoc).toFunctor.map (Srep.objOf y).iso.hom ≫
          ((pointTrans W0.toSchPseudofunctor T' c.fst).naturality
            v.toLoc).inv.toNatTrans.app (Srep.objOf y).snd :=
      twoFibreProduct_map_obj_iso_hom a0 (pointTrans W0.toSchPseudofunctor T' c.fst)
        v (Srep.objOf y)
    have hαw_f0 : (f0.app ⟨b'⟩).toFunctor.map
          ((a0.app ⟨b'⟩).toFunctor.map α.hom.fst) ≫
          (f0.app ⟨b'⟩).toFunctor.map
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0
              (pointTrans W0.toSchPseudofunctor T' c.fst) v).obj
              (Srep.objOf y)).iso).hom =
        (f0.app ⟨b'⟩).toFunctor.map (Srep.objOf (Srep.space.map v y)).iso.hom ≫
          eqToHom (congrArg (f0.app ⟨b'⟩).toFunctor.obj
            (congrArg ((pointTrans W0.toSchPseudofunctor T' c.fst).app
              ⟨b'⟩).toFunctor.obj hsnd_αeq)) := by
      have hw := congrArg (f0.app ⟨b'⟩).toFunctor.map α.hom.w
      simp only [CategoryTheory.Functor.map_comp, hαs, eqToHom_map] at hw
      exact hw
    have hμrc : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
            (Srep.toBase.app b' (Srep.space.map v y)).op).obj c).iso).hom ≫
          (t.app ⟨b'⟩).toFunctor.map (eqToHom hsnd_eq) =
        (f0.app ⟨b'⟩).toFunctor.map μ.hom.fst ≫
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t v).obj
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
              (Srep.toBase.app b y).op).obj c)).iso).hom := by
      have hμseq : eqToHom hsnd_eq = μ.hom.snd := by
        rw [hdisc_hom μ.hom.snd]
        exact congrArg eqToHom (proof_irrel _ _)
      exact (congrArg (fun z => (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
            (Srep.toBase.app b' (Srep.space.map v y)).op).obj c).iso).hom ≫
            (t.app ⟨b'⟩).toFunctor.map z) hμseq).trans μ.hom.w.symm
    refine ⟨CategoricalPullback.mkIso (eqToIso hfst_eq) (eqToIso hsnd_eq) ?_⟩
    have hfst_hom : eqToHom hfst_eq = α.hom.fst := by
      rw [hdisc_hom α.hom.fst]
      exact congrArg eqToHom (proof_irrel _ _)
    have hacmap : ((a0.vcomp f0).app ⟨b'⟩).toFunctor.map α.hom.fst =
        (f0.app ⟨b'⟩).toFunctor.map ((a0.app ⟨b'⟩).toFunctor.map α.hom.fst) := by
      first
        | rfl
        | simp only [Pseudofunctor.StrongTrans.vcomp, Oplax.StrongTrans.vcomp_app,
            Cat.Hom.comp_toFunctor, Functor.comp_map]
    have hnatO := (f0.naturality v.toLoc).hom.toNatTrans.naturality (Srep.objOf y).iso.hom
    simp only [Cat.Hom.comp_toFunctor, Functor.comp_map, Functor.comp_obj] at hnatO
    have hnatE := (f0.naturality v.toLoc).hom.toNatTrans.naturality
      (eqToHom (hpt_gen (Srep.objOf y).snd))
    simp only [Cat.Hom.comp_toFunctor, Functor.comp_map, Functor.comp_obj, eqToHom_map] at hnatE
    have hαexp := hαw_f0
    rw [hE1o] at hαexp
    erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hαexp
    have hcancel_f := congrArg (f0.app ⟨b'⟩).toFunctor.map
      (Cat.Hom.inv_hom_id_toNatTrans_app
        ((pointTrans W0.toSchPseudofunctor T' c.fst).naturality v.toLoc) (Srep.objOf y).snd)
    simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hcancel_f
    have hbridge : eqToHom (congrArg ((pointTrans W0.toSchPseudofunctor T' c.fst).app
          ⟨b'⟩).toFunctor.obj hsnd_αeq) ≫
        ((pointTrans W0.toSchPseudofunctor T' c.fst).naturality v.toLoc).hom.toNatTrans.app
          (Srep.objOf y).snd ≫
        (W0.toSchPseudofunctor.map v.toLoc).toFunctor.map
          (eqToHom (hpt_gen (Srep.objOf y).snd)) =
      eqToHom (hpt_gen (Srep.objOf (Srep.space.map v y)).snd) ≫ μ.hom.fst := by
      have heqe : (W0.toSchPseudofunctor.map v.toLoc).toFunctor.map
          (eqToHom (hpt_gen (Srep.objOf y).snd)) = 𝟙 _ := by
        rw [eqToHom_map]
        exact eqToHom_refl _ _
      have hμfst : μ.hom.fst = (W0.toSchPseudofunctor.mapComp'
          (Srep.toBase.app b y).op.toLoc v.toLoc
          (Srep.toBase.app b' (Srep.space.map v y)).op.toLoc
          (congrArg Quiver.Hom.toLoc hτ'_op.symm)).hom.toNatTrans.app c.fst := by
        simp only [hμdef, Iso.app_hom, TauCeti.Stack.twoFiberProduct.mapCompIso_hom_app_fst]
        rfl
      have hpt_hom := pointTrans_naturality_hom_app W0.toSchPseudofunctor T' c.fst v.toLoc
        (Srep.objOf y).snd
      rw [hpt_hom, hμfst,
        Pseudofunctor.mapComp'_hom_toNatTrans_app_of_eq W0.toSchPseudofunctor
          (Srep.toBase.app b y).op.toLoc v.toLoc
          (Srep.toBase.app b' (Srep.space.map v y)).op.toLoc
          ((Srep.toBase.app b y).op.toLoc ≫ v.toLoc)
          (congrArg Quiver.Hom.toLoc hτ'_op.symm) (congrArg Quiver.Hom.toLoc hτ'_op) c.fst,
        ← Pseudofunctor.mapComp'_eq_mapComp, heqe]
      refine Eq.trans (congrArg _ (Category.comp_id _)) ?_
      refine Eq.trans ?_ (Category.assoc
        (eqToHom (hpt_gen (Srep.objOf (Srep.space.map v y)).snd)) _ _)
      erw [eqToHom_trans]
      congr 1
      all_goals first
        | exact congrArg eqToHom (proof_irrel _ _)
        | rfl
    have hbridge_f : eqToHom (congrArg (f0.app ⟨b'⟩).toFunctor.obj
          (congrArg ((pointTrans W0.toSchPseudofunctor T' c.fst).app ⟨b'⟩).toFunctor.obj
            hsnd_αeq)) ≫
        (f0.app ⟨b'⟩).toFunctor.map
          (((pointTrans W0.toSchPseudofunctor T' c.fst).naturality v.toLoc).hom.toNatTrans.app
            (Srep.objOf y).snd) ≫
        eqToHom (congrArg (f0.app ⟨b'⟩).toFunctor.obj
          (congrArg (W0.toSchPseudofunctor.map v.toLoc).toFunctor.obj
            (hpt_gen (Srep.objOf y).snd))) =
      eqToHom (congrArg (f0.app ⟨b'⟩).toFunctor.obj
          (hpt_gen (Srep.objOf (Srep.space.map v y)).snd)) ≫
        (f0.app ⟨b'⟩).toFunctor.map μ.hom.fst := by
      have h1 := congrArg (f0.app ⟨b'⟩).toFunctor.map hbridge
      rw [CategoryTheory.Functor.map_comp] at h1
      have h2 := CategoryTheory.Functor.map_comp (f0.app ⟨b'⟩).toFunctor
        (((pointTrans W0.toSchPseudofunctor T' c.fst).naturality v.toLoc).hom.toNatTrans.app
          (Srep.objOf y).snd)
        ((W0.toSchPseudofunctor.map v.toLoc).toFunctor.map
          (eqToHom (hpt_gen (Srep.objOf y).snd)))
      erw [h2] at h1
      have h3 := CategoryTheory.Functor.map_comp (f0.app ⟨b'⟩).toFunctor
        (eqToHom (hpt_gen (Srep.objOf (Srep.space.map v y)).snd)) μ.hom.fst
      erw [h3] at h1
      simp only [eqToHom_map] at h1
      exact h1
    have hnatO_assoc := reassoc_of% hnatO
    have hnatE_assoc := reassoc_of% hnatE
    have hαexp_assoc := reassoc_of% hαexp
    have hbridge_f_assoc := reassoc_of% hbridge_f
    have hcancel_f_assoc := reassoc_of% hcancel_f
    erw [CategoryTheory.eqToIso.hom, CategoryTheory.eqToIso.hom, hfst_hom, hacmap, hE1d]
    simp only [hdOf_fst]
    erw [hvcomp, hdOf_iso_hom, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, hdOf_iso_hom]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg _ (Category.assoc _ _ _)).symm
    erw [hμrc]
    erw [eqToHom_map]
    conv_lhs => arg 2; erw [Category.assoc]
    conv_lhs => arg 2; arg 2; arg 2; erw [Category.assoc]
    conv_lhs => arg 2; arg 2; erw [← Category.assoc]
    conv_lhs => arg 2; arg 2; erw [← hnatO]
    conv_lhs => arg 2; arg 2; erw [Category.assoc]
    conv_lhs => arg 2; arg 2; arg 2; erw [← Category.assoc]
    conv_lhs => arg 2; arg 2; arg 2; erw [← Category.assoc]
    conv_lhs => arg 2; arg 2; arg 2; erw [← hnatE]
    conv_lhs => arg 2; arg 2; arg 2; erw [Category.assoc]
    conv_lhs => arg 2; arg 2; arg 2; erw [Category.assoc]
    conv_lhs => arg 2; arg 2; arg 2; erw [← hE1rc]
    conv_lhs => arg 2; arg 2; arg 2; erw [← Category.id_comp
      (eqToHom (congrArg (f0.app ⟨b'⟩).toFunctor.obj
        (congrArg (W0.toSchPseudofunctor.map v.toLoc).toFunctor.obj
          (hpt_gen (Srep.objOf y).snd))) ≫
      (((TauCeti.Stack.twoFiberProduct.map f0 t v).obj
        ((TauCeti.Stack.twoFiberProduct.map f0 t (Srep.toBase.app b y).op).obj c)).iso).hom)]
    conv_lhs => arg 2; arg 2; arg 2; erw [← hcancel_f]
    conv_lhs => arg 2; arg 2; arg 2; erw [Category.assoc]
    conv_lhs => arg 2; arg 2; erw [← Category.assoc]
    conv_lhs => arg 2; erw [← Category.assoc]
    conv_lhs => erw [← Category.assoc]
    conv_lhs => erw [hαexp]
    conv_lhs => erw [Category.assoc]
    conv_lhs => arg 2; erw [← Category.assoc]
    conv_lhs => arg 2; erw [← Category.assoc]
    conv_lhs => arg 2; arg 1; erw [Category.assoc]
    conv_lhs => arg 2; erw [hbridge_f]
    conv_lhs => arg 2; erw [Category.assoc]
    rfl
  exact ⟨{ app := fun b => TypeCat.ofHom fun y => (B.pointOf (dOf y)),
              naturality := by
                intro b b' v
                ext y
                exact hβnat v y }, fun y => rfl⟩

end HodgeAtoms.Stack
