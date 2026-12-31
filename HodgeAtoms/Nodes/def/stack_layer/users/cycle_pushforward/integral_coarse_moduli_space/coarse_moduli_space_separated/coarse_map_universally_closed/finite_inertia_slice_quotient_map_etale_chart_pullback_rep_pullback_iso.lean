module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff

/-!
# The pullback of the transported class map along a scheme point, via the composite map
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- The lift of `beta` and the projection of `Srep` to the presheaf pullback of the transported
class map `cm` along a scheme point `g` of `Q` is an isomorphism: it is bijective on fibres,
by the class identification (`hcls_eq`), naturality of classes, and thinness of the fibres of
`W0 ×_X h_T`. -/
@[blueprint "finite_inertia_slice_quotient_map_etale_chart_pullback_rep_pullback_iso"]
theorem finiteInertia_sliceQuotientMapEtaleChartPullbackRepPullbackIso (X W0 : StackInGroupoids.{u})
    (U' : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (f0 : StackInGroupoids.Hom W0 X)
    (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (B : SpaceRep (a0.vcomp f0) t)
    (T' : Scheme.{u})
    (c : CategoricalPullback (f0.app ⟨op T'⟩).toFunctor (t.app ⟨op T'⟩).toFunctor)
    (Srep : SpaceRep a0 (pointTrans W0.toSchPseudofunctor T' c.fst))
    (hthin : ∀ b : Scheme.{u}ᵒᵖ, Quiver.IsThin
      (CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))
    (Q : SchemePresheaf.{u})
    (cls : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor → Q.obj b)
    (hcls_eq : ∀ (b : Scheme.{u}ᵒᵖ)
      (c d : CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      cls b c = cls b d ↔ Nonempty (c ≅ d))
    (hcls_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (c : CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      Q.map v (cls b c) =
        cls b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t v).obj c))
    (cm : B.space ⟶ Q)
    (hcm : ∀ (b : Scheme.{u}ᵒᵖ) (x : B.space.obj b),
      cm.app b x = cls b ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x).fst,
        (B.objOf x).snd, (B.objOf x).iso⟩)
    (β : Srep.space ⟶ B.space)
    (hβapp : ∀ {b : Scheme.{u}ᵒᵖ} (y : Srep.space.obj b),
      β.app b y = B.pointOf ⟨(Srep.objOf y).fst,
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
          (Srep.toBase.app b y).op).obj c).snd),
        ((f0.app ⟨b⟩).toFunctor.mapIso (Srep.objOf y).iso) ≪≫
          eqToIso (congrArg (f0.app ⟨b⟩).toFunctor.obj
            (by rw [TauCeti.Stack.twoFiberProduct.map_obj_fst]
                exact CategoryTheory.Pseudofunctor.yonedaPullbackApp_toFunctor_obj
                  W0.toSchPseudofunctor T' c.fst ⟨b⟩ (Srep.objOf y).snd)) ≪≫
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
            (Srep.toBase.app b y).op).obj c).iso)⟩)
    (g : yoneda.obj T' ⟶ Q)
    (hg : cls (op T') c = yonedaEquiv g)
    (hβcm : β ≫ cm = Srep.toBase ≫ g) :
    IsIso (pullback.lift β Srep.toBase hβcm) := by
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
  -- The class of a restricted `c` is the value of `g`.
  have hgτ : ∀ {b : Scheme.{u}ᵒᵖ} (τ : b.unop ⟶ T'),
      g.app b τ = cls b ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t τ.op).obj c) := by
    intro b τ
    have h1 : g.app b τ = Q.map τ.op (g.app (op T') (𝟙 T')) := by
      simpa using g.naturality_apply τ.op (𝟙 T')
    rw [h1]
    show Q.map τ.op (yonedaEquiv g) = _
    rw [← hg, hcls_nat]
  -- Transport along `a0` on fibres.
  let TF : ∀ b : Scheme.{u}ᵒᵖ, CategoricalPullback ((a0.vcomp f0).app ⟨b⟩).toFunctor
      (t.app ⟨b⟩).toFunctor ⥤
      CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    fun b => { obj := fun o => ⟨(a0.app ⟨b⟩).toFunctor.obj o.fst, o.snd, o.iso⟩
               map := fun φ => ⟨(a0.app ⟨b⟩).toFunctor.map φ.fst, φ.snd, φ.w⟩
               map_id := fun o => by ext <;> simp
               map_comp := fun φ ψ => by ext <;> simp }
  have hTF_map_fst : ∀ {b : Scheme.{u}ᵒᵖ}
      {o o' : CategoricalPullback ((a0.vcomp f0).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor} (φ : o ⟶ o'),
      ((TF b).map φ).fst = (a0.app ⟨b⟩).toFunctor.map φ.fst := fun φ => rfl
  have heqToHom_fst : ∀ {b : Scheme.{u}ᵒᵖ}
      {X Y : CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor} (h : X = Y),
      (eqToHom h).fst = eqToHom (congrArg CategoricalPullback.fst h) :=
    fun {b} _ _ h => eqToHom_map (CategoricalPullback.π₁ (f0.app ⟨b⟩).toFunctor
      (t.app ⟨b⟩).toFunctor) h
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
  have hβd : ∀ {b : Scheme.{u}ᵒᵖ} (y : Srep.space.obj b),
      β.app b y = B.pointOf (dOf y) := fun y => hβapp y
  -- The transported composite object is isomorphic to the restricted `c`.
  let κOf : ∀ {b : Scheme.{u}ᵒᵖ} (y : Srep.space.obj b),
      (TF b).obj (dOf y) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
          (Srep.toBase.app b y).op).obj c :=
    fun {b} y => CategoricalPullback.mkIso
      ((Srep.objOf y).iso ≪≫ eqToIso (hpt_gen (Srep.objOf y).snd))
      (Iso.refl _) (by
        show (f0.app ⟨b⟩).toFunctor.map
            (((Srep.objOf y).iso ≪≫ eqToIso (hpt_gen (Srep.objOf y).snd)).hom) ≫
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
              (Srep.toBase.app b y).op).obj c).iso).hom =
          (dOf y).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 _)
        rw [hdOf_iso_hom]
        simp only [Iso.trans_hom, CategoryTheory.Functor.map_comp, eqToIso.hom, eqToHom_map,
          CategoryTheory.Functor.map_id]
        exact (Category.assoc _ _ _).trans (Category.comp_id _).symm)
  have hκfst : ∀ {b : Scheme.{u}ᵒᵖ} (y : Srep.space.obj b),
      (κOf y).hom.fst =
        (Srep.objOf y).iso.hom ≫ eqToHom (hpt_gen (Srep.objOf y).snd) := by
    intro b y
    show (((Srep.objOf y).iso ≪≫ eqToIso (hpt_gen (Srep.objOf y).snd)).hom) = _
    simp [Iso.trans_hom]
  have hbij : ∀ b : Scheme.{u}ᵒᵖ,
      Function.Bijective ((pullback.lift β Srep.toBase hβcm).app b) := by
    intro b
    have hfst_app : ∀ y : Srep.space.obj b,
        (pullback.fst cm g).app b ((pullback.lift β Srep.toBase hβcm).app b y) =
          β.app b y := by
      intro y
      have h := pullback.lift_fst β Srep.toBase hβcm
      have h2 := congrArg (fun α => α.app b y) h
      exact h2
    have hsnd_app : ∀ y : Srep.space.obj b,
        (pullback.snd cm g).app b ((pullback.lift β Srep.toBase hβcm).app b y) =
          Srep.toBase.app b y := by
      intro y
      have h := pullback.lift_snd β Srep.toBase hβcm
      have h2 := congrArg (fun α => α.app b y) h
      exact h2
    have hpb_ext : ∀ {p q : (pullback cm g).obj b},
        (pullback.fst cm g).app b p = (pullback.fst cm g).app b q →
        (pullback.snd cm g).app b p = (pullback.snd cm g).app b q → p = q := by
      intro p q h1 h2
      have hcomp_fst : ∀ r : (pullback cm g).obj b,
          pullback.fst (cm.app b) (g.app b)
            ((pullbackComparison ((CategoryTheory.evaluation Scheme.{u}ᵒᵖ (Type u)).obj b) cm g) r) =
            (pullback.fst cm g).app b r := by
        intro r
        have h := pullbackComparison_comp_fst ((CategoryTheory.evaluation Scheme.{u}ᵒᵖ (Type u)).obj b) cm g
        have h2 := congrArg (fun α => α r) h
        exact h2
      have hcomp_snd : ∀ r : (pullback cm g).obj b,
          pullback.snd (cm.app b) (g.app b)
            ((pullbackComparison ((CategoryTheory.evaluation Scheme.{u}ᵒᵖ (Type u)).obj b) cm g) r) =
            (pullback.snd cm g).app b r := by
        intro r
        have h := pullbackComparison_comp_snd ((CategoryTheory.evaluation Scheme.{u}ᵒᵖ (Type u)).obj b) cm g
        have h2 := congrArg (fun α => α r) h
        exact h2
      have hcomp_eq : (pullbackComparison ((CategoryTheory.evaluation Scheme.{u}ᵒᵖ (Type u)).obj b) cm g) p =
          (pullbackComparison ((CategoryTheory.evaluation Scheme.{u}ᵒᵖ (Type u)).obj b) cm g) q := by
        have h3 : (Types.pullbackIsoPullback (cm.app b) (g.app b)).hom
              ((pullbackComparison ((CategoryTheory.evaluation Scheme.{u}ᵒᵖ (Type u)).obj b) cm g) p) =
            (Types.pullbackIsoPullback (cm.app b) (g.app b)).hom
              ((pullbackComparison ((CategoryTheory.evaluation Scheme.{u}ᵒᵖ (Type u)).obj b) cm g) q) := by
          apply Subtype.ext
          apply Prod.ext_iff.mpr
          constructor
          · rw [Types.pullbackIsoPullback_hom_fst, Types.pullbackIsoPullback_hom_fst,
              hcomp_fst, hcomp_fst]
            exact h1
          · rw [Types.pullbackIsoPullback_hom_snd, Types.pullbackIsoPullback_hom_snd,
              hcomp_snd, hcomp_snd]
            exact h2
        have h4 := congrArg (fun z => (Types.pullbackIsoPullback (cm.app b) (g.app b)).inv z) h3
        simpa using h4
      have h5 := congrArg
        (fun z => (asIso (pullbackComparison ((CategoryTheory.evaluation Scheme.{u}ᵒᵖ (Type u)).obj b) cm g)).inv z)
        hcomp_eq
      simpa using h5
    have hcmcond : ∀ y : Srep.space.obj b,
        cm.app b (β.app b y) = g.app b (Srep.toBase.app b y) := by
      intro y
      have h2 := congrArg (fun α => α.app b y) hβcm
      simpa using h2
    constructor
    · -- Injectivity: both points give an object isomorphic to the fixed `E`.
      intro y1 y2 h
      have hβ12 : β.app b y1 = β.app b y2 := by
        rw [← hfst_app y1, ← hfst_app y2, h]
      have hτ12 : Srep.toBase.app b y1 = Srep.toBase.app b y2 := by
        rw [← hsnd_app y1, ← hsnd_app y2, h]
      -- The iso from classification for the point `(β y1, toBase y1)`.
      obtain ⟨φ⟩ := (hcls_eq b ((TF b).obj (B.objOf (β.app b y1)))
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
          (Srep.toBase.app b y1).op).obj c)).mp (by
        have h1 : cls b ((TF b).obj (B.objOf (β.app b y1))) =
            cm.app b (β.app b y1) := (hcm b _).symm
        rw [h1, hcmcond y1, hgτ])
      let sτ : (schemeStack T').toSchPseudofunctor.obj ⟨b⟩ :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T') b).symm
          (Srep.toBase.app b y1)
      have hsτ : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T') b sτ =
          Srep.toBase.app b y1 := Equiv.apply_symm_apply _ _
      have hptτ : ((pointTrans W0.toSchPseudofunctor T' c.fst).app ⟨b⟩).toFunctor.obj sτ =
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
            (Srep.toBase.app b y1).op).obj c).fst) := by
        have hh := hpt_gen sτ
        rw [hsτ] at hh
        exact hh
      let E : CategoricalPullback (a0.app ⟨b⟩).toFunctor
          ((pointTrans W0.toSchPseudofunctor T' c.fst).app ⟨b⟩).toFunctor :=
        ⟨(B.objOf (β.app b y1)).fst, sτ,
          ((CategoricalPullback.π₁ _ _).mapIso φ) ≪≫ eqToIso hptτ.symm⟩
      have hEiso : E.iso.hom = φ.hom.fst ≫ eqToHom hptτ.symm := rfl
      have hkey : ∀ y : Srep.space.obj b, β.app b y = β.app b y1 →
          Srep.toBase.app b y = Srep.toBase.app b y1 →
          Nonempty (Srep.objOf y ≅ E) := by
        intro y hβy hτy
        obtain ⟨δ⟩ := B.pointOf_eq_iff.mp (show B.pointOf (dOf y) =
            B.pointOf (B.objOf (β.app b y1)) from by
          rw [← hβd y, hβy, B.pointOf_objOf])
        have hfst_eq : (Srep.objOf y).fst = (B.objOf (β.app b y1)).fst :=
          hdisc_eq (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U') δ.hom.fst)
        have hsnd_y : (Srep.objOf y).snd = sτ :=
          hdisc_eq ((SpaceRep.toBase_app Srep b y).symm.trans (hτy.trans hsτ.symm))
        have hδfst : δ.hom.fst = eqToHom hfst_eq := hdisc_hom δ.hom.fst
        haveI := hthin b
        have hthin_eq : ((TF b).map δ.hom) ≫ φ.hom ≫
            eqToHom (congrArg (fun τ => (TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
              f0 t τ.op).obj c) hτy.symm) = (κOf y).hom := Subsingleton.elim _ _
        have hthin_fst0 := congrArg (fun m => m.fst) hthin_eq
        simp only [CategoricalPullback.comp_fst, hTF_map_fst, heqToHom_fst] at hthin_fst0
        have hthin_fst : (a0.app ⟨b⟩).toFunctor.map δ.hom.fst ≫ φ.hom.fst ≫
            eqToHom (congrArg CategoricalPullback.fst
              (congrArg (fun τ => (TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
                f0 t τ.op).obj c) hτy.symm)) = (κOf y).hom.fst := hthin_fst0
        refine ⟨CategoricalPullback.mkIso (eqToIso hfst_eq) (eqToIso hsnd_y) ?_⟩
        have hgoal : (a0.app ⟨b⟩).toFunctor.map δ.hom.fst ≫ E.iso.hom =
            (Srep.objOf y).iso.hom ≫
              ((pointTrans W0.toSchPseudofunctor T' c.fst).app ⟨b⟩).toFunctor.map
                (eqToIso hsnd_y).hom := by
          calc (a0.app ⟨b⟩).toFunctor.map δ.hom.fst ≫ E.iso.hom
              = ((a0.app ⟨b⟩).toFunctor.map δ.hom.fst ≫ φ.hom.fst ≫
                  eqToHom (congrArg CategoricalPullback.fst
                    (congrArg (fun τ => (TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
                      f0 t τ.op).obj c) hτy.symm))) ≫
                eqToHom ((hpt_gen (Srep.objOf y).snd).symm.trans
                  (congrArg ((pointTrans W0.toSchPseudofunctor T' c.fst).app
                    ⟨b⟩).toFunctor.obj hsnd_y)) := by
                rw [hEiso]
                simp only [Category.assoc, eqToHom_trans]
            _ = (κOf y).hom.fst ≫
                eqToHom ((hpt_gen (Srep.objOf y).snd).symm.trans
                  (congrArg ((pointTrans W0.toSchPseudofunctor T' c.fst).app
                    ⟨b⟩).toFunctor.obj hsnd_y)) :=
                congrArg (· ≫ eqToHom ((hpt_gen (Srep.objOf y).snd).symm.trans
                  (congrArg ((pointTrans W0.toSchPseudofunctor T' c.fst).app
                    ⟨b⟩).toFunctor.obj hsnd_y))) hthin_fst
            _ = (Srep.objOf y).iso.hom ≫
                eqToHom (congrArg ((pointTrans W0.toSchPseudofunctor T' c.fst).app
                  ⟨b⟩).toFunctor.obj hsnd_y) := by
                rw [hκfst]
                exact (Category.assoc _ _ _).trans
                  (congrArg ((Srep.objOf y).iso.hom ≫ ·) (eqToHom_trans _ _))
            _ = (Srep.objOf y).iso.hom ≫
                ((pointTrans W0.toSchPseudofunctor T' c.fst).app ⟨b⟩).toFunctor.map
                  (eqToIso hsnd_y).hom := by
                simp [eqToHom_map]
        simp only [eqToIso.hom]
        rw [← hδfst]
        exact hgoal
      obtain ⟨ε1⟩ := hkey y1 rfl rfl
      obtain ⟨ε2⟩ := hkey y2 hβ12.symm hτ12.symm
      have hy : Srep.pointOf (Srep.objOf y1) = Srep.pointOf (Srep.objOf y2) :=
        Srep.pointOf_eq_iff.mpr ⟨ε1 ≪≫ ε2.symm⟩
      rwa [Srep.pointOf_objOf, Srep.pointOf_objOf] at hy
    · -- Surjectivity: build `E` from the pullback point and take its point.
      intro p
      set x := (pullback.fst cm g).app b p with hxdef
      set τ := (pullback.snd cm g).app b p with hτdef
      have hp : cm.app b x = g.app b τ := by
        have hc : pullback.fst cm g ≫ cm = pullback.snd cm g ≫ g := pullback.condition
        have h2 := congrArg (fun α => α.app b p) hc
        simpa [hxdef, hτdef] using h2
      obtain ⟨φ⟩ := (hcls_eq b ((TF b).obj (B.objOf x))
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t τ.op).obj c)).mp (by
        have h1 : cls b ((TF b).obj (B.objOf x)) = cm.app b x := (hcm b _).symm
        rw [h1, hp, hgτ])
      let sτ : (schemeStack T').toSchPseudofunctor.obj ⟨b⟩ :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T') b).symm τ
      have hsτ : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T') b sτ = τ :=
        Equiv.apply_symm_apply _ _
      have hptτ : ((pointTrans W0.toSchPseudofunctor T' c.fst).app ⟨b⟩).toFunctor.obj sτ =
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t τ.op).obj c).fst) := by
        have hh := hpt_gen sτ
        rw [hsτ] at hh
        exact hh
      let E : CategoricalPullback (a0.app ⟨b⟩).toFunctor
          ((pointTrans W0.toSchPseudofunctor T' c.fst).app ⟨b⟩).toFunctor :=
        ⟨(B.objOf x).fst, sτ,
          ((CategoricalPullback.π₁ _ _).mapIso φ) ≪≫ eqToIso hptτ.symm⟩
      have hEiso : E.iso.hom = φ.hom.fst ≫ eqToHom hptτ.symm := rfl
      refine ⟨Srep.pointOf E, ?_⟩
      obtain ⟨ε⟩ := Srep.pointOf_eq_iff.mp (show Srep.pointOf (Srep.objOf (Srep.pointOf E)) =
          Srep.pointOf E from Srep.pointOf_objOf _)
      have hsnd_ε : (Srep.objOf (Srep.pointOf E)).snd = sτ :=
        hdisc_eq (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T') ε.hom.snd)
      have hfst_ε : (Srep.objOf (Srep.pointOf E)).fst = (B.objOf x).fst :=
        hdisc_eq (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U') ε.hom.fst)
      have hτy : Srep.toBase.app b (Srep.pointOf E) = τ := by
        rw [SpaceRep.toBase_app, hsnd_ε, hsτ]
      have hβy : β.app b (Srep.pointOf E) = x := by
        rw [hβd, ← B.pointOf_objOf x]
        apply B.pointOf_eq_iff.mpr
        have hsnd_eq : (dOf (Srep.pointOf E)).snd = (B.objOf x).snd := by
          have h1 := hdisc_eq (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T)
            φ.hom.snd)
          rw [hdOf_snd, hτy]
          exact h1.symm
        refine ⟨CategoricalPullback.mkIso (eqToIso hfst_ε) (eqToIso hsnd_eq) ?_⟩
        -- The comparison iso in the `f0` fibre, via `κOf` and `φ`.
        let ψ : (TF b).obj (dOf (Srep.pointOf E)) ≅ (TF b).obj (B.objOf x) :=
          (κOf _) ≪≫ eqToIso (congrArg (fun τ' =>
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t τ'.op).obj c) hτy) ≪≫
            φ.symm
        have hψsnd : ψ.hom.snd = (eqToIso hsnd_eq).hom := Discrete.hom_eq
        have hφinv : φ.inv.fst ≫ φ.hom.fst = 𝟙 _ :=
          congrArg (fun m => m.fst) φ.inv_hom_id
        have hεfst : ε.hom.fst = eqToHom hfst_ε := hdisc_hom _
        have hεw : (a0.app ⟨b⟩).toFunctor.map ε.hom.fst ≫ φ.hom.fst =
            (Srep.objOf (Srep.pointOf E)).iso.hom ≫
              eqToHom ((congrArg ((pointTrans W0.toSchPseudofunctor T' c.fst).app
                ⟨b⟩).toFunctor.obj hsnd_ε).trans hptτ) := by
          have hεw0 := ε.hom.w
          rw [hEiso] at hεw0
          have hεsnd : ε.hom.snd = eqToHom hsnd_ε := hdisc_hom _
          rw [hεsnd, eqToHom_map] at hεw0
          have h := congrArg (· ≫ eqToHom hptτ) hεw0
          simp only [Category.assoc, eqToHom_trans] at h
          rw [proof_irrel (hptτ.symm.trans hptτ) rfl] at h
          simp only [eqToHom_refl, CategoryTheory.Category.comp_id] at h
          exact h
        have hψfst : ψ.hom.fst = (a0.app ⟨b⟩).toFunctor.map ε.hom.fst := by
          haveI : IsIso φ.hom.fst := inferInstanceAs (IsIso ((CategoricalPullback.π₁
            (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).mapIso φ).hom)
          apply (CategoryTheory.cancel_mono φ.hom.fst).mp
          calc ψ.hom.fst ≫ φ.hom.fst
              = (Srep.objOf (Srep.pointOf E)).iso.hom ≫
                  eqToHom (hpt_gen (Srep.objOf (Srep.pointOf E)).snd) ≫
                  eqToHom (congrArg CategoricalPullback.fst
                    (congrArg (fun τ' => (TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
                      f0 t τ'.op).obj c) hτy)) := by
                show (((κOf _) ≪≫ eqToIso (congrArg (fun τ' =>
                    (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t τ'.op).obj c)
                    hτy) ≪≫ φ.symm).hom.fst) ≫ φ.hom.fst = _
                simp only [Iso.trans_hom, Iso.symm_hom, CategoricalPullback.comp_fst,
                  hκfst, eqToIso.hom, heqToHom_fst]
                exact ((Category.assoc _ _ _).trans
                  (congrArg _ (Category.assoc _ _ _))).trans
                  (((congrArg _ (congrArg _ hφinv)).trans
                    (congrArg _ (CategoryTheory.Category.comp_id _))).trans
                    (Category.assoc _ _ _))
            _ = (a0.app ⟨b⟩).toFunctor.map ε.hom.fst ≫ φ.hom.fst :=
                (congrArg ((Srep.objOf (Srep.pointOf E)).iso.hom ≫ ·)
                  (eqToHom_trans _ _)).trans hεw.symm
        have hψw := ψ.hom.w
        rw [hψfst, hψsnd] at hψw
        simp only [eqToIso.hom]
        rw [← hεfst]
        exact hψw
      exact hpb_ext (by rw [hfst_app, hβy]) (by rw [hsnd_app, hτy])
  haveI : ∀ b : Scheme.{u}ᵒᵖ, IsIso ((pullback.lift β Srep.toBase hβcm).app b) :=
    fun b => (CategoryTheory.isIso_iff_bijective _).mpr (hbij b)
  exact CategoryTheory.NatIso.isIso_of_isIso_app _

end HodgeAtoms.Stack
