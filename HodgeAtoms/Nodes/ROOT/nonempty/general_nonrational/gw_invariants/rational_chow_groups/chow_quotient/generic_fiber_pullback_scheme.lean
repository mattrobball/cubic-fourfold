module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_aux
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_stack_glue_objects
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_surj_rep_of_summands
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_surjective_geom_point_lift
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.two_cartesian_etale_chart
import StacksFrontier.AlgebraicGeometry.Descent.FrobeniusColimitTwoGeneratorColimVect

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Over any base scheme `B`, the 2-fibre product of a morphism
`q : W ⟶ V` that is representable by algebraic spaces with finite
scheme base changes along a representable étale chart `aV : U_V ⟶ V`
is represented by a reduced scheme finite over `U_V`, with its
2-Cartesian projection to `W`.
Step of `genericFibrePullbackChart`: representability gives the finite
scheme and the Cartesian square; reducedness is étale-local (the
projection to `W` is representable étale by base change). -/
@[blueprint "stack_generic_fiber_pullback_scheme"]
theorem genericFibrePullbackScheme {B : Scheme.{u}}
    {S : StackOver B}
    (W : IntegralClosedSubstack S) (V : StackOver B)
    (q : StackOver.Hom (W.W.toStackOver S) V)
    (hfin : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      q.left)
    (U_V : Scheme.{u})
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.X)
    (haVet : IsRepresentableWith (HoldsViaSome @Etale) aV) :
    ∃ (U_W : Scheme.{u}) (h : U_W ⟶ U_V)
      (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack),
      AlgebraicGeometry.IsReduced U_W ∧ IsFinite h ∧
      IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV := by
  obtain ⟨-, -, hrep⟩ := hfin
  obtain ⟨R, U_W, e, hfinU⟩ := hrep U_V aV
  let h : U_W ⟶ U_V := yoneda.preimage (e.hom ≫ R.toBase)
  let φ : (schemeStack U_W).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} q.left aV :=
    (HodgeAtoms.Stack.ofPresheafHom e.hom :
      (schemeStack U_W).toSchPseudofunctor ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) ≫
    R.bicategoricalEquivalence.hom
  let aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack :=
    φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV
  have hh_yoneda : e.hom ≫ R.toBase = yoneda.map h := (yoneda.map_preimage _).symm
  have hcomm_app : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ U_W),
      ((R.equiv b).obj ⟨⟨e.hom.app b x⟩⟩).snd = ⟨⟨x ≫ h⟩⟩ := fun b x =>
    pt_injective (congrArg (fun φ : yoneda.obj U_W ⟶ yoneda.obj U_V => φ.app b x) hh_yoneda)
  have subDisc : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩}
      (m n : x ⟶ y), m = n := by
    intro P b x y m n
    rcases m with ⟨hm⟩; rcases n with ⟨hn⟩; rfl
  have thinUV : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x y : (schemeStack U_V).toSchPseudofunctor.obj b) (k l : x ⟶ y), k = l := by
    intro b x y k l
    let x' : ULift.{u + 1} (Discrete ((yoneda.obj U_V).obj b.as)) := x
    let y' : ULift.{u + 1} (Discrete ((yoneda.obj U_V).obj b.as)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
  have hθ : φ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV ≅
      HodgeAtoms.schemeStackMap h := by
    refine Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => eqToIso (hcomm_app b.as x.down.as))
        (fun {x y} k => subDisc _ _))) ?_
    intro b b' m
    ext x
    exact thinUV _ _ _ _ _
  let can := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q.left aV
  let wcan : φ ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV ≫ q.left) ≅
      φ ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV ≫ aV) :=
    { hom := Bicategory.whiskerLeft φ can.hom
      inv := Bicategory.whiskerLeft φ can.inv
      hom_inv_id := by simp [← Bicategory.whiskerLeft_comp, can.hom_inv_id]
      inv_hom_id := by simp [← Bicategory.whiskerLeft_comp, can.inv_hom_id] }
  let aV' : (schemeStack U_V).toSchPseudofunctor ⟶ V.X.toSchPseudofunctor := aV
  let wsnd : (φ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV) ≫ aV' ≅
      HodgeAtoms.schemeStackMap h ≫ aV' :=
    { hom := Bicategory.whiskerRight hθ.hom aV'
      inv := Bicategory.whiskerRight hθ.inv aV'
      hom_inv_id := by simp [← Bicategory.comp_whiskerRight, hθ.hom_inv_id]
      inv_hom_id := by simp [← Bicategory.comp_whiskerRight, hθ.inv_hom_id] }
  let hcomm : (show (schemeStack U_W).toSchPseudofunctor ⟶
        W.W.toStack.toSchPseudofunctor from aW) ≫ q.left ≅
      HodgeAtoms.schemeStackMap h ≫ aV :=
    Bicategory.associator φ _ _ ≪≫ wcan ≪≫
      (Bicategory.associator φ _ _).symm ≪≫ wsnd
  have hθ_app : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (schemeStack U_W).toSchPseudofunctor.obj ⟨b⟩),
      (hθ.hom.as.app ⟨b⟩).toNatTrans.app x = eqToHom (hcomm_app b x.down.as) :=
    fun b x => thinUV ⟨b⟩ _ _ _ _
  have hcan_app : ∀ (b : Scheme.{u}ᵒᵖ)
      (t : (TauCeti.Stack.twoFiberProduct.{u + 1, u} q.left aV).obj ⟨b⟩),
      ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q.left aV).hom.as.app ⟨b⟩).toNatTrans.app t =
        t.iso.hom :=
    fun b t => rfl
  have htrans : ∀ {F G : SchPseudofunctor.{u}} {η θ ι : F ⟶ G}
      (e1 : η ≅ θ) (e2 : θ ≅ ι) (b : Scheme.{u}ᵒᵖ) (z : F.obj ⟨b⟩),
      ((e1 ≪≫ e2).hom.as.app ⟨b⟩).toNatTrans.app z =
        ((e1.hom.as.app ⟨b⟩).toNatTrans.app z) ≫
          ((e2.hom.as.app ⟨b⟩).toNatTrans.app z) :=
    fun e1 e2 b z => rfl
  have e1 : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ U_W),
      ((Bicategory.associator φ
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV) q.left).hom.as.app
        ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩ = 𝟙 _ :=
    fun b x => rfl
  have e2 : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ U_W),
      (wcan.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩ =
        ((R.equiv b).obj ⟨⟨e.hom.app b x⟩⟩).iso.hom :=
    fun b x => rfl
  have e3 : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ U_W),
      (((Bicategory.associator φ
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV) aV).symm).hom.as.app
        ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩ = 𝟙 _ :=
    fun b x => rfl
  have e4 : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ U_W),
      (wsnd.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩ =
        (aV.app ⟨b⟩).toFunctor.map (eqToHom (hcomm_app b x)) :=
    fun b x => congrArg (aV.app ⟨b⟩).toFunctor.map (hθ_app b ⟨⟨x⟩⟩)
  have hcomm_formula : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ U_W),
      (hcomm.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩ =
        ((R.equiv b).obj ⟨⟨e.hom.app b x⟩⟩).iso.hom ≫
          (aV.app ⟨b⟩).toFunctor.map (eqToHom (hcomm_app b x)) := by
    intro b x
    change (((Bicategory.associator φ _ _ ≪≫ wcan ≪≫
      (Bicategory.associator φ _ _).symm ≪≫ wsnd).hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩) = _
    repeat erw [htrans]
    erw [e1, e2, e3, e4, Category.id_comp, Category.id_comp] <;> rfl
  have eqDisc : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩}
      (m : x ⟶ y), x = y := by
    intro P b x y m
    rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
    obtain rfl : x = y := Discrete.eq_of_hom m; rfl
  have hφapp : ∀ b : Scheme.{u}ᵒᵖ, (φ.app ⟨b⟩).toFunctor.IsEquivalence := by
    intro b
    let ePS : (schemeStack U_W).toSchPseudofunctor ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
      HodgeAtoms.Stack.ofPresheafHom e.hom
    let eInvPS : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶
        (schemeStack U_W).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom e.inv
    let eEquiv : CategoryTheory.Equivalence.{u, u}
        ((schemeStack U_W).toSchPseudofunctor.obj ⟨b⟩)
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) :=
      CategoryTheory.Equivalence.mk
        (ePS.app ⟨b⟩).toFunctor
        (eInvPS.app ⟨b⟩).toFunctor
        (NatIso.ofComponents
          (fun x => eqToIso (by
            cases x with | up x => cases x with | mk x =>
            change ULift.up (Discrete.mk x) =
              ULift.up (Discrete.mk (e.inv.app b (e.hom.app b x)))
            have hh := congrArg
              (fun φ : yoneda.obj U_W ⟶ yoneda.obj U_W => φ.app b x) e.hom_inv_id
            exact congrArg (fun y => ULift.up (Discrete.mk y)) hh.symm))
          (fun _ => subDisc _ _))
        (NatIso.ofComponents
          (fun x => eqToIso (by
            cases x with | up x => cases x with | mk x =>
            change ULift.up (Discrete.mk (e.hom.app b (e.inv.app b x))) =
              ULift.up (Discrete.mk x)
            have hh := congrArg
              (fun φ : R.space ⟶ R.space => φ.app b x) e.inv_hom_id
            exact congrArg (fun y => ULift.up (Discrete.mk y)) hh))
          (fun _ => subDisc _ _))
    haveI := R.isEquivalence b
    have hcomp : (φ.app ⟨b⟩).toFunctor = (ePS.app ⟨b⟩).toFunctor ⋙ R.equiv b := rfl
    rw [hcomp]
    exact (eEquiv.trans (R.equiv b).asEquivalence).isEquivalence_functor
  have hsq : IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV := by
    refine ⟨{
      isGroupoidValued_source := W.W.toStack.isGroupoid,
      isGroupoidValued_target := V.X.isGroupoid,
      isGroupoidValued_base := (schemeStack U_V).isGroupoid,
      apex := (schemeStack U_W).toSchPseudofunctor,
      fst := aW,
      snd := HodgeAtoms.schemeStackMap h,
      comm := hcomm,
      isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
    let S : CategoryTheory.Limits.CategoricalPullback.CatCommSqOver (q.left.app ⟨b⟩).toFunctor
        (aV.app ⟨b⟩).toFunctor ((schemeStack U_W).toSchPseudofunctor.obj ⟨b⟩) :=
      { fst := (aW.app ⟨b⟩).toFunctor
        snd := ((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor
        iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcomm ⟨b⟩) }
    let S₁ : CategoryTheory.Limits.CategoricalPullback.CatCommSqOver (q.left.app ⟨b⟩).toFunctor
        (aV.app ⟨b⟩).toFunctor
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q.left aV).obj ⟨b⟩) :=
      { fst := ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV).app ⟨b⟩).toFunctor
        snd := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV).app ⟨b⟩).toFunctor
        iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q.left aV) ⟨b⟩) }
    have hSiso : ∀ z : (schemeStack U_W).toSchPseudofunctor.obj ⟨b⟩,
        S.iso.hom.app z = (hcomm.hom.as.app ⟨b⟩).toNatTrans.app z := fun z => by
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcomm ⟨b⟩)).hom.app z = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    haveI : (φ.app ⟨b⟩).toFunctor.IsEquivalence := hφapp b
    let θfst : S.fst.comp (𝟭 _) ≅ (φ.app ⟨b⟩).toFunctor.comp S₁.fst :=
      NatIso.ofComponents (fun x => eqToIso rfl)
        (fun {x y} k => by obtain rfl := eqDisc k; rw [subDisc k (𝟙 x)]; have hF : (S.fst.comp (𝟭 _)).map (𝟙 x) = 𝟙 _ := CategoryTheory.Functor.map_id _ _; have hG : ((φ.app ⟨b⟩).toFunctor.comp S₁.fst).map (𝟙 x) = 𝟙 _ := CategoryTheory.Functor.map_id _ _; rw [hF, hG, Category.id_comp, Category.comp_id])
    let θsnd : S.snd.comp (𝟭 _) ≅ (φ.app ⟨b⟩).toFunctor.comp S₁.snd :=
      NatIso.ofComponents (fun x => eqToIso (hcomm_app b x.down.as).symm)
        (fun {x y} k => by obtain rfl := eqDisc k; rw [subDisc k (𝟙 x)]; exact (Category.id_comp _).trans (Category.comp_id _).symm)
    let θF : (q.left.app ⟨b⟩).toFunctor.comp (𝟭 _) ≅
        (𝟭 _).comp (q.left.app ⟨b⟩).toFunctor :=
      NatIso.ofComponents (fun x => Iso.refl _)
        (fun {x y} k => (Category.comp_id _).trans (Category.id_comp _).symm)
    let θG : (aV.app ⟨b⟩).toFunctor.comp (𝟭 _) ≅
        (𝟭 _).comp (aV.app ⟨b⟩).toFunctor :=
      NatIso.ofComponents (fun x => Iso.refl _)
        (fun {x y} k => (Category.comp_id _).trans (Category.id_comp _).symm)
    have hθF_hom : ∀ z, θF.hom.app z = 𝟙 _ := fun z => rfl
    have hθG_hom : ∀ z, θG.hom.app z = 𝟙 _ := fun z => rfl
    apply Stacks.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.isEquivalence_of_cube_of_isEquivalence
      S S₁ (φ.app ⟨b⟩).toFunctor (𝟭 _) (𝟭 _) (𝟭 _) θfst θsnd θF θG
    · intro x
      rcases x with ⟨⟨x0⟩⟩
      have hθsnd_hom : θsnd.hom.app ⟨⟨x0⟩⟩ = eqToHom (hcomm_app b x0).symm := rfl
      have hθfst_hom : θfst.hom.app ⟨⟨x0⟩⟩ = 𝟙 _ := rfl
      erw [hSiso, hcomm_formula b x0, hθfst_hom, hθsnd_hom, hθF_hom, hθG_hom]
      erw [CategoryTheory.Functor.id_map, Category.id_comp, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.assoc, ← CategoryTheory.Functor.map_comp, eqToHom_trans]
      erw [show (hcomm_app b x0).trans (hcomm_app b x0).symm = rfl from rfl,
        eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      have hφobj : (φ.app ⟨b⟩).toFunctor.obj ⟨⟨x0⟩⟩ =
          (R.equiv b).obj ⟨⟨e.hom.app b x0⟩⟩ :=
        SpaceRep.bicategoricalEquivalence_hom_app_obj R b ⟨⟨e.hom.app b x0⟩⟩
      have hS₁ : S₁.iso.hom.app ((φ.app ⟨b⟩).toFunctor.obj ⟨⟨x0⟩⟩) =
          (((φ.app ⟨b⟩).toFunctor.obj ⟨⟨x0⟩⟩).iso).hom := by
        change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q.left aV) ⟨b⟩)).hom.app _ = _
        rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        exact hcan_app b _
      rw [hS₁]
      congr
    · exact (stackTwoFibreProductCartesianSquare q.left aV).isEquivalence b
  have haW : IsRepresentableWith (HoldsViaSome @Etale) aW :=
    isRepresentableWith_etale_of_twoCartesian h q.left aW aV haVet hsq
  refine ⟨U_W, h, aW, ?_, hfinU, hsq⟩
  classical
  obtain ⟨U_at, p_at, hp_et, hp_surj⟩ := W.etaleAtlas_exists
  let Ufam : Bool → Scheme.{u} := fun b => cond b U_at U_W
  let qfam : ∀ i, (schemeStack (Ufam i)).toSchPseudofunctor.StrongTrans
      W.W.toStack.toSchPseudofunctor :=
    fun i => Bool.rec (motive := fun b =>
      (schemeStack (Ufam b)).toSchPseudofunctor.StrongTrans
        W.W.toStack.toSchPseudofunctor) aW p_at i
  have hEt_fam : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (qfam i) := by
    intro i
    cases i with
    | false => exact haW
    | true => exact hp_et
  obtain ⟨x₀, hx₀⟩ := coproduct_glueObjects_of_stack W.W.toStack Ufam
    (fun i => (StackInGroupoids.yonedaEquiv (Ufam i) W.W.toStack).functor.obj (qfam i))
  let qσS : (schemeStack (∐ Ufam)).toSchPseudofunctor.StrongTrans
      W.W.toStack.toSchPseudofunctor :=
    (StackInGroupoids.yonedaEquiv (∐ Ufam) W.W.toStack).inverse.obj x₀
  have hcompat : ∀ i, Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack (Ufam i)).toSchPseudofunctor)
      (G := W.W.toStack.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι Ufam i)) qσS)
      (qfam i)) := by
    intro i
    obtain ⟨i₁⟩ := eval_vcomp_schemeStackMap (Limits.Sigma.ι Ufam i) qσS
    obtain ⟨i₂⟩ := hx₀ i
    exact ⟨(StackInGroupoids.yonedaEquiv (Ufam i) W.W.toStack).fullyFaithfulFunctor.preimageIso
      (i₁ ≪≫ (W.W.toStack.toSchPseudofunctor.map
          (Limits.Sigma.ι Ufam i).op.toLoc).toFunctor.mapIso
        ((StackInGroupoids.yonedaEquiv (∐ Ufam) W.W.toStack).counitIso.app x₀) ≪≫ i₂)⟩
  have hEtσ : IsRepresentableWith (HoldsViaSome @Etale) qσS :=
    coproduct_etaleRep_of_summands W.W.toStack Ufam qfam qσS hcompat hEt_fam
  have hSurjσ : IsRepresentableWith (HoldsViaSome @Surjective) qσS := by
    refine coproduct_surjRep_of_summands W.W.toStack Ufam qfam qσS hcompat ?_ ?_
    · intro i
      obtain ⟨hC, hX, hrep⟩ := hEt_fam i
      refine ⟨hC, hX, fun T t => ?_⟩
      obtain ⟨R', hR⟩ := hrep T t
      obtain ⟨π, -⟩ := hR
      exact ⟨R', ⟨π, trivial⟩⟩
    · intro K' _ _ x
      let t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K')))
          W.W.toStack :=
        (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K')) W.W.toStack).inverse.obj x
      obtain ⟨y, ⟨hy⟩⟩ := etaleSurjective_geomPointLift p_at hp_et hp_surj K' t
      let a : Spec (CommRingCat.of K') ⟶ U_at :=
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U_at)
          (op (Spec (CommRingCat.of K')))
          ((StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K'))
            (schemeStack U_at)).functor.obj y)
      have hEq : (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K') ⟶ U_at))
          from ⟨⟨a⟩⟩) =
          (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K'))
            (schemeStack U_at)).functor.obj y :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U_at)
          (op (Spec (CommRingCat.of K')))).symm_apply_apply _
      have e2 : ((p_at.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj
            ((StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K'))
              (schemeStack U_at)).functor.obj y)) ≅ x :=
        (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K'))
          W.W.toStack).functor.mapIso hy ≪≫
          (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K'))
            W.W.toStack).counitIso.app x
      exact ⟨true, a, ⟨eqToIso (congrArg
        ((p_at.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj) hEq) ≪≫ e2⟩⟩
  have hredCop : AlgebraicGeometry.IsReduced (∐ Ufam) :=
    W.etaleAtlases_reduced (∐ Ufam) qσS hEtσ hSurjσ
  haveI : AlgebraicGeometry.IsReduced (∐ Ufam) := hredCop
  have hιP : IsOpenImmersion (Limits.Sigma.ι Ufam false) := by
    rw [← sigmaOpenCover_f Ufam false]
    exact (sigmaOpenCover Ufam).map_prop false
  haveI : IsOpenImmersion (Limits.Sigma.ι Ufam false) := hιP
  exact isReduced_of_isOpenImmersion (Limits.Sigma.ι Ufam false)

end HodgeAtoms.Stack
