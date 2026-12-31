module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.etale_atlas_fppf_descent
import HodgeAtoms.Nodes.«def».stack_layer.pure_dim_fppf_descent
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

/-! # Flatness and pure relative dimension of morphisms of stacks descend along covers -/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- The morphism of schemes under a section of the stack of a scheme. -/
local notation "pt" s:max => Pseudofunctor.ofPresheaf.objEquiv _ s

/-- A cell whose comparison functor is an equivalence on every scheme makes a square
2-Cartesian. -/
@[blueprint "is_two_cartesian_of_lift_is_equivalence"]
theorem isTwoCartesian_of_lift_isEquivalence {A B C D : StackInGroupoids.{u}}
    (top : StackInGroupoids.Hom A B) (left : StackInGroupoids.Hom A C)
    (right : StackInGroupoids.Hom B D) (bottom : StackInGroupoids.Hom C D)
    (cell : @Iso (A.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (top.vcomp right) (left.vcomp bottom))
    (h : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
        right bottom top left cell).app ⟨b⟩).toFunctor.IsEquivalence) :
    IsTwoCartesian top left right bottom := by
  refine ⟨{ isGroupoidValued_source := B.isGroupoid
            isGroupoidValued_target := D.isGroupoid
            isGroupoidValued_base := C.isGroupoid
            apex := A.toSchPseudofunctor
            fst := top
            snd := left
            comm := cell
            isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  have hi : Pseudofunctor.StrongTrans.isoApp cell ⟨b⟩ =
      Iso.mk (cell.hom.as.app ⟨b⟩) (cell.inv.as.app ⟨b⟩)
        (congrArg (fun m => m.as.app ⟨b⟩) cell.hom_inv_id)
        (congrArg (fun m => m.as.app ⟨b⟩) cell.inv_hom_id) := by
    apply Iso.ext
    exact Pseudofunctor.StrongTrans.isoApp_hom _ _
  rw [hi]
  exact h b

/-- Base change of a 2-Cartesian square along a morphism of schemes over the target. -/
theorem exists_isTwoCartesian_baseChange
    {X A Y B : StackInGroupoids.{u}} {k : StackInGroupoids.Hom X A}
    {j : StackInGroupoids.Hom X Y} {f : StackInGroupoids.Hom A B} {t : StackInGroupoids.Hom Y B}
    (hsq : IsTwoCartesian k j f t) {T W : Scheme.{u}} (g : W ⟶ T)
    (s : StackInGroupoids.Hom (schemeStack T) B) (y : StackInGroupoids.Hom (schemeStack W) Y)
    (α : @Iso ((schemeStack W).toSchPseudofunctor ⟶ B.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (y.vcomp t) ((schemeStackMap g).vcomp s)) :
    ∃ Φ : StackInGroupoids.Hom (twoFibreProductStack j y) (twoFibreProductStack f s),
      IsTwoCartesian Φ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j y)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s) (schemeStackMap g) := by
  obtain ⟨θ, hθ⟩ : ∃ θ :
        ((show X.toSchPseudofunctor ⟶ A.toSchPseudofunctor from k) ≫
          (show A.toSchPseudofunctor ⟶ B.toSchPseudofunctor from f)) ≅
        ((show X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from j) ≫
          (show Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor from t)),
      ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
        ((twoFibreProductLift.{u, u + 1, u, u + 1} f t k j θ).app b).toFunctor.IsEquivalence := by
    obtain ⟨Q, hapex, hfst, hsnd⟩ := hsq
    exact ⟨_, twoCartesianSquareAt_lift_app_isEquivalence Q k j hapex hfst hsnd⟩
  have := A.isGroupoid
  have := B.isGroupoid
  let Fj := twoFibreProductStack j y
  let F := twoFibreProductStack f s
  let p : Fj.toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} j y
  let q : Fj.toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j y
  let cell : (p ≫ (show X.toSchPseudofunctor ⟶ A.toSchPseudofunctor from k)) ≫
        (show A.toSchPseudofunctor ⟶ B.toSchPseudofunctor from f) ≅
      (q ≫ (show (schemeStack W).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor from
          schemeStackMap g)) ≫
        (show (schemeStack T).toSchPseudofunctor ⟶ B.toSchPseudofunctor from s) :=
    α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso p θ ≪≫ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} j y)
        (show Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor from t) ≪≫
      α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso q α ≪≫ (α_ _ _ _).symm
  let Φ : Fj.toSchPseudofunctor.StrongTrans F.toSchPseudofunctor :=
    twoFibreProductLift.{u, u + 1, u, u + 1} f s (p ≫ k)
      (q ≫ (show (schemeStack W).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor from
        schemeStackMap g)) cell
  let cell₂ := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f s (p ≫ k)
      (q ≫ (show (schemeStack W).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor from
        schemeStackMap g)) cell
  refine ⟨Φ, isTwoCartesian_of_lift_isEquivalence Φ q
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s) (schemeStackMap g) cell₂ ?_⟩
  rintro ⟨V⟩
  have hΦ : ∀ c : Fj.toSchPseudofunctor.obj ⟨op V⟩,
      ((Φ.app ⟨op V⟩).toFunctor.obj c).iso.hom =
        (θ.hom.as.app ⟨op V⟩).toNatTrans.app c.fst ≫
          (t.app ⟨op V⟩).toFunctor.map c.iso.hom ≫
            (α.hom.as.app ⟨op V⟩).toNatTrans.app c.snd := by
    intro c
    change (cell.hom.as.app ⟨op V⟩).toNatTrans.app c = _
    simp [cell, p, q, twoFibreProductComm]
    erw [Category.comp_id]
    rfl
  have subT : ∀ (x x' : (schemeStack T).toSchPseudofunctor.obj ⟨op V⟩),
      Subsingleton (x ⟶ x') := fun x x' =>
    (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj T) ⟨op V⟩).subsingleton x x'
  have subW : ∀ (x x' : (schemeStack W).toSchPseudofunctor.obj ⟨op V⟩),
      Subsingleton (x ⟶ x') := fun x x' =>
    (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj W) ⟨op V⟩).subsingleton x x'
  have natα : ∀ {v v' : (schemeStack W).toSchPseudofunctor.obj ⟨op V⟩} (σ : v ⟶ v'),
      (t.app ⟨op V⟩).toFunctor.map ((y.app ⟨op V⟩).toFunctor.map σ) ≫
          (α.hom.as.app ⟨op V⟩).toNatTrans.app v' =
        (α.hom.as.app ⟨op V⟩).toNatTrans.app v ≫
          (s.app ⟨op V⟩).toFunctor.map (((schemeStackMap g).app ⟨op V⟩).toFunctor.map σ) :=
    fun σ => (α.hom.as.app ⟨op V⟩).toNatTrans.naturality σ
  let L := ((twoFibreProductLift.{u, u + 1, u, u + 1} f t k j θ).app ⟨op V⟩).toFunctor
  have : L.IsEquivalence := hθ ⟨op V⟩
  let M := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s) (schemeStackMap g) Φ q cell₂).app
      ⟨op V⟩).toFunctor
  change M.IsEquivalence
  have faithful : M.Faithful := by
    refine ⟨fun {c c'} m m' h => ?_⟩
    have hs : m.snd = m'.snd := (subW _ _).elim _ _
    have hk : (k.app ⟨op V⟩).toFunctor.map m.fst = (k.app ⟨op V⟩).toFunctor.map m'.fst :=
      congrArg (fun x => x.fst.fst) h
    have hj : (j.app ⟨op V⟩).toFunctor.map m.fst = (j.app ⟨op V⟩).toFunctor.map m'.fst := by
      have h₁ := m.w
      have h₂ := m'.w
      rw [hs] at h₁
      exact (cancel_mono c'.iso.hom).1 (h₁.trans h₂.symm)
    refine CategoricalPullback.hom_ext (L.map_injective ?_) hs
    exact CategoricalPullback.hom_ext hk hj
  have full : M.Full := by
    refine ⟨fun {c c'} n => ?_⟩
    let σ : c.snd ⟶ c'.snd := n.snd
    have hn : (f.app ⟨op V⟩).toFunctor.map n.fst.fst ≫
          ((Φ.app ⟨op V⟩).toFunctor.obj c').iso.hom =
        ((Φ.app ⟨op V⟩).toFunctor.obj c).iso.hom ≫
          (s.app ⟨op V⟩).toFunctor.map n.fst.snd := n.fst.w
    have hs : n.fst.snd = ((schemeStackMap g).app ⟨op V⟩).toFunctor.map σ := (subT _ _).elim _ _
    rw [hΦ, hΦ, hs, Category.assoc, Category.assoc, ← natα] at hn
    simp only [← Category.assoc] at hn
    rw [cancel_mono] at hn
    let γ : (j.app ⟨op V⟩).toFunctor.obj c.fst ⟶ (j.app ⟨op V⟩).toFunctor.obj c'.fst :=
      c.iso.hom ≫ (y.app ⟨op V⟩).toFunctor.map σ ≫ c'.iso.inv
    have hγ : (t.app ⟨op V⟩).toFunctor.map γ ≫ (t.app ⟨op V⟩).toFunctor.map c'.iso.hom =
        (t.app ⟨op V⟩).toFunctor.map c.iso.hom ≫
          (t.app ⟨op V⟩).toFunctor.map ((y.app ⟨op V⟩).toFunctor.map σ) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ (by simp only [γ, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    let n' : L.obj c.fst ⟶ L.obj c'.fst :=
      { fst := n.fst.fst
        snd := γ
        w := by
          change (f.app ⟨op V⟩).toFunctor.map n.fst.fst ≫
              (θ.hom.as.app ⟨op V⟩).toNatTrans.app c'.fst =
            (θ.hom.as.app ⟨op V⟩).toNatTrans.app c.fst ≫ (t.app ⟨op V⟩).toFunctor.map γ
          rw [← cancel_mono ((t.app ⟨op V⟩).toFunctor.map c'.iso.hom), Category.assoc,
            Category.assoc, hγ]
          simpa only [Category.assoc] using hn }
    have h₁ : (k.app ⟨op V⟩).toFunctor.map (L.preimage n') = n.fst.fst :=
      congrArg CategoricalPullback.Hom.fst (L.map_preimage n')
    have h₂ : (j.app ⟨op V⟩).toFunctor.map (L.preimage n') = γ :=
      congrArg CategoricalPullback.Hom.snd (L.map_preimage n')
    let μ : c ⟶ c' :=
      { fst := L.preimage n'
        snd := σ
        w := by
          change (j.app ⟨op V⟩).toFunctor.map (L.preimage n') ≫ c'.iso.hom =
            c.iso.hom ≫ (y.app ⟨op V⟩).toFunctor.map σ
          rw [h₂]
          simp only [γ, Category.assoc, Iso.inv_hom_id, Category.comp_id] }
    refine ⟨μ, CategoricalPullback.hom_ext (CategoricalPullback.hom_ext h₁ ?_) rfl⟩
    exact (subT _ _).elim _ _
  have essSurj : M.EssSurj := by
    refine ⟨fun z => ?_⟩
    let v' : (schemeStack W).toSchPseudofunctor.obj ⟨op V⟩ := z.snd
    have e : ((schemeStackMap g).app ⟨op V⟩).toFunctor.obj v' = z.fst.snd :=
      (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
        (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) z.iso.hom).symm
    let c₁ : (t.app ⟨op V⟩).toFunctor.obj ((y.app ⟨op V⟩).toFunctor.obj v') ≅
        (s.app ⟨op V⟩).toFunctor.obj z.fst.snd :=
      asIso ((α.hom.as.app ⟨op V⟩).toNatTrans.app v') ≪≫
        eqToIso (congrArg (s.app ⟨op V⟩).toFunctor.obj e)
    let d : CategoricalPullback (f.app ⟨op V⟩).toFunctor (t.app ⟨op V⟩).toFunctor :=
      ⟨z.fst.fst, (y.app ⟨op V⟩).toFunctor.obj v', z.fst.iso ≪≫ c₁.symm⟩
    let x := L.objPreimage d
    let m : L.obj x ≅ d := L.objObjPreimageIso d
    let c' : (j.app ⟨op V⟩).toFunctor.obj x ≅ (y.app ⟨op V⟩).toFunctor.obj v' :=
      (CategoricalPullback.π₂ _ _).mapIso m
    let c : Fj.toSchPseudofunctor.obj ⟨op V⟩ := ⟨x, v', c'⟩
    let i : (Φ.app ⟨op V⟩).toFunctor.obj c ≅ z.fst :=
      CategoricalPullback.mkIso ((CategoricalPullback.π₁ _ _).mapIso m) (eqToIso e) (by
        have hm : (f.app ⟨op V⟩).toFunctor.map m.hom.fst ≫ z.fst.iso.hom ≫ c₁.inv =
            (θ.hom.as.app ⟨op V⟩).toNatTrans.app x ≫ (t.app ⟨op V⟩).toFunctor.map m.hom.snd :=
          m.hom.w
        have h := congrArg (· ≫ c₁.hom) hm
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
        rw [hΦ]
        change (f.app ⟨op V⟩).toFunctor.map m.hom.fst ≫ z.fst.iso.hom =
          ((θ.hom.as.app ⟨op V⟩).toNatTrans.app x ≫ (t.app ⟨op V⟩).toFunctor.map m.hom.snd ≫
            ((α.hom.as.app ⟨op V⟩).toNatTrans.app v')) ≫
            (s.app ⟨op V⟩).toFunctor.map (eqToHom e)
        refine h.trans ?_
        simp only [c₁, Iso.trans_hom, asIso_hom, eqToIso.hom, eqToHom_map, Category.assoc])
    exact ⟨c, ⟨CategoricalPullback.mkIso i (Iso.refl v') ((subT _ _).elim _ _)⟩⟩
  exact { faithful := faithful, full := full, essSurj := essSurj }

/-- A scheme chart of the base changed object lifts to the base change of the morphism. -/
private theorem exists_isTwoCartesian_chart
    {F Fj : StackInGroupoids.{u}} {T W U : Scheme.{u}} (g : W ⟶ T) (φ : U ⟶ T)
    (Φ : StackInGroupoids.Hom Fj F) (q : StackInGroupoids.Hom Fj (schemeStack W))
    (r : StackInGroupoids.Hom F (schemeStack T))
    (hsq : IsTwoCartesian Φ q r (schemeStackMap g))
    (p : StackInGroupoids.Hom (schemeStack U) F)
    (hp : ∀ (V : Scheme.{u}) (u : (schemeStack U).toSchPseudofunctor.obj ⟨op V⟩),
      (pt ((r.app ⟨op V⟩).toFunctor.obj ((p.app ⟨op V⟩).toFunctor.obj u)) : V ⟶ T) =
        (pt u : V ⟶ U) ≫ φ) :
    ∃ p' : StackInGroupoids.Hom (schemeStack (Limits.pullback φ g)) Fj,
      IsTwoCartesian p' (schemeStackMap (Limits.pullback.fst φ g)) Φ p ∧
        ∀ (V : Scheme.{u})
          (a : (schemeStack (Limits.pullback φ g)).toSchPseudofunctor.obj ⟨op V⟩),
          (pt ((q.app ⟨op V⟩).toFunctor.obj ((p'.app ⟨op V⟩).toFunctor.obj a)) : V ⟶ W) =
            (pt a : V ⟶ Limits.pullback φ g) ≫ Limits.pullback.snd φ g := by
  obtain ⟨θ, hθ⟩ := hsq.exists_lift_isEquivalence
  have := Fj.isGroupoid
  have := F.isGroupoid
  let P := Limits.pullback φ g
  let M : ∀ V : Scheme.{u}, _ := fun V =>
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} r (schemeStackMap g) Φ q θ).app
      ⟨op V⟩).toFunctor
  have hM : ∀ V : Scheme.{u}, (M V).IsEquivalence := fun V => hθ (op V)
  let u₀ : (schemeStack U).toSchPseudofunctor.obj ⟨op P⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (op P)).symm (Limits.pullback.fst φ g)
  let w₀ : (schemeStack W).toSchPseudofunctor.obj ⟨op P⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (op P)).symm (Limits.pullback.snd φ g)
  have e₀ : (r.app ⟨op P⟩).toFunctor.obj ((p.app ⟨op P⟩).toFunctor.obj u₀) =
      ((schemeStackMap g).app ⟨op P⟩).toFunctor.obj w₀ :=
    (Pseudofunctor.ofPresheaf.objEquiv (op P)).injective
      ((hp P u₀).trans Limits.pullback.condition)
  let target : CategoricalPullback (r.app ⟨op P⟩).toFunctor
      ((schemeStackMap g).app ⟨op P⟩).toFunctor :=
    ⟨(p.app ⟨op P⟩).toFunctor.obj u₀, w₀, eqToIso e₀⟩
  have := hM P
  let c : Fj.toSchPseudofunctor.obj ⟨op P⟩ := (M P).objPreimage target
  let m : (M P).obj c ≅ target := (M P).objObjPreimageIso target
  let E := Pseudofunctor.yonedaEquiv.{u + 1} Fj.toSchPseudofunctor P
  let p' : (schemeStack P).toSchPseudofunctor.StrongTrans Fj.toSchPseudofunctor :=
    E.inverse.obj c
  have β : Nonempty (@Iso ((schemeStack P).toSchPseudofunctor ⟶ F.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (p'.vcomp Φ)
      ((schemeStackMap (Limits.pullback.fst φ g)).vcomp p)) := by
    refine ⟨(Pseudofunctor.yonedaEquiv.{u + 1} F.toSchPseudofunctor P).functor.preimageIso ?_⟩
    refine (show _ ≅ (Φ.app ⟨op P⟩).toFunctor.obj c from
      (Φ.app ⟨op P⟩).toFunctor.mapIso (E.counitIso.app c)) ≪≫
      (CategoricalPullback.π₁ _ _).mapIso m ≪≫
      eqToIso (congrArg (p.app ⟨op P⟩).toFunctor.obj ?_)
    refine (Pseudofunctor.ofPresheaf.objEquiv (op P)).injective ?_
    change Limits.pullback.fst φ g = 𝟙 P ≫ Limits.pullback.fst φ g
    rw [Category.id_comp]
  obtain ⟨β⟩ := β
  have hp'a : ∀ (V : Scheme.{u}) (a : (schemeStack P).toSchPseudofunctor.obj ⟨op V⟩),
      (pt ((q.app ⟨op V⟩).toFunctor.obj ((p'.app ⟨op V⟩).toFunctor.obj a)) : V ⟶ W) =
        (pt a : V ⟶ P) ≫ Limits.pullback.snd φ g := by
    intro V a
    have hq : (pt ((q.app ⟨op P⟩).toFunctor.obj c) : P ⟶ W) = Limits.pullback.snd φ g :=
      Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj W) m.hom.snd
    have h₁ := yoneda.map_preimage
      (homOfStrongTrans (X := yoneda.obj P) (Y := yoneda.obj W) (p'.vcomp q))
    have h₂ := congrArg (fun n => (n.app (op V)) (pt a : V ⟶ P)) h₁
    have h₃ := congrArg (fun n => (n.app (op P)) (𝟙 P)) h₁
    change (pt a : V ⟶ P) ≫ yoneda.preimage (homOfStrongTrans (p'.vcomp q)) =
      (pt ((q.app ⟨op V⟩).toFunctor.obj ((p'.app ⟨op V⟩).toFunctor.obj a)) : V ⟶ W) at h₂
    change 𝟙 P ≫ yoneda.preimage (homOfStrongTrans (p'.vcomp q)) =
      (pt ((q.app ⟨op P⟩).toFunctor.obj ((p'.app ⟨op P⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (op P)).symm (𝟙 P)))) : P ⟶ W) at h₃
    have h₄ : (pt ((q.app ⟨op P⟩).toFunctor.obj ((p'.app ⟨op P⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (op P)).symm (𝟙 P)))) : P ⟶ W) =
        Limits.pullback.snd φ g :=
      (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj W)
        ((q.app ⟨op P⟩).toFunctor.mapIso (E.counitIso.app c)).hom).trans hq
    rw [← h₂, ← h₄, ← h₃, Category.id_comp]
  refine ⟨p', isTwoCartesian_of_lift_isEquivalence p'
    (schemeStackMap (Limits.pullback.fst φ g)) Φ p β ?_, hp'a⟩
  rintro ⟨V⟩
  let N := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} Φ p p'
    (schemeStackMap (Limits.pullback.fst φ g)) β).app ⟨op V⟩).toFunctor
  change N.IsEquivalence
  have := hM V
  have subP : ∀ (x x' : (schemeStack P).toSchPseudofunctor.obj ⟨op V⟩),
      Subsingleton (x ⟶ x') := fun x x' =>
    (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj P) ⟨op V⟩).subsingleton x x'
  have subU : ∀ (x x' : (schemeStack U).toSchPseudofunctor.obj ⟨op V⟩),
      Subsingleton (x ⟶ x') := fun x x' =>
    (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj U) ⟨op V⟩).subsingleton x x'
  have subT : ∀ (x x' : (schemeStack T).toSchPseudofunctor.obj ⟨op V⟩),
      Subsingleton (x ⟶ x') := fun x x' =>
    (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj T) ⟨op V⟩).subsingleton x x'
  have subW : ∀ (x x' : (schemeStack W).toSchPseudofunctor.obj ⟨op V⟩),
      Subsingleton (x ⟶ x') := fun x x' =>
    (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj W) ⟨op V⟩).subsingleton x x'
  have faithful : N.Faithful := ⟨fun {a a'} m₁ m₂ _ => (subP _ _).elim _ _⟩
  have full : N.Full := by
    refine ⟨fun {a a'} n => ?_⟩
    have hU : (pt a : V ⟶ P) ≫ Limits.pullback.fst φ g =
        (pt a' : V ⟶ P) ≫ Limits.pullback.fst φ g :=
      Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U) n.snd
    have hW : (pt a : V ⟶ P) ≫ Limits.pullback.snd φ g =
        (pt a' : V ⟶ P) ≫ Limits.pullback.snd φ g :=
      (hp'a V a).symm.trans ((Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj W)
        ((q.app ⟨op V⟩).toFunctor.map n.fst)).trans (hp'a V a'))
    have haa : a = a' := (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
      (Limits.pullback.hom_ext hU hW)
    subst haa
    refine ⟨𝟙 a, ?_⟩
    have hn : (Φ.app ⟨op V⟩).toFunctor.map n.fst ≫ (N.obj a).iso.hom =
        (N.obj a).iso.hom ≫ (p.app ⟨op V⟩).toFunctor.map n.snd := n.w
    have h₁ : n.snd = 𝟙 (N.obj a).snd := (subU _ _).elim _ _
    rw [h₁, CategoryTheory.Functor.map_id, Category.comp_id] at hn
    have h₂ : (Φ.app ⟨op V⟩).toFunctor.map n.fst = 𝟙 _ :=
      (cancel_mono (N.obj a).iso.hom).1 (hn.trans (Category.id_comp _).symm)
    have h₃ : n.fst = 𝟙 (N.obj a).fst := by
      refine (M V).map_injective (CategoricalPullback.hom_ext ?_ ((subW _ _).elim _ _))
      rw [CategoryTheory.Functor.map_id]
      exact h₂
    rw [CategoryTheory.Functor.map_id]
    exact (CategoricalPullback.hom_ext h₃ h₁).symm
  have essSurj : N.EssSurj := by
    refine ⟨fun z => ?_⟩
    let v₁ : V ⟶ U := pt z.snd
    let v₂ : V ⟶ W := pt ((q.app ⟨op V⟩).toFunctor.obj z.fst)
    have hv : v₁ ≫ φ = v₂ ≫ g :=
      (hp V z.snd).symm.trans ((Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T)
        ((r.app ⟨op V⟩).toFunctor.map z.iso.inv)).trans
        (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T)
          ((θ.hom.as.app ⟨op V⟩).toNatTrans.app z.fst)))
    let a : (schemeStack P).toSchPseudofunctor.obj ⟨op V⟩ :=
      (Pseudofunctor.ofPresheaf.objEquiv (op V)).symm (Limits.pullback.lift v₁ v₂ hv)
    have eu : ((schemeStackMap (Limits.pullback.fst φ g)).app ⟨op V⟩).toFunctor.obj a = z.snd :=
      (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective (Limits.pullback.lift_fst v₁ v₂ hv)
    have ew : (q.app ⟨op V⟩).toFunctor.obj ((p'.app ⟨op V⟩).toFunctor.obj a) =
        (q.app ⟨op V⟩).toFunctor.obj z.fst :=
      (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
        ((hp'a V a).trans (Limits.pullback.lift_snd v₁ v₂ hv))
    let Φiso : (Φ.app ⟨op V⟩).toFunctor.obj ((p'.app ⟨op V⟩).toFunctor.obj a) ≅
        (Φ.app ⟨op V⟩).toFunctor.obj z.fst :=
      (N.obj a).iso ≪≫ (p.app ⟨op V⟩).toFunctor.mapIso (eqToIso eu) ≪≫ z.iso.symm
    let Miso : (M V).obj ((p'.app ⟨op V⟩).toFunctor.obj a) ≅ (M V).obj z.fst :=
      CategoricalPullback.mkIso Φiso (eqToIso ew) ((subT _ _).elim _ _)
    let ec : (p'.app ⟨op V⟩).toFunctor.obj a ≅ z.fst := (M V).preimageIso Miso
    have hec : (Φ.app ⟨op V⟩).toFunctor.map ec.hom = Φiso.hom :=
      congrArg CategoricalPullback.Hom.fst ((M V).map_preimage Miso.hom)
    refine ⟨a, ⟨CategoricalPullback.mkIso ec (eqToIso eu) ?_⟩⟩
    change (Φ.app ⟨op V⟩).toFunctor.map ec.hom ≫ z.iso.hom =
      (N.obj a).iso.hom ≫ (p.app ⟨op V⟩).toFunctor.map (eqToHom eu)
    rw [hec]
    simp only [Φiso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact { faithful := faithful, full := full, essSurj := essSurj }

/-- A liftable base of a square is liftable for morphisms from schemes. -/
theorem exists_lift_of_locallyLiftable
    {Y B : StackInGroupoids.{u}} {t : StackInGroupoids.Hom Y B}
    (ht : ∀ (T : Scheme.{u}) (b : B.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
        ∃ y : Y.toSchPseudofunctor.obj ⟨op W⟩,
          Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅
            (((StackInGroupoids.toSchPseudofunctor B).map
              (Quiver.Hom.toLoc (Quiver.Hom.op g))).toFunctor.obj b)))
    (T : Scheme.{u}) (s : StackInGroupoids.Hom (schemeStack T) B) :
    ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
      ∃ y : StackInGroupoids.Hom (schemeStack W) Y, Nonempty (
        ((show (schemeStack W).toSchPseudofunctor ⟶ Y.toSchPseudofunctor from y) ≫
          (show Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor from t)) ≅
        ((show (schemeStack W).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor from
            schemeStackMap g) ≫
          (show (schemeStack T).toSchPseudofunctor ⟶ B.toSchPseudofunctor from s))) := by
  have := B.isGroupoid
  obtain ⟨W, g, hflat, hlfp, hsurj, y₀, ⟨e₀⟩⟩ :=
    ht T ((Pseudofunctor.yonedaEvaluation.{u + 1} B.toSchPseudofunctor T).obj s)
  have := hflat
  have := hlfp
  have := hsurj
  obtain ⟨y, hy⟩ : ∃ y : (schemeStack W).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor,
      Nonempty (
        ((show (schemeStack W).toSchPseudofunctor ⟶ Y.toSchPseudofunctor from y) ≫
          (show Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor from t)) ≅
        ((show (schemeStack W).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor from
            schemeStackMap g) ≫
          (show (schemeStack T).toSchPseudofunctor ⟶ B.toSchPseudofunctor from s))) := by
    let E := Pseudofunctor.yonedaEquiv.{u + 1} Y.toSchPseudofunctor W
    refine ⟨E.inverse.obj y₀,
      ⟨(Pseudofunctor.yonedaEquiv.{u + 1} B.toSchPseudofunctor W).functor.preimageIso ?_⟩⟩
    refine (show _ ≅ (t.app ⟨op W⟩).toFunctor.obj y₀ from
      (t.app ⟨op W⟩).toFunctor.mapIso (E.counitIso.app y₀)) ≪≫ e₀ ≪≫ ?_
    refine ((Cat.Hom.toNatIso (s.naturality g.op.toLoc)).app
      ((Pseudofunctor.ofPresheaf.objEquiv (op T)).symm (𝟙 T))).symm ≪≫
      eqToIso (congrArg (s.app ⟨op W⟩).toFunctor.obj ?_)
    refine (Pseudofunctor.ofPresheaf.objEquiv (op W)).injective ?_
    change g ≫ 𝟙 T = 𝟙 W ≫ g
    rw [Category.comp_id, Category.id_comp]
  exact ⟨W, g, hflat, hlfp, hsurj, y, hy⟩

/-- Every étale atlas of a base change of `f` is, after a flat surjective base change locally of
finite presentation of the test scheme, an étale atlas of a base change of `j`. -/
private theorem exists_atlas_over_cover
    {X A Y B : StackInGroupoids.{u}} {k : StackInGroupoids.Hom X A}
    {j : StackInGroupoids.Hom X Y} {f : StackInGroupoids.Hom A B} {t : StackInGroupoids.Hom Y B}
    (hsq : IsTwoCartesian k j f t)
    (ht : ∀ (T : Scheme.{u}) (b : B.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
        ∃ y : Y.toSchPseudofunctor.obj ⟨op W⟩,
          Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅
            (((StackInGroupoids.toSchPseudofunctor B).map
              (Quiver.Hom.toLoc (Quiver.Hom.op g))).toFunctor.obj b)))
    (T : Scheme.{u}) (s : StackInGroupoids.Hom (schemeStack T) B) (U : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack f s))
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    let φ : U ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s)))
    ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
      ∃ (y : StackInGroupoids.Hom (schemeStack W) Y),
        Nonempty (
          ((show (schemeStack W).toSchPseudofunctor ⟶ Y.toSchPseudofunctor from y) ≫
            (show Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor from t)) ≅
          ((show (schemeStack W).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor from
              schemeStackMap g) ≫
            (show (schemeStack T).toSchPseudofunctor ⟶ B.toSchPseudofunctor from s))) ∧
        ∃ (p' : StackInGroupoids.Hom (schemeStack (Limits.pullback φ g)) (twoFibreProductStack j y)),
          IsRepresentableWith (HoldsViaSome @Etale) p' ∧
          IsRepresentableWith (HoldsViaSome @Surjective) p' ∧
          yoneda.preimage (homOfStrongTrans (X := yoneda.obj (Limits.pullback φ g))
            (Y := yoneda.obj W) (p'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j y))) =
            Limits.pullback.snd φ g := by
  obtain ⟨W, g, hflat, hlfp, hsurj, y, ⟨α⟩⟩ := exists_lift_of_locallyLiftable ht T s
  have := hflat
  have := hlfp
  have := hsurj
  intro φ
  obtain ⟨Φ, hΦ⟩ := exists_isTwoCartesian_baseChange hsq g s y α
  have hφ : ∀ (V : Scheme.{u}) (u : (schemeStack U).toSchPseudofunctor.obj ⟨op V⟩),
      (pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s).app ⟨op V⟩).toFunctor.obj
          ((p.app ⟨op V⟩).toFunctor.obj u)) : V ⟶ T) = (pt u : V ⟶ U) ≫ φ := by
    intro V u
    have h := congrArg (fun n => (n.app (op V)) (pt u : V ⟶ U))
      (yoneda.map_preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s))))
    exact h.symm
  obtain ⟨p', hp', hsnd⟩ := exists_isTwoCartesian_chart g φ Φ
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j y)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s) hΦ p hφ
  refine ⟨W, g, hflat, hlfp, hsurj, y, ⟨α⟩, p', isRepresentableWith_fst_of_isTwoCartesian hp' hpEt,
    isRepresentableWith_fst_of_isTwoCartesian hp' hpSurj, ?_⟩
  refine yoneda.map_injective ?_
  rw [yoneda.map_preimage]
  ext V x
  exact hsnd V.unop ⟨⟨x⟩⟩

/-- Flatness of morphisms of stacks descends along a base change which is flat surjective and
locally of finite presentation on objects. -/
@[blueprint "flat_stack_hom_descent"]
theorem isFlatMorphismDMStacks_of_isTwoCartesian_of_locallyLiftable
    {X A Y B : StackInGroupoids.{u}} {k : StackInGroupoids.Hom X A}
    {j : StackInGroupoids.Hom X Y} {f : StackInGroupoids.Hom A B} {t : StackInGroupoids.Hom Y B}
    (hsq : IsTwoCartesian k j f t)
    (ht : ∀ (T : Scheme.{u}) (b : B.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
        ∃ y : Y.toSchPseudofunctor.obj ⟨op W⟩,
          Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅
            (((StackInGroupoids.toSchPseudofunctor B).map
              (Quiver.Hom.toLoc (Quiver.Hom.op g))).toFunctor.obj b)))
    (hj : IsFlatMorphismDMStacks j) : IsFlatMorphismDMStacks f := by
  intro T s U p hpEt hpSurj
  obtain ⟨W, g, hflat, hlfp, hsurj, y, _, p', hE, hS, hσ⟩ :=
    exists_atlas_over_cover hsq ht T s U p hpEt hpSurj
  have := hflat
  have := hsurj
  have h' := hj W y _ p' hE hS
  rw [hσ] at h'
  change Flat (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
    (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s))))
  generalize yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
    (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s))) = φ at h' ⊢
  have : Flat (Limits.pullback.fst φ g ≫ φ) := by
    rw [Limits.pullback.condition]
    infer_instance
  exact Flat.of_comp_surjective (Limits.pullback.fst φ g) φ

/-- The atlases of the base changes of `f` have the pure relative dimension of those of `j`. -/
@[blueprint "pure_dim_stack_hom_descent"]
theorem pureRelativeDimension_atlas_of_isTwoCartesian_of_locallyLiftable
    {X A Y B : StackInGroupoids.{u}} {k : StackInGroupoids.Hom X A}
    {j : StackInGroupoids.Hom X Y} {f : StackInGroupoids.Hom A B} {t : StackInGroupoids.Hom Y B}
    (hsq : IsTwoCartesian k j f t)
    (ht : ∀ (T : Scheme.{u}) (b : B.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
        ∃ y : Y.toSchPseudofunctor.obj ⟨op W⟩,
          Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅
            (((StackInGroupoids.toSchPseudofunctor B).map
              (Quiver.Hom.toLoc (Quiver.Hom.op g))).toFunctor.obj b)))
    (d : ℕ) (hj : IsPureRelativeDimensionDMStacks j d)
    (T : Scheme.{u}) (s : StackInGroupoids.Hom (schemeStack T) B) (U : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack f s))
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    PureRelativeDimension d (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U)
      (Y := yoneda.obj T) (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s)))) := by
  obtain ⟨W, g, hflat, hlfp, hsurj, y, _, p', hE, hS, hσ⟩ :=
    exists_atlas_over_cover hsq ht T s U p hpEt hpSurj
  have := hlfp
  have := hsurj
  have h' := (hj W y).2 _ p' hE hS
  rw [hσ] at h'
  exact pureRelativeDimension_of_pullback_snd _ g d

/-- Base changes of `f` have étale surjective scheme atlases if those of `j` do. -/
@[blueprint "etale_atlas_stack_hom_descent"]
theorem exists_etale_atlas_of_isTwoCartesian_of_locallyLiftable
    {X A Y B : StackInGroupoids.{u}} {k : StackInGroupoids.Hom X A}
    {j : StackInGroupoids.Hom X Y} {f : StackInGroupoids.Hom A B} {t : StackInGroupoids.Hom Y B}
    (hsq : IsTwoCartesian k j f t)
    (ht : ∀ (T : Scheme.{u}) (b : B.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
        ∃ y : Y.toSchPseudofunctor.obj ⟨op W⟩,
          Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅
            (((StackInGroupoids.toSchPseudofunctor B).map
              (Quiver.Hom.toLoc (Quiver.Hom.op g))).toFunctor.obj b)))
    (hj : ∀ (W : Scheme.{u}) (y : StackInGroupoids.Hom (schemeStack W) Y),
      ∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack j y)),
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
          IsRepresentableWith (HoldsViaSome @Surjective) p)
    (T : Scheme.{u}) (s : StackInGroupoids.Hom (schemeStack T) B) :
    ∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack f s)),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p := by
  obtain ⟨W, g, hflat, hlfp, hsurj, y, ⟨α⟩⟩ := exists_lift_of_locallyLiftable ht T s
  have := hflat
  have := hlfp
  have := hsurj
  obtain ⟨Φ, hΦ⟩ := exists_isTwoCartesian_baseChange hsq g s y α
  obtain ⟨U0, a0, hE, hS⟩ := hj W y
  exact exists_etale_atlas_of_isTwoCartesian_fppf g
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s) Φ
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j y) hΦ a0 hE hS

end HodgeAtoms.Stack
