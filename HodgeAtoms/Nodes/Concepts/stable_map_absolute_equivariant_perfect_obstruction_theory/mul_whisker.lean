module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.coordinate_square

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory MonObj
namespace HodgeAtoms
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
  {X : StackInGroupoids.{u}} {toBaseX : StackInGroupoids.Hom X (schemeStack S)}

theorem groupLift_inv_mul : ∀ {T : Over S} (x y : T ⟶ G), x ≫ toUnit G = y ≫ toUnit G →
    lift (x ≫ ι[G]) (lift x y ≫ μ[G]) ≫ μ[G] = y := by
  intro T x y hxy
  have step1 : lift (x ≫ ι[G]) (lift x y ≫ μ[G]) =
      lift (lift (x ≫ ι[G]) x) y ≫ (α_ G G G).hom ≫ (G ◁ μ[G]) := by
    ext <;> simp [CartesianMonoidalCategory.lift_whiskerLeft]
  rw [step1]
  simp only [Category.assoc, ← MonObj.mul_assoc]
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight]
  have h2 : lift (x ≫ ι[G]) x ≫ μ[G] = y ≫ toUnit G ≫ η[G] := by
    calc lift (x ≫ ι[G]) x ≫ μ[G] = x ≫ lift (ι[G]) (𝟙 G) ≫ μ[G] := by
          rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]; simp
      _ = x ≫ toUnit G ≫ η[G] := by rw [GrpObj.left_inv]
      _ = y ≫ toUnit G ≫ η[G] := by simp only [← Category.assoc, hxy]
  rw [h2]
  calc lift (y ≫ toUnit G ≫ η[G]) y ≫ μ[G]
      = y ≫ lift (toUnit G ≫ η[G]) (𝟙 G) ≫ μ[G] := by
        rw [← Category.assoc y (lift (toUnit G ≫ η[G]) (𝟙 G)) μ[G],
          CartesianMonoidalCategory.comp_lift]; simp
    _ = y := by
        have h3 : lift (toUnit G ≫ η[G]) (𝟙 G) ≫ μ[G] = 𝟙 G := by
          have e1 : lift (toUnit G ≫ η[G]) (𝟙 G) = (λ_ G).inv ≫ (η[G] ▷ G) := by
            ext <;> simp
          rw [e1, Category.assoc, MonObj.one_mul, Iso.inv_hom_id]
        rw [h3, Category.comp_id]

theorem groupLift_mul_inv : ∀ {T : Over S} (x y : T ⟶ G), x ≫ toUnit G = y ≫ toUnit G →
    lift x (lift (x ≫ ι[G]) y ≫ μ[G]) ≫ μ[G] = y := by
  intro T x y hxy
  have step1 : lift x (lift (x ≫ ι[G]) y ≫ μ[G]) =
      lift (lift x (x ≫ ι[G])) y ≫ (α_ G G G).hom ≫ (G ◁ μ[G]) := by
    ext <;> simp [CartesianMonoidalCategory.lift_whiskerLeft]
  rw [step1]
  simp only [Category.assoc, ← MonObj.mul_assoc]
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight]
  have h2 : lift x (x ≫ ι[G]) ≫ μ[G] = y ≫ toUnit G ≫ η[G] := by
    calc lift x (x ≫ ι[G]) ≫ μ[G] = x ≫ lift (𝟙 G) (ι[G]) ≫ μ[G] := by
          rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]; simp
      _ = x ≫ toUnit G ≫ η[G] := by rw [GrpObj.right_inv]
      _ = y ≫ toUnit G ≫ η[G] := by simp only [← Category.assoc, hxy]
  rw [h2]
  calc lift (y ≫ toUnit G ≫ η[G]) y ≫ μ[G]
      = y ≫ lift (toUnit G ≫ η[G]) (𝟙 G) ≫ μ[G] := by
        rw [← Category.assoc y (lift (toUnit G ≫ η[G]) (𝟙 G)) μ[G],
          CartesianMonoidalCategory.comp_lift]; simp
    _ = y := by
        have h4 : lift (toUnit G ≫ η[G]) (𝟙 G) ≫ μ[G] = 𝟙 G := by
          have e1 : lift (toUnit G ≫ η[G]) (𝟙 G) = (λ_ G).inv ≫ (η[G] ▷ G) := by
            ext <;> simp
          rw [e1, Category.assoc, MonObj.one_mul, Iso.inv_hom_id]
        rw [h4, Category.comp_id]

theorem mulStack_down_as (a : DmStackGroupAction (G := G) X toBaseX) {b : Scheme.{u}ᵒᵖ}
    (q : (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩) :
    ((a.mulStack.app ⟨b⟩).toFunctor.obj q).down.as =
      pullback.lift q.fst.down.as q.snd.down.as (Discrete.eq_of_hom q.iso.hom) ≫
        (Over.forget S).map μ[G] := by
  have hSsub' : ∀ {u v : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩} (p q : u ⟶ v), p = q :=
    fun p q => @hom_schemeFibre_eq S b _ _ p q
  have hG_obj_eq : ∀ {u v : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩} (e : u ≅ v), u = v :=
    fun e => ULift.ext (Discrete.ext (Discrete.eq_of_hom e.hom))
  let u : (overStack (G ⊗ G)).toSchPseudofunctor.obj ⟨b⟩ :=
    ULift.up (Discrete.mk
      (pullback.lift q.fst.down.as q.snd.down.as (Discrete.eq_of_hom q.iso.hom)))
  have hfst : ((a.schemeProdCompare.app ⟨b⟩).toFunctor.obj u).fst = q.fst := by
    have h := congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj u) a.schemeProdCompare_fst
    exact h.trans (by
      show ULift.up (Discrete.mk
          (pullback.lift q.fst.down.as q.snd.down.as (Discrete.eq_of_hom q.iso.hom) ≫
            (Over.forget S).map (CartesianMonoidalCategory.fst G G))) = q.fst
      congr 2
      rw [show (Over.forget S).map (CartesianMonoidalCategory.fst G G) =
        pullback.fst G.hom G.hom from rfl]
      exact pullback.lift_fst _ _ _)
  have hsnd : ((a.schemeProdCompare.app ⟨b⟩).toFunctor.obj u).snd = q.snd := by
    have h := congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj u) a.schemeProdCompare_snd
    exact h.trans (by
      show ULift.up (Discrete.mk
          (pullback.lift q.fst.down.as q.snd.down.as (Discrete.eq_of_hom q.iso.hom) ≫
            (Over.forget S).map (CartesianMonoidalCategory.snd G G))) = q.snd
      congr 2
      rw [show (Over.forget S).map (CartesianMonoidalCategory.snd G G) =
        pullback.snd G.hom G.hom from rfl]
      exact pullback.lift_snd _ _ _)
  let ePair : (a.schemeProdCompare.app ⟨b⟩).toFunctor.obj u ≅ q :=
    Limits.CategoricalPullback.mkIso (eqToIso hfst) (eqToIso hsnd) (hSsub' _ _)
  have h1 : (a.mulStack.app ⟨b⟩).toFunctor.obj q =
      (a.mulStack.app ⟨b⟩).toFunctor.obj
        ((a.schemeProdCompare.app ⟨b⟩).toFunctor.obj u) :=
    (hG_obj_eq ((a.mulStack.app ⟨b⟩).toFunctor.mapIso ePair)).symm
  rw [h1]
  have hmon := congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj u) a.mulStack_eq_monoidal
  exact congrArg (fun x => x.down.as) hmon

theorem mulStack_inv_mul (a : DmStackGroupAction (G := G) X toBaseX) {b : Scheme.{u}ᵒᵖ}
    (g h : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩)
    (iso : ((groupToBase (G := G)).app ⟨b⟩).toFunctor.obj g ≅
      ((groupToBase (G := G)).app ⟨b⟩).toFunctor.obj h)
    (iso2 : ((groupToBase (G := G)).app ⟨b⟩).toFunctor.obj
        (((schemeStackMap ((Over.forget S).map (ι[G]))).app ⟨b⟩).toFunctor.obj g) ≅
      ((groupToBase (G := G)).app ⟨b⟩).toFunctor.obj
        ((a.mulStack.app ⟨b⟩).toFunctor.obj
          ({ fst := g, snd := h, iso := iso } : (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩))) :
    (a.mulStack.app ⟨b⟩).toFunctor.obj
        { fst := (((schemeStackMap ((Over.forget S).map (ι[G]))).app ⟨b⟩).toFunctor.obj g)
          snd := (a.mulStack.app ⟨b⟩).toFunctor.obj
            ({ fst := g, snd := h, iso := iso } : (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩)
          iso := iso2 } = h := by
  have hmul_as := mulStack_down_as a (b := b)
  let invF := ((schemeStackMap ((Over.forget S).map (ι[G]))).app ⟨b⟩).toFunctor
  apply ULift.ext
  apply Discrete.ext
  have hOver := groupLift_inv_mul (T := Over.mk (g.down.as ≫ G.hom))
    (show Over.mk (g.down.as ≫ G.hom) ⟶ G from Over.homMk g.down.as rfl)
    (show Over.mk (g.down.as ≫ G.hom) ⟶ G from
      Over.homMk h.down.as (Discrete.eq_of_hom iso.hom).symm) (by
      ext
      exact Discrete.eq_of_hom iso.hom)
  calc ((a.mulStack.app ⟨b⟩).toFunctor.obj
        { fst := invF.obj g
          snd := (a.mulStack.app ⟨b⟩).toFunctor.obj
            ({ fst := g, snd := h, iso := iso } : (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩)
          iso := iso2 }).down.as
      = pullback.lift (invF.obj g).down.as
          ((a.mulStack.app ⟨b⟩).toFunctor.obj
            ({ fst := g, snd := h, iso := iso } : (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩)).down.as
          (Discrete.eq_of_hom iso2.hom) ≫ (Over.forget S).map μ[G] := hmul_as _
    _ = pullback.lift (g.down.as ≫ (Over.forget S).map (ι[G]))
          (pullback.lift g.down.as h.down.as (Discrete.eq_of_hom iso.hom) ≫
            (Over.forget S).map μ[G]) (by
            exact (Discrete.eq_of_hom iso2.hom).trans
              (congrArg (· ≫ G.hom) (hmul_as _))) ≫
          (Over.forget S).map μ[G] := by
        simp only [hmul_as]
        rfl
    _ = h.down.as := congrArg (Over.forget S).map hOver

theorem mulStack_mul_inv (a : DmStackGroupAction (G := G) X toBaseX) {b : Scheme.{u}ᵒᵖ}
    (k g0 : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩)
    (iso : ((groupToBase (G := G)).app ⟨b⟩).toFunctor.obj
        (((schemeStackMap ((Over.forget S).map (ι[G]))).app ⟨b⟩).toFunctor.obj g0) ≅
      ((groupToBase (G := G)).app ⟨b⟩).toFunctor.obj k)
    (iso2 : ((groupToBase (G := G)).app ⟨b⟩).toFunctor.obj g0 ≅
      ((groupToBase (G := G)).app ⟨b⟩).toFunctor.obj
        ((a.mulStack.app ⟨b⟩).toFunctor.obj
          ({ fst := (((schemeStackMap ((Over.forget S).map (ι[G]))).app ⟨b⟩).toFunctor.obj g0),
             snd := k, iso := iso } : (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩))) :
    (a.mulStack.app ⟨b⟩).toFunctor.obj
        { fst := g0
          snd := (a.mulStack.app ⟨b⟩).toFunctor.obj
            ({ fst := (((schemeStackMap ((Over.forget S).map (ι[G]))).app ⟨b⟩).toFunctor.obj g0),
               snd := k, iso := iso } : (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩)
          iso := iso2 } = k := by
  have hmul_as := mulStack_down_as a (b := b)
  let invF := ((schemeStackMap ((Over.forget S).map (ι[G]))).app ⟨b⟩).toFunctor
  apply ULift.ext
  apply Discrete.ext
  have hy : k.down.as ≫ G.hom = g0.down.as ≫ G.hom := by
    have e1 : (g0.down.as ≫ (Over.forget S).map (ι[G])) ≫ G.hom = k.down.as ≫ G.hom :=
      Discrete.eq_of_hom iso.hom
    have e2 : (g0.down.as ≫ (Over.forget S).map (ι[G])) ≫ G.hom = g0.down.as ≫ G.hom := by
      show (g0.down.as ≫ ι[G].left) ≫ G.hom = g0.down.as ≫ G.hom
      rw [Category.assoc, Over.w (ι[G])]
    exact e1.symm.trans e2
  have hOver := groupLift_mul_inv (T := Over.mk (g0.down.as ≫ G.hom))
    (show Over.mk (g0.down.as ≫ G.hom) ⟶ G from Over.homMk g0.down.as rfl)
    (show Over.mk (g0.down.as ≫ G.hom) ⟶ G from Over.homMk k.down.as hy) (by
      ext
      exact hy.symm)
  calc ((a.mulStack.app ⟨b⟩).toFunctor.obj
        { fst := g0
          snd := (a.mulStack.app ⟨b⟩).toFunctor.obj
            ({ fst := invF.obj g0, snd := k, iso := iso } : (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩)
          iso := iso2 }).down.as
      = pullback.lift g0.down.as
          ((a.mulStack.app ⟨b⟩).toFunctor.obj
            ({ fst := invF.obj g0, snd := k, iso := iso } : (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩)).down.as
          (Discrete.eq_of_hom iso2.hom) ≫ (Over.forget S).map μ[G] := hmul_as _
    _ = pullback.lift g0.down.as
          (pullback.lift (g0.down.as ≫ (Over.forget S).map (ι[G])) k.down.as
            (Discrete.eq_of_hom iso.hom) ≫ (Over.forget S).map μ[G]) (by
            exact (Discrete.eq_of_hom iso2.hom).trans
              (congrArg (· ≫ G.hom) (hmul_as _))) ≫
          (Over.forget S).map μ[G] := by
        simp only [hmul_as]
        rfl
    _ = k.down.as := congrArg (Over.forget S).map hOver

theorem invBase_eq {b : Scheme.{u}ᵒᵖ}
    (g : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩) :
    ((groupToBase (G := G)).app ⟨b⟩).toFunctor.obj
        (((schemeStackMap ((Over.forget S).map (ι[G]))).app ⟨b⟩).toFunctor.obj g) =
      ((groupToBase (G := G)).app ⟨b⟩).toFunctor.obj g := by
  show ULift.up (Discrete.mk ((g.down.as ≫ (Over.forget S).map (ι[G])) ≫ G.hom)) =
    ULift.up (Discrete.mk (g.down.as ≫ G.hom))
  congr 2; rw [Category.assoc]
  exact congrArg (g.down.as ≫ ·) (Over.w (ι[G]))

theorem schemeMul_cancel {T : Scheme.{u}} (a b c d : T ⟶ G.left)
    (ha : a ≫ G.hom = b ≫ G.hom) (hb : c ≫ G.hom = d ≫ G.hom) (hab : a = c)
    (hmul : pullback.lift a b ha ≫ (Over.forget S).map μ[G] =
      pullback.lift c d hb ≫ (Over.forget S).map μ[G]) : b = d := by
  subst hab
  have pf : ∀ (u v : T ⟶ G.left) (huv : u ≫ G.hom = v ≫ G.hom),
      (u ≫ (Over.forget S).map (ι[G])) ≫ G.hom =
        (pullback.lift u v huv ≫ (Over.forget S).map μ[G]) ≫ G.hom := by
    intro u v huv
    have h1 : (u ≫ (Over.forget S).map (ι[G])) ≫ G.hom = u ≫ G.hom := by
      show (u ≫ ι[G].left) ≫ G.hom = u ≫ G.hom
      rw [Category.assoc, Over.w (ι[G])]
    have h2 : (pullback.lift u v huv ≫ (Over.forget S).map μ[G]) ≫ G.hom = u ≫ G.hom := by
      show (pullback.lift u v huv ≫ μ[G].left) ≫ G.hom = u ≫ G.hom
      rw [Category.assoc, Over.w μ[G]]
      show pullback.lift u v huv ≫ (pullback.fst G.hom G.hom ≫ G.hom) = u ≫ G.hom
      rw [← Category.assoc, pullback.lift_fst]
    exact h1.trans h2.symm
  have e1 : b = pullback.lift (a ≫ (Over.forget S).map (ι[G]))
      (pullback.lift a b ha ≫ (Over.forget S).map μ[G]) (pf a b ha) ≫
      (Over.forget S).map μ[G] :=
    (congrArg (Over.forget S).map (groupLift_inv_mul (T := Over.mk (a ≫ G.hom))
      (Over.homMk a rfl) (Over.homMk b ha.symm) (by ext; exact ha))).symm
  have e2 : d = pullback.lift (a ≫ (Over.forget S).map (ι[G]))
      (pullback.lift a d hb ≫ (Over.forget S).map μ[G]) (pf a d hb) ≫
      (Over.forget S).map μ[G] :=
    (congrArg (Over.forget S).map (groupLift_inv_mul (T := Over.mk (a ≫ G.hom))
      (Over.homMk a rfl) (Over.homMk d hb.symm) (by ext; exact hb))).symm
  calc b = pullback.lift (a ≫ (Over.forget S).map (ι[G]))
        (pullback.lift a b ha ≫ (Over.forget S).map μ[G]) (pf a b ha) ≫
        (Over.forget S).map μ[G] := e1
    _ = pullback.lift (a ≫ (Over.forget S).map (ι[G]))
        (pullback.lift a d hb ≫ (Over.forget S).map μ[G]) (pf a d hb) ≫
        (Over.forget S).map μ[G] :=
      congrArg (· ≫ (Over.forget S).map μ[G]) (by congr 1)
    _ = d := e2.symm

/-- The multiplication face of the action groupoid is 2-Cartesian over the structure
morphism of the group. -/
theorem actionMulWhisker_isTwoCartesian (a : DmStackGroupAction (G := G) X toBaseX) :
    IsTwoCartesian a.mulWhisker ((tripFst toBaseX).vcomp (gSqFst (G := G)))
      ((actFst toBaseX).vcomp (groupToBase (G := G))) (groupToBase (G := G)) := by
  have hSsub : ∀ (b : Scheme.{u}ᵒᵖ)
      {u v : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩} (p q : u ⟶ v), p = q :=
    fun b u v p q => @hom_schemeFibre_eq S b u v p q
  have hGsub : ∀ (b : Scheme.{u}ᵒᵖ)
      {u v : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩} (p q : u ⟶ v), p = q :=
    fun b u v p q => @hom_schemeFibre_eq G.left b u v p q
  have hmap_eq : ∀ (b : Scheme.{u}ᵒᵖ) {A B : StackInGroupoids.{u}} {t₁ t₂ : A.Hom B}
      (ht : t₁ = t₂) {p₁ p₂ : A.toSchPseudofunctor.obj ⟨b⟩} (ψ : p₁ ⟶ p₂),
      (t₁.app ⟨b⟩).toFunctor.map ψ ≫
        (eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p₂) ht)).hom =
        (eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p₁) ht)).hom ≫
          (t₂.app ⟨b⟩).toFunctor.map ψ := by
    intro b A B t₁ t₂ ht p₁ p₂ ψ; subst ht; simp
  have hcell : a.mulWhisker.vcomp ((actFst toBaseX).vcomp (groupToBase (G := G))) =
      ((tripFst toBaseX).vcomp (gSqFst (G := G))).vcomp (groupToBase (G := G)) := by
    rw [← strongTrans_vcomp_assoc, a.mulWhisker_fst, strongTrans_vcomp_assoc, a.mulStack_over,
      strongTrans_vcomp_assoc]
  apply isTwoCartesian_swap
  refine isTwoCartesian_of_coordinate G.hom ((actFst toBaseX).vcomp (groupToBase (G := G)))
    a.mulWhisker ((tripFst toBaseX).vcomp (gSqFst (G := G))) hcell.symm ?_ ?_
  · intro T x y hxy f
    have hx1 : x.fst.fst.down.as = y.fst.fst.down.as := hxy
    have hfst : ((a.mulWhisker.app ⟨Opposite.op T⟩).toFunctor.obj x).fst.down.as =
        ((a.mulWhisker.app ⟨Opposite.op T⟩).toFunctor.obj y).fst.down.as :=
      Discrete.eq_of_hom f.fst
    have hmulx : ((a.mulWhisker.app ⟨Opposite.op T⟩).toFunctor.obj x).fst =
        (a.mulStack.app ⟨Opposite.op T⟩).toFunctor.obj x.fst :=
      congrArg (fun u => (u.app ⟨Opposite.op T⟩).toFunctor.obj x) a.mulWhisker_fst
    have hmuly : ((a.mulWhisker.app ⟨Opposite.op T⟩).toFunctor.obj y).fst =
        (a.mulStack.app ⟨Opposite.op T⟩).toFunctor.obj y.fst :=
      congrArg (fun u => (u.app ⟨Opposite.op T⟩).toFunctor.obj y) a.mulWhisker_fst
    have hdown : pullback.lift x.fst.fst.down.as x.fst.snd.down.as
          (Discrete.eq_of_hom x.fst.iso.hom) ≫ (Over.forget S).map μ[G] =
        pullback.lift y.fst.fst.down.as y.fst.snd.down.as
          (Discrete.eq_of_hom y.fst.iso.hom) ≫ (Over.forget S).map μ[G] := by
      rw [hmulx, hmuly, mulStack_down_as a x.fst, mulStack_down_as a y.fst] at hfst
      exact hfst
    have hx2 : x.fst.snd.down.as = y.fst.snd.down.as :=
      schemeMul_cancel x.fst.fst.down.as x.fst.snd.down.as y.fst.fst.down.as
        y.fst.snd.down.as (Discrete.eq_of_hom x.fst.iso.hom)
        (Discrete.eq_of_hom y.fst.iso.hom) hx1 hdown
    have hx1eq : x.fst.fst = y.fst.fst := ULift.ext (Discrete.ext hx1)
    have hx2eq : x.fst.snd = y.fst.snd := ULift.ext (Discrete.ext hx2)
    let gx : ((a.mulWhisker.app ⟨Opposite.op T⟩).toFunctor.obj x).snd ≅ x.snd :=
      eqToIso (congrArg (fun u => (u.app ⟨Opposite.op T⟩).toFunctor.obj x) a.mulWhisker_snd)
    let gy : ((a.mulWhisker.app ⟨Opposite.op T⟩).toFunctor.obj y).snd ≅ y.snd :=
      eqToIso (congrArg (fun u => (u.app ⟨Opposite.op T⟩).toFunctor.obj y) a.mulWhisker_snd)
    let g : x ⟶ y :=
      { fst := { fst := eqToHom hx1eq, snd := eqToHom hx2eq, w := hSsub _ _ _ }
        snd := gx.inv ≫ f.snd ≫ gy.hom
        w := hSsub _ _ _ }
    have hg_snd : g.snd = gx.inv ≫ f.snd ≫ gy.hom := rfl
    refine ⟨g, ?_, ?_⟩
    · apply Limits.CategoricalPullback.hom_ext
      · exact hGsub _ _ _
      · have h2 : ((a.mulWhisker.app ⟨Opposite.op T⟩).toFunctor.map g).snd ≫ gy.hom =
            gx.hom ≫ g.snd :=
          hmap_eq (Opposite.op T) a.mulWhisker_snd g
        calc ((a.mulWhisker.app ⟨Opposite.op T⟩).toFunctor.map g).snd
            = (((a.mulWhisker.app ⟨Opposite.op T⟩).toFunctor.map g).snd ≫ gy.hom) ≫ gy.inv := by
              rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          _ = (gx.hom ≫ g.snd) ≫ gy.inv := by rw [h2]
          _ = f.snd := by rw [hg_snd]; simp [Category.assoc, Iso.hom_inv_id]
    · intro g' hg'
      have hf2 : ((a.mulWhisker.app ⟨Opposite.op T⟩).toFunctor.map g').snd = f.snd :=
        congrArg (fun ψ => ψ.snd) hg'
      have h2 : ((a.mulWhisker.app ⟨Opposite.op T⟩).toFunctor.map g').snd ≫ gy.hom =
          gx.hom ≫ g'.snd :=
        hmap_eq (Opposite.op T) a.mulWhisker_snd g'
      have hg'_snd : g'.snd = g.snd := by
        calc g'.snd = gx.inv ≫ (gx.hom ≫ g'.snd) := by
              rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          _ = gx.inv ≫ (f.snd ≫ gy.hom) := by rw [← h2, hf2]
          _ = g.snd := by rw [hg_snd, ← Category.assoc]
      apply Limits.CategoricalPullback.hom_ext
      · apply Limits.CategoricalPullback.hom_ext <;> exact hGsub _ _ _
      · exact hg'_snd
  · intro T x g hg
    have hg' : g ≫ G.hom = x.fst.down.as ≫ G.hom := hg
    have hginv : (g ≫ (Over.forget S).map (ι[G])) ≫ G.hom = x.fst.down.as ≫ G.hom := by
      show (g ≫ ι[G].left) ≫ G.hom = x.fst.down.as ≫ G.hom
      rw [Category.assoc, Over.w (ι[G])]
      exact hg'
    let gPoint : (schemeStack G.left).toSchPseudofunctor.obj ⟨Opposite.op T⟩ :=
      ULift.up (Discrete.mk g)
    have hgdown : gPoint.down.as = g := rfl
    let pairPt : (gSq (G := G)).toSchPseudofunctor.obj ⟨Opposite.op T⟩ :=
      { fst := ((schemeStackMap ((Over.forget S).map (ι[G]))).app ⟨Opposite.op T⟩).toFunctor.obj gPoint
        snd := x.fst
        iso := eqToIso (ULift.ext (Discrete.ext hginv)) }
    let iso2 : ((groupToBase (G := G)).app ⟨Opposite.op T⟩).toFunctor.obj gPoint ≅
        ((groupToBase (G := G)).app ⟨Opposite.op T⟩).toFunctor.obj
          ((a.mulStack.app ⟨Opposite.op T⟩).toFunctor.obj pairPt) :=
      (eqToIso (invBase_eq gPoint)).symm ≪≫
        (eqToIso (congrArg (fun u => (u.app ⟨Opposite.op T⟩).toFunctor.obj pairPt)
          a.mulStack_over)).symm
    have hgEq : ((groupToBase (G := G)).app ⟨Opposite.op T⟩).toFunctor.obj gPoint =
        ((groupToBase (G := G)).app ⟨Opposite.op T⟩).toFunctor.obj x.fst :=
      ULift.ext (Discrete.ext hg')
    let y : (tripDom (G := G) toBaseX).toSchPseudofunctor.obj ⟨Opposite.op T⟩ :=
      { fst := { fst := gPoint
                 snd := (a.mulStack.app ⟨Opposite.op T⟩).toFunctor.obj pairPt
                 iso := iso2 }
        snd := x.snd
        iso := eqToIso hgEq ≪≫ x.iso }
    refine ⟨y, ?_, ⟨Limits.CategoricalPullback.mkIso (eqToIso ?_) (eqToIso ?_) (hSsub _ _ _)⟩⟩
    · show y.fst.fst.down.as = g
      exact hgdown
    · calc ((a.mulWhisker.app ⟨Opposite.op T⟩).toFunctor.obj y).fst
          = (a.mulStack.app ⟨Opposite.op T⟩).toFunctor.obj y.fst :=
            congrArg (fun u => (u.app ⟨Opposite.op T⟩).toFunctor.obj y) a.mulWhisker_fst
        _ = x.fst := mulStack_mul_inv a x.fst gPoint pairPt.iso iso2
    · exact congrArg (fun u => (u.app ⟨Opposite.op T⟩).toFunctor.obj y) a.mulWhisker_snd

end HodgeAtoms
