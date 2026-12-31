module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

/-!
# The map of triple products along a homomorphism of groups

Let `ρ : G ⟶ T` be a homomorphism of group schemes over `S` and `i : F ⟶ X` a map of stacks over
`S`, with actions of `G` on `F` and of `T` on `X`. The map `ρ × i` of action products commutes with
the unit sections, and the map `ρ × ρ × i` of triple products commutes with the faces that do not
use the actions. The face of the action commutes on the group factor.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

private theorem stackHom_assoc {A B C D : StackInGroupoids.{u}} (a : StackInGroupoids.Hom A B)
    (b : StackInGroupoids.Hom B C) (c : StackInGroupoids.Hom C D) :
    (a ≫ₛ b) ≫ₛ c = a ≫ₛ (b ≫ₛ c) :=
  Category.assoc (obj := StackInGroupoids.{u}) a b c

/-- The multiplication map of an action multiplies the two points of the group. -/
theorem actionMulStack_point {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackInGroupoids.{u}}
    {toBase : StackInGroupoids.Hom X (schemeStack S)} (a : DmStackGroupAction (G := G) X toBase)
    (V : Scheme.{u}) (x : (gSq (G := G)).toSchPseudofunctor.obj (.mk (op V))) {c : V ⟶ S}
    (g₁ g₂ : Over.mk c ⟶ G) (h₁ : g₁.left = x.fst.down.as) (h₂ : g₂.left = x.snd.down.as) :
    ((a.mulStack.app (.mk (op V))).toFunctor.obj x).down.as = (lift g₁ g₂ ≫ μ[G]).left := by
  let z : (overStack (G ⊗ G)).toSchPseudofunctor.obj (.mk (op V)) := ⟨⟨(lift g₁ g₂).left⟩⟩
  have z₁ : (lift g₁ g₂).left ≫ (fst G G).left = x.fst.down.as := by
    rw [← Over.comp_left, lift_fst]
    exact h₁
  have z₂ : (lift g₁ g₂).left ≫ (snd G G).left = x.snd.down.as := by
    rw [← Over.comp_left, lift_snd]
    exact h₂
  have hext : ∀ a b : (gSq (G := G)).toSchPseudofunctor.obj (.mk (op V)),
      a.fst = b.fst → a.snd = b.snd → a = b := by
    intro a b ha hb
    cases a
    cases b
    cases ha
    cases hb
    congr 1
    exact Iso.ext Discrete.hom_eq
  have hz : (a.schemeProdCompare.app (.mk (op V))).toFunctor.obj z = x := by
    refine hext _ _ ?_ ?_
    · have h := Functor.congr_obj (congrArg (fun t => (t.app (.mk (op V))).toFunctor)
        a.schemeProdCompare_fst) z
      exact h.trans (ULift.ext (Discrete.ext z₁))
    · have h := Functor.congr_obj (congrArg (fun t => (t.app (.mk (op V))).toFunctor)
        a.schemeProdCompare_snd) z
      exact h.trans (ULift.ext (Discrete.ext z₂))
  have h := Functor.congr_obj (congrArg (fun t => (t.app (.mk (op V))).toFunctor)
    a.mulStack_eq_monoidal) z
  exact congrArg (fun w : ULift.{u + 1} (Discrete (V ⟶ G.left)) => w.down.as)
    ((congrArg (a.mulStack.app (.mk (op V))).toFunctor.obj hz.symm).trans h)

variable {S : Scheme.{u}} {G T : Over S} [GrpObj G] [GrpObj T] (ρ : G ⟶ T) [IsMonHom ρ]
  {F X : StackInGroupoids.{u}} {toBaseF : StackInGroupoids.Hom F (schemeStack S)}
  {toBaseX : StackInGroupoids.Hom X (schemeStack S)}

/-- The map `ρ × ρ` commutes with the multiplications. -/
private theorem squareMap_mul (a : DmStackGroupAction (G := G) F toBaseF)
    (b : DmStackGroupAction (G := T) X toBaseX)
    (q : StackInGroupoids.Hom (gSq (G := G)) (gSq (G := T)))
    (h₁ : q ≫ₛ gSqFst (G := T) = gSqFst (G := G) ≫ₛ schemeStackMap ρ.left)
    (h₂ : q ≫ₛ gSqSnd (G := T) = gSqSnd (G := G) ≫ₛ schemeStackMap ρ.left) :
    a.mulStack ≫ₛ schemeStackMap ρ.left = q ≫ₛ b.mulStack := by
  apply strongTrans_eq_of_pt (P := yoneda.obj T.left)
  intro V x
  let g₁ : Over.mk (x.fst.down.as ≫ G.hom) ⟶ G := Over.homMk x.fst.down.as rfl
  let g₂ : Over.mk (x.fst.down.as ≫ G.hom) ⟶ G :=
    Over.homMk x.snd.down.as (Discrete.eq_of_hom x.iso.inv)
  have k₁ : ((q.app (.mk (op V))).toFunctor.obj x).fst.down.as = x.fst.down.as ≫ ρ.left := by
    have h := Functor.congr_obj (congrArg (fun t => (t.app (.mk (op V))).toFunctor) h₁) x
    exact congrArg (fun w : ULift.{u + 1} (Discrete (V ⟶ T.left)) => w.down.as) h
  have k₂ : ((q.app (.mk (op V))).toFunctor.obj x).snd.down.as = x.snd.down.as ≫ ρ.left := by
    have h := Functor.congr_obj (congrArg (fun t => (t.app (.mk (op V))).toFunctor) h₂) x
    exact congrArg (fun w : ULift.{u + 1} (Discrete (V ⟶ T.left)) => w.down.as) h
  have ha := actionMulStack_point a V x g₁ g₂ rfl rfl
  have hb := actionMulStack_point b V ((q.app (.mk (op V))).toFunctor.obj x) (g₁ ≫ ρ) (g₂ ≫ ρ)
    k₁.symm k₂.symm
  have hm : lift (g₁ ≫ ρ) (g₂ ≫ ρ) ≫ μ[T] = (lift g₁ g₂ ≫ μ[G]) ≫ ρ := by
    rw [Category.assoc, IsMonHom.mul_hom, ← Category.assoc, lift_map]
  exact (congrArg (fun k => k ≫ ρ.left) ha).trans
    ((congrArg (fun k => k.left) hm).symm.trans hb.symm)

/-- For a homomorphism `ρ : G ⟶ T` of group schemes and a map `i : F ⟶ X` over the base, a map `h`
of action products with components `ρ` and `i` commutes with the unit sections, and there is a map
of triple products that commutes with `h` along the multiplications and the projections to the last
two factors. Along the action faces the group components agree. -/
theorem exists_changeGroup_triple (i : StackInGroupoids.Hom F X) (hi : i ≫ₛ toBaseX = toBaseF)
    (a : DmStackGroupAction (G := G) F toBaseF) (b : DmStackGroupAction (G := T) X toBaseX)
    (h : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBaseF⟩).X
      (groupSchemeActionProduct T ⟨X, toBaseX⟩).X)
    (hf : h ≫ₛ actFst (G := T) toBaseX = actFst (G := G) toBaseF ≫ₛ schemeStackMap ρ.left)
    (hs : h ≫ₛ groupSchemeActionProjectionPseudofunctor T ⟨X, toBaseX⟩ =
      groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩ ≫ₛ i) :
    ∃ k : StackInGroupoids.Hom (tripDom (G := G) toBaseF) (tripDom (G := T) toBaseX),
      a.unitMap ≫ₛ h = i ≫ₛ b.unitMap ∧
      a.faceDrop ≫ₛ h = k ≫ₛ b.faceDrop ∧
      a.mulWhisker ≫ₛ h = k ≫ₛ b.mulWhisker ∧
      ((a.assoc ≫ₛ a.actWhisker) ≫ₛ h) ≫ₛ actFst (G := T) toBaseX =
        (k ≫ₛ (b.assoc ≫ₛ b.actWhisker)) ≫ₛ actFst (G := T) toBaseX := by
  let r : StackInGroupoids.Hom (schemeStack G.left) (schemeStack T.left) := schemeStackMap ρ.left
  let tF : StackInGroupoids.Hom (tripDom (G := G) toBaseF) (gSq (G := G)) := tripFst toBaseF
  let sF : StackInGroupoids.Hom (tripDom (G := G) toBaseF) F :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) toBaseF
  let tX : StackInGroupoids.Hom (tripDom (G := T) toBaseX) (gSq (G := T)) := tripFst toBaseX
  let sX : StackInGroupoids.Hom (tripDom (G := T) toBaseX) X :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := T)) toBaseX
  let prF : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBaseF⟩).X F :=
    groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩
  let prX : StackInGroupoids.Hom (groupSchemeActionProduct T ⟨X, toBaseX⟩).X X :=
    groupSchemeActionProjectionPseudofunctor T ⟨X, toBaseX⟩
  have hρ : ∀ {V : Scheme.{u}} (p : V ⟶ G.left), (p ≫ ρ.left) ≫ T.hom = p ≫ G.hom := fun p =>
    (Category.assoc p ρ.left T.hom).trans (congrArg (p ≫ ·) (Over.w ρ))
  have hq : (gSqFst (G := G) ≫ₛ r) ≫ₛ groupToBase (G := T) =
      (gSqSnd (G := G) ≫ₛ r) ≫ₛ groupToBase (G := T) := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact (hρ _).trans ((Discrete.eq_of_hom x.iso.hom).trans (hρ _).symm)
  let q : StackInGroupoids.Hom (gSq (G := G)) (gSq (G := T)) :=
    schemeStackPullbackPair (f := groupToBase (G := T)) (g := groupToBase (G := T)) _ _ hq
  have q₁ : q ≫ₛ gSqFst (G := T) = gSqFst (G := G) ≫ₛ r := schemeStackPullbackPair_fst _ _ hq
  have q₂ : q ≫ₛ gSqSnd (G := T) = gSqSnd (G := G) ≫ₛ r := schemeStackPullbackPair_snd _ _ hq
  have hk : (tF ≫ₛ q) ≫ₛ gSqToS (G := T) = (sF ≫ₛ i) ≫ₛ toBaseX := by
    refine Eq.trans ?_ ((stackHom_assoc _ _ _).trans (congrArg (sF ≫ₛ ·) hi)).symm
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact (hρ _).trans (Discrete.eq_of_hom x.iso.hom)
  let k : StackInGroupoids.Hom (tripDom (G := G) toBaseF) (tripDom (G := T) toBaseX) :=
    schemeStackPullbackPair (f := gSqToS (G := T)) (g := toBaseX) (tF ≫ₛ q) (sF ≫ₛ i) hk
  have kt : k ≫ₛ tX = tF ≫ₛ q := schemeStackPullbackPair_fst _ _ hk
  have ks : k ≫ₛ sX = sF ≫ₛ i := schemeStackPullbackPair_snd _ _ hk
  have fstF : ∀ {W : StackInGroupoids.{u}}
      (c : StackInGroupoids.Hom W (groupSchemeActionProduct G ⟨F, toBaseF⟩).X),
      (c ≫ₛ h) ≫ₛ actFst (G := T) toBaseX = (c ≫ₛ actFst (G := G) toBaseF) ≫ₛ r := fun c =>
    (stackHom_assoc _ _ _).trans ((congrArg (c ≫ₛ ·) hf).trans (stackHom_assoc _ _ _).symm)
  have sndF : ∀ {W : StackInGroupoids.{u}}
      (c : StackInGroupoids.Hom W (groupSchemeActionProduct G ⟨F, toBaseF⟩).X),
      (c ≫ₛ h) ≫ₛ prX = (c ≫ₛ prF) ≫ₛ i := fun c =>
    (stackHom_assoc _ _ _).trans ((congrArg (c ≫ₛ ·) hs).trans (stackHom_assoc _ _ _).symm)
  -- a face with group component `m` on `G` and `n` on `T`
  have face : ∀ {m : StackInGroupoids.Hom (gSq (G := G)) (schemeStack G.left)}
      {n : StackInGroupoids.Hom (gSq (G := T)) (schemeStack T.left)}
      (_ : q ≫ₛ n = m ≫ₛ r)
      {u : StackInGroupoids.Hom (tripDom (G := G) toBaseF) (schemeStack G.left)} (_ : u = tF ≫ₛ m)
      {v : StackInGroupoids.Hom (tripDom (G := T) toBaseX) (schemeStack T.left)} (_ : v = tX ≫ₛ n),
      u ≫ₛ r = k ≫ₛ v := by
    intro m n hmn u hu v hv
    subst hu hv
    refine (stackHom_assoc _ _ _).trans ((congrArg (tF ≫ₛ ·) hmn.symm).trans ?_)
    refine (stackHom_assoc _ _ _).symm.trans ((congrArg (· ≫ₛ n) kt.symm).trans ?_)
    exact stackHom_assoc _ _ _
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · apply equivariantLinearization_hbq_action_product_hom_ext
    · refine (fstF _).trans ((congrArg (· ≫ₛ r) a.unitMap_fst).trans ?_)
      refine Eq.trans ?_ ((stackHom_assoc _ _ _).trans (congrArg (i ≫ₛ ·) b.unitMap_fst)).symm
      refine Eq.trans ?_ (stackHom_assoc _ _ _)
      refine Eq.trans ?_ (congrArg (· ≫ₛ schemeStackMap ((Over.forget S).map (η[T]))) hi.symm)
      apply strongTrans_eq_of_pt (P := yoneda.obj T.left)
      intro V x
      have hη : η[G] ≫ ρ = η[T] := IsMonHom.one_hom ρ
      exact (Category.assoc _ _ _).trans (congrArg (fun k => _ ≫ k)
        (congrArg (fun k => k.left) hη))
    · refine (sndF _).trans ((congrArg (· ≫ₛ i) a.unitMap_snd).trans ?_)
      refine Eq.trans ?_ ((stackHom_assoc _ _ _).trans (congrArg (i ≫ₛ ·) b.unitMap_snd)).symm
      exact (Category.id_comp (obj := StackInGroupoids.{u}) i).trans
        (Category.comp_id (obj := StackInGroupoids.{u}) i).symm
  · apply equivariantLinearization_hbq_action_product_hom_ext
    · exact (fstF _).trans ((face q₂ a.faceDrop_fst b.faceDrop_fst).trans (stackHom_assoc _ _ _).symm)
    · refine (sndF _).trans ((congrArg (· ≫ₛ i) a.faceDrop_snd).trans ?_)
      exact ks.symm.trans ((stackHom_assoc _ _ _).trans (congrArg (k ≫ₛ ·) b.faceDrop_snd)).symm
  · apply equivariantLinearization_hbq_action_product_hom_ext
    · exact (fstF _).trans ((face (squareMap_mul ρ a b q q₁ q₂).symm a.mulWhisker_fst
        b.mulWhisker_fst).trans (stackHom_assoc _ _ _).symm)
    · refine (sndF _).trans ((congrArg (· ≫ₛ i) a.mulWhisker_snd).trans ?_)
      exact ks.symm.trans ((stackHom_assoc _ _ _).trans (congrArg (k ≫ₛ ·) b.mulWhisker_snd)).symm
  · have hF : (a.assoc ≫ₛ a.actWhisker) ≫ₛ actFst (G := G) toBaseF = tF ≫ₛ gSqFst (G := G) :=
      (stackHom_assoc _ _ _).trans ((congrArg (a.assoc ≫ₛ ·) a.actWhisker_fst).trans a.assoc_fst)
    have hX : (b.assoc ≫ₛ b.actWhisker) ≫ₛ actFst (G := T) toBaseX = tX ≫ₛ gSqFst (G := T) :=
      (stackHom_assoc _ _ _).trans ((congrArg (b.assoc ≫ₛ ·) b.actWhisker_fst).trans b.assoc_fst)
    exact (fstF _).trans ((face q₁ hF hX).trans (stackHom_assoc _ _ _).symm)

end HodgeAtoms
