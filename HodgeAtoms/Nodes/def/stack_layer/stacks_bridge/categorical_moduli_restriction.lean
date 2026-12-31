module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import StacksFrontier.AlgebraicGeometry.Stacks.ModuliProperness.ModuliSpaceProper
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_ess_surj
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_map_to_space_restriction_full

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- The universal property of a coarse map transports to the restricted category of elements. -/
@[blueprint "def.stack_layer.stacks_bridge.categorical_moduli_restriction"]
theorem isCategoricalModuliSpace_of_coarseModuliSpaceDMStack {S : Scheme.{u}}
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains S) (X : StackOver S)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hXalg : IsAlgebraicStack X.X)
    (hAX : ∃ (A : SmoothAtlas X.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S))
    (πM : EtalePresentation M.left.obj) (hπM : B.Contains πM.U)
    (p : StackOver.Hom X (StackOver.ofAlgSpace M))
    (hp : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 M.left p.left)
    (f : toCatFiberedInGroupoids B S hS X ⟶ Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
      (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor)
    (hf : ∀ a : ToBigFppfObj B S hS X,
      ∃ x : (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.obj (op a.base),
        x.1 = pt M.left.obj ((p.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber) ∧
        f.hom.obj (toCatFiberedInGroupoidsObj B S hS a) = ⟨a.base, Discrete.mk x⟩) :
    Stacks.AlgebraicGeometry.Stack.IsCategoricalModuliSpace B S hS
      ⟨_, isAlgebraicSpace_spaceRestriction B S hS M.left.obj M.left.property
        M.hom.hom πM hπM⟩ f := by
  intro W g
  obtain ⟨A₀, hA₀, q, π, hπ, ⟨e⟩⟩ := exists_spaceRestriction_iso B S hS W.obj W.property
  let A : Over (AlgSpace.ofScheme.obj S) := Over.mk
    (ObjectProperty.homMk q : (⟨A₀, hA₀⟩ : AlgSpace.{u}) ⟶ AlgSpace.ofScheme.obj S)
  let gA := g ≫ (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.inv).val
  obtain ⟨r, hr, hrUnique⟩ :=
    existsUnique_stackHom_of_restrictionMap_to_space B hS X hXalg hAX A π hπ gA
  obtain ⟨α, ⟨m⟩, hαUnique⟩ := hp.1 A.left r.left
  have hα (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj (.mk (op T))) :
      α.hom.app (op T) (pt M.left.obj ((p.left.app (.mk (op T))).toFunctor.obj x)) =
        pt A.left.obj ((r.left.app (.mk (op T))).toFunctor.obj x) :=
    (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      α.hom ((p.left.app (.mk (op T))).toFunctor.obj x)).symm.trans
      (hom_eq A.left.obj ((m.app (.mk (op T))).toNatTrans.app x))
  -- Uniqueness for the target S forces the factorization to be over S.
  let s : StackInGroupoids.Hom X.X (ofAlgSpace (AlgSpace.ofScheme.obj S)) :=
    p.left.vcomp (ofPresheafHom M.hom.hom)
  obtain ⟨β, _, hβUnique⟩ := hp.1 (AlgSpace.ofScheme.obj S) s
  have hαBase : α ≫ A.hom = M.hom := by
    refine (hβUnique _ ?_).trans (hβUnique _ ⟨Pseudofunctor.StrongTrans.Modification.id s⟩).symm
    have hs : p.left.vcomp (ofPresheafHom (α ≫ A.hom).hom) = s := by
      apply strongTrans_eq_of_pt
      intro T x
      have hpt := Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (α ≫ A.hom).hom ((p.left.app (.mk (op T))).toFunctor.obj x)
      change pt (yoneda.obj S)
        (((ofPresheafHom (α ≫ A.hom).hom).app (.mk (op T))).toFunctor.obj
          ((p.left.app (.mk (op T))).toFunctor.obj x)) =
        pt (yoneda.obj S) ((s.app (.mk (op T))).toFunctor.obj x)
      refine hpt.trans ?_
      change A.hom.hom.app (op T)
        (α.hom.app (op T) (pt M.left.obj ((p.left.app (.mk (op T))).toFunctor.obj x))) = _
      rw [hα T x]
      exact (r.str_app T x).trans (p.str_app T x).symm
    change Nonempty (Pseudofunctor.StrongTrans.Modification
      (p.left.vcomp (ofPresheafHom (α ≫ A.hom).hom)) s)
    rw [hs]
    exact ⟨Pseudofunctor.StrongTrans.Modification.id s⟩
  let R := (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor
  let Z := (spaceRestriction B S hS A.left.obj A.hom.hom).toFunctor
  let k : R ⟶ Z :=
    { app T := ↾fun z => ⟨α.hom.app (op T.unop.left.obj) z.val, by
        apply (mem_spaceRestriction_iff B S hS A.left.obj A.hom.hom T _).2
        exact (congrArg (fun f : M.left ⟶ AlgSpace.ofScheme.obj S =>
          f.hom.app (op T.unop.left.obj) z.val) hαBase).trans
          ((mem_spaceRestriction_iff B S hS M.left.obj M.hom.hom T _).1 z.property)⟩
      naturality T T' j := by
        apply ConcreteCategory.hom_ext
        intro z
        apply Subtype.ext
        exact NatTrans.naturality_apply α.hom j.unop.left.hom.op z.val }
  let l := k ≫ e.hom
  let v := f ≫ (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS l).val
  have hobjects (a : ToBigFppfObj B S hS X) :
      v.hom.obj (toCatFiberedInGroupoidsObj B S hS a) =
        g.hom.obj (toCatFiberedInGroupoidsObj B S hS a) := by
    obtain ⟨z, hz, hfx⟩ := hf a
    obtain ⟨y, hy, hgy⟩ := hr a
    let xA := toCatFiberedInGroupoidsObj B S hS a
    obtain ⟨V, w, hgx⟩ : ∃ (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (w : W.obj.obj (op V)),
        g.hom.obj xA = ⟨V, Discrete.mk w⟩ := by
      obtain ⟨V, ⟨w⟩⟩ := g.hom.obj xA
      exact ⟨V, w, rfl⟩
    have hV : V = a.base := by
      have hw := Functor.congr_obj g.hom.w xA
      change (g.hom.obj xA).base = _ at hw
      rw [hgx] at hw
      exact hw.trans (toCatFiberedInGroupoids_p_obj B S hS a)
    subst V
    have he : e.inv.app (op a.base) w = y := by
      change (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.inv).val.hom.obj
        (g.hom.obj (toCatFiberedInGroupoidsObj B S hS a)) = _ at hgy
      rw [hgx] at hgy
      have hh := (Stacks.AlgebraicGeometry.Stack.associatedMap_obj B S hS e.inv
        ⟨a.base, Discrete.mk w⟩).symm.trans hgy
      cases hh
      rfl
    have hk : k.app (op a.base) z = y :=
      Subtype.ext ((congrArg (α.hom.app (op a.base.left.obj)) hz).trans
        ((hα _ a.fiber).trans hy.symm))
    change (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS l).val.hom.obj
      (f.hom.obj (toCatFiberedInGroupoidsObj B S hS a)) = _
    rw [hfx, hgx]
    have hl : l.app (op a.base) z = w := by
      change e.hom.app (op a.base) (k.app (op a.base) z) = w
      rw [hk, ← he]
      exact congrArg (fun j => j.app (op a.base) w) e.inv_hom_id
    exact (Stacks.AlgebraicGeometry.Stack.associatedMap_obj B S hS l ⟨a.base, Discrete.mk z⟩).trans
      (congrArg (fun v' => (⟨a.base, Discrete.mk v'⟩ :
        (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS W.obj).val.obj)) hl)
  refine ⟨ObjectProperty.homMk l, ?_, ?_⟩
  · refine ⟨eqToIso (Stacks.AlgebraicGeometry.Stack.hom_ext_of_section B S hS v g fun x => ?_)⟩
    let G := toCatFiberedInGroupoidsToObj B S hS X
    let a := G.obj x
    let j : x ⟶ toCatFiberedInGroupoidsObj B S hS a := G.preimage
      (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS a).symm)
    exact (Stacks.CategoryTheory.PresheafOfCategories.sectionOfBasedFunctor_map v.hom.toFunctor v.hom.w j).symm.trans
      ((congrArg (W.obj.map ((toCatFiberedInGroupoids B S hS X).val.p.map j).op)
        (Stacks.AlgebraicGeometry.Stack.section_eq_of_obj_eq B S hS v g _ (hobjects a))).trans
        (Stacks.CategoryTheory.PresheafOfCategories.sectionOfBasedFunctor_map g.hom.toFunctor g.hom.w j))
  · intro l' hl'
    obtain ⟨i⟩ := hl'
    have hi := Stacks.AlgebraicGeometry.Stack.hom_eq_of_hom₂ B S hS i.hom
    let k' := l'.hom ≫ e.inv
    obtain ⟨α', ⟨hα'Base, hα'⟩, _⟩ :=
      existsUnique_hom_of_spaceRestriction B S hS M.left.property.isSheaf A.left.property.isSheaf
        M.hom.hom A.hom.hom πM hπM k'
    let αA' : M.left ⟶ A.left := ObjectProperty.homMk α'
    let r' : StackOver.Hom X (StackOver.ofAlgSpace A) :=
      StackOver.Hom.mk' (p.left.vcomp (ofPresheafHom α')) (fun T x => by
        have hpt := Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj α'
          ((p.left.app (.mk (op T))).toFunctor.obj x)
        change A.hom.hom.app (op T) (pt A.left.obj
          (((ofPresheafHom α').app (.mk (op T))).toFunctor.obj
            ((p.left.app (.mk (op T))).toFunctor.obj x))) = X.str x
        exact ((congrArg (A.hom.hom.app (op T)) hpt).trans
          (congrArg (fun m => m.app (op T)
            (pt M.left.obj ((p.left.app (.mk (op T))).toFunctor.obj x))) hα'Base)).trans
          (p.str_app T x))
    have hr'Left : r'.left = p.left.vcomp (ofPresheafHom α') :=
      StackOver.Hom.toStrongTrans_mk' _ _
    have hr' : r' = r := by
      apply hrUnique
      intro a
      obtain ⟨z, hz, hfx⟩ := hf a
      refine ⟨k'.app (op a.base) z, ?_, ?_⟩
      · rw [hr'Left]
        exact (hα' _ _).trans
          ((congrArg (α'.app (op a.base.left.obj)) hz).trans
            (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
              α' ((p.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber)).symm)
      · change (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.inv).val.hom.obj
          (g.hom.obj (toCatFiberedInGroupoidsObj B S hS a)) = _
        rw [← hi]
        change (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.inv).val.hom.obj
          ((Stacks.AlgebraicGeometry.Stack.associatedMap B S hS l'.hom).val.hom.obj
            (f.hom.obj (toCatFiberedInGroupoidsObj B S hS a))) = _
        rw [hfx]
        exact (congrArg (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.inv).val.hom.obj
          (Stacks.AlgebraicGeometry.Stack.associatedMap_obj B S hS l'.hom
            ⟨a.base, Discrete.mk z⟩)).trans
          (Stacks.AlgebraicGeometry.Stack.associatedMap_obj B S hS e.inv
            ⟨a.base, Discrete.mk (l'.hom.app (op a.base) z)⟩)
    have hA' : αA' = α := by
      apply hαUnique
      have hleft := hr'Left.symm.trans (congrArg Over.Hom.left hr')
      change Nonempty (Pseudofunctor.StrongTrans.Modification
        (p.left.vcomp (ofPresheafHom α')) r.left)
      rw [hleft]
      exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩
    have hkk' : k' = k := by
      apply NatTrans.ext
      funext T
      apply ConcreteCategory.hom_ext
      intro z
      apply Subtype.ext
      exact (hα' T z).trans
        (congrArg (fun v : M.left ⟶ A.left => v.hom.app (op T.unop.left.obj) z.val) hA')
    apply ObjectProperty.hom_ext
    change l'.hom = k ≫ e.hom
    rw [← hkk']
    simp [k']

end HodgeAtoms.Stack.StacksBridge
