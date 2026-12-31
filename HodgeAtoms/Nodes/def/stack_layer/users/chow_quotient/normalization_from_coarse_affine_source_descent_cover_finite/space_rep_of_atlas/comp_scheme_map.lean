module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A representation of the 2-fibre product of `ν : F ⟶ G` with a scheme test `p : h_U ⟶ G` by an
algebraic space `X` base-changes along any morphism of schemes `h : V ⟶ U`: the 2-fibre product of
`ν` with the composite test `h_V ⟶ h_U ⟶ G` is represented by the pullback of `X ⟶ h_U` along
`h_V ⟶ h_U`, with projection the second projection, and the first component of the fibre object
of the pulled-back representation at a pullback point is that of the original representation at
the first projection of the point. -/
theorem spaceRep_comp_schemeStackMap_fst {F G : SchPseudofunctor.{u}} (ν : F.StrongTrans G)
    {U V : Scheme.{u}} (p : (schemeStack U).toSchPseudofunctor.StrongTrans G)
    (R : SpaceRep ν p) (h : V ⟶ U) :
    ∃ (Rc : SpaceRep ν ((HodgeAtoms.schemeStackMap h).vcomp p))
      (e : Rc.space ≅ pullback R.toBase (yoneda.map h)),
      e.hom ≫ pullback.snd R.toBase (yoneda.map h) = Rc.toBase ∧
      (∃ hf : ∀ (b : Scheme.{u}ᵒᵖ) (x : (pullback R.toBase (yoneda.map h)).obj b),
        ((Rc.equiv b).obj (ULift.up (Discrete.mk (e.inv.app b x)))).fst =
          ((R.equiv b).obj (ULift.up (Discrete.mk
            ((pullback.fst R.toBase (yoneda.map h)).app b x)))).fst,
      ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') (x : (pullback R.toBase (yoneda.map h)).obj b),
        eqToHom (hf b' ((pullback R.toBase (yoneda.map h)).map w x)) ≫
          eqToHom (congrArg (fun y => ((R.equiv b').obj
              (ULift.up (Discrete.mk y))).fst)
            ((pullback.fst R.toBase (yoneda.map h)).naturality_apply w x)) ≫
          ((R.naturality w).hom.app (ULift.up (Discrete.mk
            ((pullback.fst R.toBase (yoneda.map h)).app b x)))).fst =
        eqToHom (congrArg (fun y => ((Rc.equiv b').obj
            (ULift.up (Discrete.mk y))).fst) (e.inv.naturality_apply w x)) ≫
          ((Rc.naturality w).hom.app (ULift.up (Discrete.mk (e.inv.app b x)))).fst ≫
          (F.map w.toLoc).toFunctor.map (eqToHom (hf b x))) := by
  classical
  have hdef : HodgeAtoms.schemeStackMap h =
      Pseudofunctor.ofPresheafMap (yoneda.map h) := rfl
  -- the defining equation of points of the pullback presheaf
  have hcond : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (pullback R.toBase (yoneda.map h)).obj b),
      R.toBase.app b ((pullback.fst R.toBase (yoneda.map h)).app b x) =
        (yoneda.map h).app b ((pullback.snd R.toBase (yoneda.map h)).app b x) := by
    intro b x
    have hc : pullback.fst R.toBase (yoneda.map h) ≫ R.toBase =
        pullback.snd R.toBase (yoneda.map h) ≫ yoneda.map h := pullback.condition
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hc b) x
  -- `schemeStackMap h` sends the point `w` to `w ≫ h`, read through `objEquiv`
  have hmap : ∀ (b : Scheme.{u}ᵒᵖ) (w : (yoneda.obj V).obj b),
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b
        ((((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w))) =
        (yoneda.map h).app b w := by
    intro b w
    rw [hdef]
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      (yoneda.map h) _
  -- the same computation for an arbitrary point of the scheme stack of `V`
  have hmap2 : ∀ (b : Scheme.{u}ᵒᵖ)
      (s : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩),
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b
        ((((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.obj s)) =
        (yoneda.map h).app b (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b s) := by
    intro b s
    rw [hdef]
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      (yoneda.map h) s
  -- the composite test applied to a point of `h_V` is the `p`-test at `w ≫ h`
  have hvcomp_obj : ∀ (b : Scheme.{u}ᵒᵖ)
      (s : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩),
      (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor.obj s =
        (p.app ⟨b⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.obj s) :=
    fun b s => rfl
  have hvcomp_map : ∀ (b : Scheme.{u}ᵒᵖ)
      (s s' : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩)
      (k : s ⟶ s'),
      (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor.map k =
        (p.app ⟨b⟩).toFunctor.map
          (((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.map k) :=
    fun b s s' k => rfl
  -- the `h_U`-point of a pullback point, seen in the fibre over `U`
  have hsnd : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (pullback R.toBase (yoneda.map h)).obj b),
      (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b x)).snd =
        ((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm
            ((pullback.snd R.toBase (yoneda.map h)).app b x)) := by
    intro b x
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).injective
    rw [← R.toBase_app, hcond b x]
    exact (hmap b _).symm
  -- the object of the target fibre product attached to a pullback point
  let Fobj : ∀ (b : Scheme.{u}ᵒᵖ),
      (pullback R.toBase (yoneda.map h)).obj b →
        CategoricalPullback (ν.app ⟨b⟩).toFunctor
          (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor :=
    fun b x => CategoricalPullback.mk
      (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b x)).fst
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm
        ((pullback.snd R.toBase (yoneda.map h)).app b x))
      ((R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b x)).iso ≪≫
        (p.app ⟨b⟩).toFunctor.mapIso (eqToIso (hsnd b x)))
  have Fobj_fst : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (pullback R.toBase (yoneda.map h)).obj b),
      (Fobj b x).fst = (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b x)).fst :=
    fun b x => rfl
  have Fobj_snd : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (pullback R.toBase (yoneda.map h)).obj b),
      (Fobj b x).snd =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm
          ((pullback.snd R.toBase (yoneda.map h)).app b x) :=
    fun b x => rfl
  have Fobj_iso : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (pullback R.toBase (yoneda.map h)).obj b),
      (Fobj b x).iso =
        (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b x)).iso ≪≫
          (p.app ⟨b⟩).toFunctor.mapIso (eqToIso (hsnd b x)) :=
    fun b x => rfl
  -- the `h_U`-point `w ≫ h`, for a point `s` of the scheme stack of `V`
  have hs_c : ∀ (b : Scheme.{u}ᵒᵖ)
      (c : CategoricalPullback (ν.app ⟨b⟩).toFunctor
        (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor),
      ((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.obj c.snd =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
          ((yoneda.map h).app b
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b c.snd)) := by
    intro b c
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).injective
    rw [hmap2]
    exact (Equiv.apply_symm_apply _ _).symm
  -- the corresponding object of `ν ×_G h_U`
  let toR : ∀ (b : Scheme.{u}ᵒᵖ),
      CategoricalPullback (ν.app ⟨b⟩).toFunctor
          (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor →
        CategoricalPullback (ν.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor :=
    fun b c => CategoricalPullback.mk c.fst
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
        ((yoneda.map h).app b
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b c.snd)))
      (c.iso ≪≫ (p.app ⟨b⟩).toFunctor.mapIso (eqToIso (hs_c b c)))
  have toR_fst : ∀ (b : Scheme.{u}ᵒᵖ)
      (c : CategoricalPullback (ν.app ⟨b⟩).toFunctor
        (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor),
      (toR b c).fst = c.fst := fun b c => rfl
  have toR_snd : ∀ (b : Scheme.{u}ᵒᵖ)
      (c : CategoricalPullback (ν.app ⟨b⟩).toFunctor
        (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor),
      (toR b c).snd =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
          ((yoneda.map h).app b
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b c.snd)) :=
    fun b c => rfl
  have toR_iso : ∀ (b : Scheme.{u}ᵒᵖ)
      (c : CategoricalPullback (ν.app ⟨b⟩).toFunctor
        (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor),
      (toR b c).iso = c.iso ≪≫ (p.app ⟨b⟩).toFunctor.mapIso (eqToIso (hs_c b c)) :=
    fun b c => rfl
  -- morphisms in a scheme-stack fibre are unique
  have hsub : ∀ {W : Scheme.{u}} (b : Scheme.{u}ᵒᵖ)
      {s s' : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩} (f g : s ⟶ s'), f = g := by
    intro W b s s' f g
    have hss : s = s' := ULift.ext (Discrete.ext
      (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj W) f))
    subst hss
    exact Discrete.hom_eq
  have heqToIso_hom : ∀ {C : Type u} [Category.{u} C] {x y : C} (hh : x = y),
      (eqToIso hh).hom = eqToHom hh := fun hh => rfl
  -- a morphism of the target fibre product gives one of `ν ×_G h_U`
  let toRmap : ∀ (b : Scheme.{u}ᵒᵖ)
      {c d : CategoricalPullback (ν.app ⟨b⟩).toFunctor
        (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor},
      (c ⟶ d) → (toR b c ⟶ toR b d) :=
    fun b {c d} k =>
      let hsU : (toR b c).snd ⟶ (toR b d).snd :=
        Pseudofunctor.ofPresheaf.homMk (X := b)
          (congrArg ((yoneda.map h).app b)
            (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) k.snd))
      ⟨k.fst, hsU, by
        have hdis : eqToHom (hs_c b c) ≫ hsU =
            ((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.map k.snd ≫
              eqToHom (hs_c b d) := hsub b _ _
        exact calc (ν.app ⟨b⟩).toFunctor.map k.fst ≫ (toR b d).iso.hom
            = (ν.app ⟨b⟩).toFunctor.map k.fst ≫
              (d.iso.hom ≫ (p.app ⟨b⟩).toFunctor.map (eqToHom (hs_c b d))) := rfl
          _ = ((ν.app ⟨b⟩).toFunctor.map k.fst ≫ d.iso.hom) ≫
              (p.app ⟨b⟩).toFunctor.map (eqToHom (hs_c b d)) :=
              (Category.assoc _ _ _).symm
          _ = (c.iso.hom ≫
              (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor.map k.snd) ≫
              (p.app ⟨b⟩).toFunctor.map (eqToHom (hs_c b d)) :=
              congrArg (fun t => t ≫ (p.app ⟨b⟩).toFunctor.map (eqToHom (hs_c b d))) k.w
          _ = c.iso.hom ≫ ((p.app ⟨b⟩).toFunctor.map
                (((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.map k.snd) ≫
              (p.app ⟨b⟩).toFunctor.map (eqToHom (hs_c b d))) :=
              (Category.assoc _ _ _).trans
                (congrArg (fun t => c.iso.hom ≫ t)
                  (congrArg (fun t => t ≫ (p.app ⟨b⟩).toFunctor.map (eqToHom (hs_c b d)))
                    (hvcomp_map b c.snd d.snd k.snd)))
          _ = c.iso.hom ≫ (p.app ⟨b⟩).toFunctor.map
              (((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.map k.snd ≫
                eqToHom (hs_c b d)) :=
              congrArg (fun t => c.iso.hom ≫ t)
                (((p.app ⟨b⟩).toFunctor.map_comp _ _).symm)
          _ = c.iso.hom ≫ (p.app ⟨b⟩).toFunctor.map (eqToHom (hs_c b c) ≫ hsU) :=
              congrArg (fun t => c.iso.hom ≫ (p.app ⟨b⟩).toFunctor.map t) hdis.symm
          _ = (c.iso.hom ≫ (p.app ⟨b⟩).toFunctor.map (eqToHom (hs_c b c))) ≫
              (p.app ⟨b⟩).toFunctor.map hsU :=
              (congrArg (fun t => c.iso.hom ≫ t)
                ((p.app ⟨b⟩).toFunctor.map_comp _ _)).trans
                (Category.assoc _ _ _).symm
          _ = (toR b c).iso.hom ≫ (p.app ⟨b⟩).toFunctor.map hsU := rfl⟩
  have toRmap_fst : ∀ (b : Scheme.{u}ᵒᵖ)
      {c d : CategoricalPullback (ν.app ⟨b⟩).toFunctor
        (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor}
      (k : c ⟶ d), (toRmap b k).fst = k.fst :=
    fun b {c d} k => rfl
  -- both fibre products are thin
  have htarg : ∀ (b : Scheme.{u}ᵒᵖ)
      (c d : CategoricalPullback (ν.app ⟨b⟩).toFunctor
        (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor),
      Subsingleton (c ⟶ d) := by
    intro b c d
    constructor
    intro k l
    have hfst : k.fst = l.fst := by
      have hEq := (R.subsingleton_hom b (toR b c) (toR b d)).elim
        (toRmap b k) (toRmap b l)
      have h2 := congrArg CategoricalPullback.Hom.fst hEq
      exact h2
    exact CategoricalPullback.hom_ext hfst (hsub b _ _)
  -- points of the pullback presheaf are determined by their two components
  have hXext : ∀ (b : Scheme.{u}ᵒᵖ)
      {x y : (pullback R.toBase (yoneda.map h)).obj b},
      (pullback.fst R.toBase (yoneda.map h)).app b x =
        (pullback.fst R.toBase (yoneda.map h)).app b y →
      (pullback.snd R.toBase (yoneda.map h)).app b x =
        (pullback.snd R.toBase (yoneda.map h)).app b y →
      x = y := by
    intro b x y hf hs
    have hmor : yonedaEquiv.symm x = yonedaEquiv.symm y := by
      apply pullback.hom_ext
      · apply yonedaEquiv.injective
        simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hf
      · apply yonedaEquiv.injective
        simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hs
    calc x = yonedaEquiv (yonedaEquiv.symm x) := (Equiv.apply_symm_apply _ _).symm
      _ = yonedaEquiv (yonedaEquiv.symm y) := congrArg _ hmor
      _ = y := Equiv.apply_symm_apply _ _
  -- the projection of `R.pointOf (toR b c)` to `h_U` is `w ≫ h`
  have hcondR : ∀ (b : Scheme.{u}ᵒᵖ)
      (c : CategoricalPullback (ν.app ⟨b⟩).toFunctor
        (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor),
      R.toBase.app b (R.pointOf (toR b c)) =
        (yoneda.map h).app b
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b c.snd) := by
    intro b c
    obtain ⟨e⟩ := (R.pointOf_eq_iff (c := toR b c)
      (d := R.objOf (R.pointOf (toR b c)))).1 (R.pointOf_objOf _).symm
    calc R.toBase.app b (R.pointOf (toR b c))
        = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b
          (R.objOf (R.pointOf (toR b c))).snd := R.toBase_app b _
      _ = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b (toR b c).snd :=
          (hom_eq (yoneda.obj U) (T := b.unop) e.hom.snd).symm
      _ = (yoneda.map h).app b
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b c.snd) := rfl
  -- the lift defining the pullback point of `c`
  have hcondLift : ∀ (b : Scheme.{u}ᵒᵖ)
      (c : CategoricalPullback (ν.app ⟨b⟩).toFunctor
        (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor),
      yonedaEquiv.symm (R.pointOf (toR b c)) ≫ R.toBase =
        yoneda.map (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b c.snd) ≫
          yoneda.map h := by
    intro b c
    apply yonedaEquiv.injective
    simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hw : yonedaEquiv (show yoneda.obj b.unop ⟶ yoneda.obj V from
        yoneda.map (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b c.snd)) =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b c.snd := by
      show (yoneda.map (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b c.snd)).app
        (op b.unop) (𝟙 b.unop) =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b c.snd
      simp
    rw [hw]
    exact hcondR b c
  -- the pullback point attached to an object of the target fibre product
  let px : ∀ (b : Scheme.{u}ᵒᵖ),
      CategoricalPullback (ν.app ⟨b⟩).toFunctor
          (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor →
        (pullback R.toBase (yoneda.map h)).obj b :=
    fun b c => (pullback.lift (yonedaEquiv.symm (R.pointOf (toR b c)))
      (yoneda.map (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b c.snd))
      (hcondLift b c)).app b (𝟙 b.unop)
  have hpx_fst : ∀ (b : Scheme.{u}ᵒᵖ)
      (c : CategoricalPullback (ν.app ⟨b⟩).toFunctor
        (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor),
      (pullback.fst R.toBase (yoneda.map h)).app b (px b c) = R.pointOf (toR b c) := by
    intro b c
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_fst _ _ (hcondLift b c)) b) (𝟙 b.unop)
    have h2 : (yonedaEquiv.symm (R.pointOf (toR b c))).app (op b.unop) (𝟙 b.unop) =
        R.pointOf (toR b c) := by
      rw [yonedaEquiv_symm_app]
      simp
    exact h1.trans h2
  have hpx_snd : ∀ (b : Scheme.{u}ᵒᵖ)
      (c : CategoricalPullback (ν.app ⟨b⟩).toFunctor
        (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor),
      (pullback.snd R.toBase (yoneda.map h)).app b (px b c) =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b c.snd := by
    intro b c
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_snd _ _ (hcondLift b c)) b) (𝟙 b.unop)
    have h2 : (yoneda.map
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b c.snd)).app
          (op b.unop) (𝟙 b.unop) =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b c.snd := by simp
    exact h1.trans h2
  -- the fibre functor of the representing space
  let E : ∀ (b : Scheme.{u}ᵒᵖ),
      (Pseudofunctor.ofPresheaf.{u + 1} (pullback R.toBase (yoneda.map h))).obj ⟨b⟩ ⥤
        CategoricalPullback (ν.app ⟨b⟩).toFunctor
          (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor :=
    fun b =>
      { obj := fun M => Fobj b
          (Pseudofunctor.ofPresheaf.objEquiv
            (P := pullback R.toBase (yoneda.map h)) b M)
        map := fun {M N} k => eqToHom (congrArg (Fobj b)
          (Pseudofunctor.ofPresheaf.eq_of_hom
            (P := pullback R.toBase (yoneda.map h)) k))
        map_id := fun M => (htarg b _ _).elim _ _
        map_comp := fun k l => (htarg b _ _).elim _ _ }
  have E_obj : ∀ (b : Scheme.{u}ᵒᵖ)
      (M : (Pseudofunctor.ofPresheaf.{u + 1}
        (pullback R.toBase (yoneda.map h))).obj ⟨b⟩),
      (E b).obj M = Fobj b
        (Pseudofunctor.ofPresheaf.objEquiv (P := pullback R.toBase (yoneda.map h)) b M) :=
    fun b M => rfl
  -- the object of the target fibre product attached to `px b c` is `c`
  have hEss : ∀ (b : Scheme.{u}ᵒᵖ)
      (c : CategoricalPullback (ν.app ⟨b⟩).toFunctor
        (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor),
      Nonempty (Fobj b (px b c) ≅ c) := by
    intro b c
    obtain ⟨eR⟩ := (R.pointOf_eq_iff (c := toR b c)
      (d := R.objOf (R.pointOf (toR b c)))).1 (R.pointOf_objOf _).symm
    let eR' : toR b c ≅ R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b (px b c)) :=
      eR ≪≫ eqToIso (congrArg R.objOf (hpx_fst b c).symm)
    have hsw : (Fobj b (px b c)).snd = c.snd :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).injective (hpx_snd b c)
    refine ⟨CategoricalPullback.mkIso
      ((CategoricalPullback.π₁ _ _).mapIso eR'.symm) (eqToIso hsw) ?_⟩
    show (ν.app ⟨b⟩).toFunctor.map eR'.inv.fst ≫ c.iso.hom =
      ((R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b (px b c))).iso.hom ≫
        (p.app ⟨b⟩).toFunctor.map (eqToHom (hsnd b (px b c)))) ≫
        (((HodgeAtoms.schemeStackMap h).vcomp p).app ⟨b⟩).toFunctor.map (eqToHom hsw)
    haveI : IsIso (eqToHom (hs_c b c)) :=
      ⟨⟨eqToHom (hs_c b c).symm, hsub b _ _, hsub b _ _⟩⟩
    haveI : IsIso ((p.app ⟨b⟩).toFunctor.map (eqToHom (hs_c b c))) :=
      ⟨⟨(p.app ⟨b⟩).toFunctor.map (eqToHom (hs_c b c).symm),
        ((p.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans
          ((congrArg ((p.app ⟨b⟩).toFunctor.map) (hsub b _ _)).trans
            ((p.app ⟨b⟩).toFunctor.map_id _)),
        ((p.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans
          ((congrArg ((p.app ⟨b⟩).toFunctor.map) (hsub b _ _)).trans
            ((p.app ⟨b⟩).toFunctor.map_id _))⟩⟩
    apply (cancel_mono ((p.app ⟨b⟩).toFunctor.map (eqToHom (hs_c b c)))).mp
    have hdis3 : eqToHom (hsnd b (px b c)) ≫
          ((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.map (eqToHom hsw) ≫
          eqToHom (hs_c b c) = eR'.inv.snd := hsub b _ _
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (b := (ν.app ⟨b⟩).toFunctor.map eR'.inv.fst ≫ (toR b c).iso.hom) ?_ ?_
    · exact rfl
    refine Eq.trans eR'.inv.w ?_
    refine Eq.trans (b := (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
        (px b c))).iso.hom ≫ (p.app ⟨b⟩).toFunctor.map
        (eqToHom (hsnd b (px b c)) ≫
          ((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.map (eqToHom hsw) ≫
          eqToHom (hs_c b c))) ?_ ?_
    · exact congrArg (fun t => (R.objOf ((pullback.fst R.toBase
          (yoneda.map h)).app b (px b c))).iso.hom ≫
          (p.app ⟨b⟩).toFunctor.map t) hdis3.symm
    refine Eq.trans (b := (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
        (px b c))).iso.hom ≫ ((p.app ⟨b⟩).toFunctor.map (eqToHom (hsnd b (px b c))) ≫
          ((p.app ⟨b⟩).toFunctor.map
            (((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.map (eqToHom hsw)) ≫
          (p.app ⟨b⟩).toFunctor.map (eqToHom (hs_c b c))))) ?_ ?_
    · exact (congrArg (fun t => (R.objOf ((pullback.fst R.toBase
          (yoneda.map h)).app b (px b c))).iso.hom ≫ t)
        ((p.app ⟨b⟩).toFunctor.map_comp _ _)).trans
        (congrArg (fun t => (R.objOf ((pullback.fst R.toBase
          (yoneda.map h)).app b (px b c))).iso.hom ≫ t)
        (congrArg (fun t => (p.app ⟨b⟩).toFunctor.map (eqToHom (hsnd b (px b c))) ≫ t)
          ((p.app ⟨b⟩).toFunctor.map_comp _ _)))
    · exact ((Category.assoc _ _ _).symm.trans
        (congrArg (fun t => ((R.objOf ((pullback.fst R.toBase
            (yoneda.map h)).app b (px b c))).iso.hom ≫
            (p.app ⟨b⟩).toFunctor.map (eqToHom (hsnd b (px b c)))) ≫ t)
          (congrArg (fun t => t ≫ (p.app ⟨b⟩).toFunctor.map (eqToHom (hs_c b c)))
            (hvcomp_map b _ _ (eqToHom hsw)).symm))).trans
        (Category.assoc _ _ _).symm
  -- the fibre functor is an equivalence
  have hEquiv : ∀ (b : Scheme.{u}ᵒᵖ), (E b).IsEquivalence := by
    intro b
    haveI := R.isEquivalence b
    refine { faithful := ⟨fun _ => Discrete.hom_eq⟩
             full := ⟨fun {M N} k => ?_⟩
             essSurj := ⟨fun c => ?_⟩ }
    · -- fullness: a morphism between values of `E` forces the points to be equal
      have hsnd_eq : (pullback.snd R.toBase (yoneda.map h)).app b
            (Pseudofunctor.ofPresheaf.objEquiv (P := pullback R.toBase (yoneda.map h)) b M) =
          (pullback.snd R.toBase (yoneda.map h)).app b
            (Pseudofunctor.ofPresheaf.objEquiv (P := pullback R.toBase (yoneda.map h)) b N) :=
        Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) k.snd
      have hU : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b
            (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M))).snd =
          Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b
            (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b N))).snd :=
        calc Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b
              (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
                (Pseudofunctor.ofPresheaf.objEquiv
                  (P := pullback R.toBase (yoneda.map h)) b M))).snd
            = R.toBase.app b ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M)) :=
              (R.toBase_app b _).symm
          _ = (yoneda.map h).app b ((pullback.snd R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M)) :=
              hcond b _
          _ = (yoneda.map h).app b ((pullback.snd R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b N)) :=
              congrArg _ hsnd_eq
          _ = R.toBase.app b ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b N)) := (hcond b _).symm
          _ = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b
              (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
                (Pseudofunctor.ofPresheaf.objEquiv
                  (P := pullback R.toBase (yoneda.map h)) b N))).snd :=
              R.toBase_app b _
      let homU : (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
            (Pseudofunctor.ofPresheaf.objEquiv
              (P := pullback R.toBase (yoneda.map h)) b M))).snd ⟶
          (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
            (Pseudofunctor.ofPresheaf.objEquiv
              (P := pullback R.toBase (yoneda.map h)) b N))).snd :=
        Pseudofunctor.ofPresheaf.homMk (X := b) hU
      let kR : R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
            (Pseudofunctor.ofPresheaf.objEquiv
              (P := pullback R.toBase (yoneda.map h)) b M)) ⟶
          R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
            (Pseudofunctor.ofPresheaf.objEquiv
              (P := pullback R.toBase (yoneda.map h)) b N)) :=
        ⟨k.fst, homU, by
          have hdis2 : eqToHom (hsnd b
                (Pseudofunctor.ofPresheaf.objEquiv
                  (P := pullback R.toBase (yoneda.map h)) b M)) ≫
                ((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.map k.snd =
              homU ≫ eqToHom (hsnd b
                (Pseudofunctor.ofPresheaf.objEquiv
                  (P := pullback R.toBase (yoneda.map h)) b N)) := hsub b _ _
          apply (cancel_mono ((p.app ⟨b⟩).toFunctor.map
            (eqToHom (hsnd b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b N))))).mp
          refine Eq.trans (Category.assoc _ _ _) ?_
          refine Eq.trans k.w ?_
          refine Eq.trans (b := (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M))).iso.hom ≫
            ((p.app ⟨b⟩).toFunctor.map (eqToHom (hsnd b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M))) ≫
              (p.app ⟨b⟩).toFunctor.map
                (((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.map k.snd))) ?_ ?_
          · exact (Category.assoc _ _ _).trans
                  (congrArg (fun t => (R.objOf ((pullback.fst R.toBase
                      (yoneda.map h)).app b
                      (Pseudofunctor.ofPresheaf.objEquiv
                        (P := pullback R.toBase (yoneda.map h)) b M))).iso.hom ≫ t)
                    (congrArg (fun t => (p.app ⟨b⟩).toFunctor.map (eqToHom (hsnd b
                        (Pseudofunctor.ofPresheaf.objEquiv
                          (P := pullback R.toBase (yoneda.map h)) b M))) ≫ t)
                      (hvcomp_map b _ _ k.snd)))
          refine Eq.trans (b := (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M))).iso.hom ≫
            (p.app ⟨b⟩).toFunctor.map (eqToHom (hsnd b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M)) ≫
              ((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.map k.snd)) ?_ ?_
          · exact
                congrArg (fun t => (R.objOf ((pullback.fst R.toBase
                    (yoneda.map h)).app b
                    (Pseudofunctor.ofPresheaf.objEquiv
                      (P := pullback R.toBase (yoneda.map h)) b M))).iso.hom ≫ t)
                  (((p.app ⟨b⟩).toFunctor.map_comp _ _).symm)
          refine Eq.trans (b := (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M))).iso.hom ≫
            (p.app ⟨b⟩).toFunctor.map (homU ≫ eqToHom (hsnd b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b N)))) ?_ ?_
          · exact
                congrArg (fun t => (R.objOf ((pullback.fst R.toBase
                    (yoneda.map h)).app b
                    (Pseudofunctor.ofPresheaf.objEquiv
                      (P := pullback R.toBase (yoneda.map h)) b M))).iso.hom ≫
                    (p.app ⟨b⟩).toFunctor.map t) hdis2
          · exact
                (congrArg (fun t => (R.objOf ((pullback.fst R.toBase
                    (yoneda.map h)).app b
                    (Pseudofunctor.ofPresheaf.objEquiv
                      (P := pullback R.toBase (yoneda.map h)) b M))).iso.hom ≫ t)
                  ((p.app ⟨b⟩).toFunctor.map_comp _ _)).trans
                  (Category.assoc _ _ _).symm⟩
      have hfst : (pullback.fst R.toBase (yoneda.map h)).app b
            (Pseudofunctor.ofPresheaf.objEquiv
              (P := pullback R.toBase (yoneda.map h)) b M) =
          (pullback.fst R.toBase (yoneda.map h)).app b
            (Pseudofunctor.ofPresheaf.objEquiv
              (P := pullback R.toBase (yoneda.map h)) b N) := by
        obtain ⟨f, -⟩ := (R.equiv b).map_surjective kR
        exact hom_eq R.space f
      exact ⟨Pseudofunctor.ofPresheaf.homMk (X := b) (hXext b hfst hsnd_eq),
        (htarg b _ _).elim _ _⟩
    · exact ⟨⟨⟨px b c⟩⟩, hEss b c⟩
  -- compatibility of `E` with restriction
  have hNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      ((Pseudofunctor.ofPresheaf.{u + 1}
          (pullback R.toBase (yoneda.map h))).map u.toLoc).toFunctor ⋙ E b' ≅
        E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν
          ((HodgeAtoms.schemeStackMap h).vcomp p) u := by
    intro b b' u
    have hpxeq : ∀ (M : (Pseudofunctor.ofPresheaf.{u + 1}
          (pullback R.toBase (yoneda.map h))).obj ⟨b⟩),
        px b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν
            ((HodgeAtoms.schemeStackMap h).vcomp p) u).obj
          (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
            (P := pullback R.toBase (yoneda.map h)) b M))) =
          (pullback R.toBase (yoneda.map h)).map u
            (Pseudofunctor.ofPresheaf.objEquiv
              (P := pullback R.toBase (yoneda.map h)) b M) := by
      intro M
      -- the corresponding object of `ν ×_G h_U` over `b'`
      have hsnd3 : (toR b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν
              ((HodgeAtoms.schemeStackMap h).vcomp p) u).obj
            (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
              (P := pullback R.toBase (yoneda.map h)) b M)))).snd =
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν p u).obj
            (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M)))).snd := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b').injective
        calc Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b'
              (toR b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν
                  ((HodgeAtoms.schemeStackMap h).vcomp p) u).obj
                (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
                  (P := pullback R.toBase (yoneda.map h)) b M)))).snd
            = (yoneda.map h).app b'
              (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b'
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν
                    ((HodgeAtoms.schemeStackMap h).vcomp p) u).obj
                  (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M))).snd) := rfl
          _ = (yoneda.map h).app b' ((yoneda.obj V).map u
              ((pullback.snd R.toBase (yoneda.map h)).app b
                (Pseudofunctor.ofPresheaf.objEquiv
                  (P := pullback R.toBase (yoneda.map h)) b M))) :=
              congrArg _ (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
                (P := yoneda.obj V) u.toLoc _)
          _ = (yoneda.obj U).map u ((yoneda.map h).app b
              ((pullback.snd R.toBase (yoneda.map h)).app b
                (Pseudofunctor.ofPresheaf.objEquiv
                  (P := pullback R.toBase (yoneda.map h)) b M))) := by
              show ((u.unop ≫ (pullback.snd R.toBase (yoneda.map h)).app b
                  (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M)) ≫ h) =
                (u.unop ≫ ((pullback.snd R.toBase (yoneda.map h)).app b
                    (Pseudofunctor.ofPresheaf.objEquiv
                      (P := pullback R.toBase (yoneda.map h)) b M) ≫ h))
              exact Category.assoc _ _ _
          _ = (yoneda.obj U).map u (R.toBase.app b
              ((pullback.fst R.toBase (yoneda.map h)).app b
                (Pseudofunctor.ofPresheaf.objEquiv
                  (P := pullback R.toBase (yoneda.map h)) b M))) :=
              congrArg _ (hcond b _).symm
          _ = (yoneda.obj U).map u
              (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b
                (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
                  (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M))).snd) :=
              congrArg _ (R.toBase_app b _)
          _ = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b'
              (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν p u).obj
                (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
                  (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M)))).snd) :=
              (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
                (P := yoneda.obj U) u.toLoc _).symm
      obtain ⟨isoIR⟩ : Nonempty (toR b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν
              ((HodgeAtoms.schemeStackMap h).vcomp p) u).obj
            (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
              (P := pullback R.toBase (yoneda.map h)) b M))) ≅
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν p u).obj
            (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M)))) :=
        by
          refine ⟨CategoricalPullback.mkIso (Iso.refl _) (eqToIso hsnd3) ?_⟩
          have hvnat : (((HodgeAtoms.schemeStackMap h).vcomp p).naturality u.toLoc).inv.toNatTrans.app
                (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
                  (P := pullback R.toBase (yoneda.map h)) b M)).snd =
              (p.naturality u.toLoc).inv.toNatTrans.app
                (((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.obj
                  (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M)).snd) ≫
              (p.app ⟨b'⟩).toFunctor.map
                (((HodgeAtoms.schemeStackMap h).naturality u.toLoc).inv.toNatTrans.app
                  (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M)).snd) :=
            Pseudofunctor.StrongTrans.comp_naturality_inv_app
              (HodgeAtoms.schemeStackMap h) p u.toLoc _
          have hpnat : (G.map u.toLoc).toFunctor.map
                ((p.app ⟨b⟩).toFunctor.map
                  (eqToHom (hsnd b (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M)))) ≫
              (p.naturality u.toLoc).inv.toNatTrans.app
                (((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.obj
                  (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M)).snd) =
              (p.naturality u.toLoc).inv.toNatTrans.app
                (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
                  (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M))).snd ≫
              (p.app ⟨b'⟩).toFunctor.map
                (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map
                  (eqToHom (hsnd b (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M)))) :=
            (p.naturality u.toLoc).inv.toNatTrans.naturality
              (eqToHom (hsnd b (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M)))
          show (ν.app ⟨b'⟩).toFunctor.map (𝟙 _) ≫
              ((ν.naturality u.toLoc).hom.toNatTrans.app
                (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
                  (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M))).fst ≫
               (G.map u.toLoc).toFunctor.map
                (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
                  (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M))).iso.hom ≫
               (p.naturality u.toLoc).inv.toNatTrans.app
                (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
                  (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M))).snd) =
            ((((ν.naturality u.toLoc).hom.toNatTrans.app
                (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
                  (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M))).fst ≫
             (G.map u.toLoc).toFunctor.map
                ((R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
                    (Pseudofunctor.ofPresheaf.objEquiv
                      (P := pullback R.toBase (yoneda.map h)) b M))).iso.hom ≫
                 (p.app ⟨b⟩).toFunctor.map
                  (eqToHom (hsnd b (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M)))) ≫
             (((HodgeAtoms.schemeStackMap h).vcomp p).naturality u.toLoc).inv.toNatTrans.app
                (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
                  (P := pullback R.toBase (yoneda.map h)) b M)).snd) ≫
            (p.app ⟨b'⟩).toFunctor.map
              (eqToHom (hs_c b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν
                  ((HodgeAtoms.schemeStackMap h).vcomp p) u).obj
                (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
                  (P := pullback R.toBase (yoneda.map h)) b M))))) ) ≫
            (p.app ⟨b'⟩).toFunctor.map (eqToHom hsnd3))
          simp only [Functor.map_comp, Category.assoc]
          have hid : (ν.app ⟨b'⟩).toFunctor.map
              (𝟙 ((F.map u.toLoc).toFunctor.obj
                (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
                  (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M))).fst)) =
            𝟙 ((ν.app ⟨b'⟩).toFunctor.obj ((F.map u.toLoc).toFunctor.obj
                (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
                  (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M))).fst)) :=
            (ν.app ⟨b'⟩).toFunctor.map_id _
          rw [hid, Category.id_comp, hvnat]
          set a1 := (ν.naturality u.toLoc).hom.toNatTrans.app
            (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M))).fst with hA
          set b1 := (G.map u.toLoc).toFunctor.map
            (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M))).iso.hom with hB
          set c1 := (G.map u.toLoc).toFunctor.map
            ((p.app ⟨b⟩).toFunctor.map
              (eqToHom (hsnd b (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M)))) with hC
          set d1 := (p.naturality u.toLoc).inv.toNatTrans.app
            (((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.obj
              (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M)).snd) with hD
          set dr1 := (p.naturality u.toLoc).inv.toNatTrans.app
            (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M))).snd with hDR
          set u0 := ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map
            (eqToHom (hsnd b (Pseudofunctor.ofPresheaf.objEquiv
              (P := pullback R.toBase (yoneda.map h)) b M))) with hU0
          set s0 := ((HodgeAtoms.schemeStackMap h).naturality u.toLoc).inv.toNatTrans.app
            (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
              (P := pullback R.toBase (yoneda.map h)) b M)).snd with hS0
          set h0 := eqToHom (hs_c b'
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν
                ((HodgeAtoms.schemeStackMap h).vcomp p) u).obj
              (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M)))) with hH0
          set g0 := eqToHom hsnd3 with hG0
          set gu := (p.app ⟨b'⟩).toFunctor.map u0 with hGU
          set e1 := (p.app ⟨b'⟩).toFunctor.map s0 with hE
          set f1 := (p.app ⟨b'⟩).toFunctor.map h0 with hFf
          set g1 := (p.app ⟨b'⟩).toFunctor.map g0 with hGg
          have hpnat1 : c1 ≫ d1 = dr1 ≫ gu := hpnat
          have hcomp : u0 ≫ s0 ≫ h0 ≫ g0 = 𝟙 _ := hsub b' _ _
          refine Eq.trans (b := ((a1 ≫ (b1 ≫ ((dr1 ≫ gu) ≫ e1))) ≫ f1) ≫ g1) ?_ ?_
          · refine Eq.trans (b := a1 ≫ b1 ≫ dr1 ≫ gu ≫ e1 ≫ f1 ≫ g1) ?_ ?_
            · refine Eq.trans
                (b := a1 ≫ b1 ≫ dr1 ≫ (p.app ⟨b'⟩).toFunctor.map (u0 ≫ s0 ≫ h0 ≫ g0)) ?_ ?_
              · exact (((congrArg
                    (fun t => a1 ≫ b1 ≫ dr1 ≫ (p.app ⟨b'⟩).toFunctor.map t) hcomp).trans
                  (congrArg (fun t => a1 ≫ b1 ≫ dr1 ≫ t)
                    ((p.app ⟨b'⟩).toFunctor.map_id _))).trans
                  (congrArg (fun t => a1 ≫ b1 ≫ t) (Category.comp_id _))).symm
              · exact congrArg (fun t => a1 ≫ b1 ≫ dr1 ≫ t)
                  (((p.app ⟨b'⟩).toFunctor.map_comp u0 (s0 ≫ h0 ≫ g0)).trans
                    ((congrArg (fun t => gu ≫ t)
                        ((p.app ⟨b'⟩).toFunctor.map_comp s0 (h0 ≫ g0))).trans
                      (congrArg (fun t => gu ≫ e1 ≫ t)
                        ((p.app ⟨b'⟩).toFunctor.map_comp h0 g0))))
            · refine Eq.trans (b := a1 ≫ b1 ≫ dr1 ≫ gu ≫ ((e1 ≫ f1) ≫ g1))
                (congrArg (fun t => a1 ≫ b1 ≫ dr1 ≫ gu ≫ t)
                  (Category.assoc e1 f1 g1).symm) ?_
              refine Eq.trans (b := a1 ≫ b1 ≫ dr1 ≫ ((gu ≫ (e1 ≫ f1)) ≫ g1))
                (congrArg (fun t => a1 ≫ b1 ≫ dr1 ≫ t)
                  (Category.assoc gu (e1 ≫ f1) g1).symm) ?_
              refine Eq.trans (b := a1 ≫ b1 ≫ dr1 ≫ (((gu ≫ e1) ≫ f1) ≫ g1))
                (congrArg (fun t => a1 ≫ b1 ≫ dr1 ≫ t ≫ g1)
                  (Category.assoc gu e1 f1).symm) ?_
              refine Eq.trans (b := a1 ≫ b1 ≫ ((dr1 ≫ ((gu ≫ e1) ≫ f1)) ≫ g1))
                (congrArg (fun t => a1 ≫ b1 ≫ t)
                  (Category.assoc dr1 ((gu ≫ e1) ≫ f1) g1).symm) ?_
              refine Eq.trans (b := a1 ≫ b1 ≫ (((dr1 ≫ (gu ≫ e1)) ≫ f1) ≫ g1))
                (congrArg (fun t => a1 ≫ b1 ≫ t ≫ g1)
                  (Category.assoc dr1 (gu ≫ e1) f1).symm) ?_
              refine Eq.trans (b := a1 ≫ b1 ≫ ((((dr1 ≫ gu) ≫ e1) ≫ f1) ≫ g1))
                (congrArg (fun t => a1 ≫ b1 ≫ (t ≫ f1) ≫ g1)
                  (Category.assoc dr1 gu e1).symm) ?_
              refine Eq.trans (b := a1 ≫ ((b1 ≫ (((dr1 ≫ gu) ≫ e1) ≫ f1)) ≫ g1))
                (congrArg (fun t => a1 ≫ t)
                  (Category.assoc b1 (((dr1 ≫ gu) ≫ e1) ≫ f1) g1).symm) ?_
              refine Eq.trans (b := a1 ≫ (((b1 ≫ ((dr1 ≫ gu) ≫ e1)) ≫ f1) ≫ g1))
                (congrArg (fun t => a1 ≫ t ≫ g1)
                  (Category.assoc b1 ((dr1 ≫ gu) ≫ e1) f1).symm) ?_
              refine Eq.trans (b := (a1 ≫ (((b1 ≫ ((dr1 ≫ gu) ≫ e1)) ≫ f1))) ≫ g1)
                (Category.assoc a1 (((b1 ≫ ((dr1 ≫ gu) ≫ e1)) ≫ f1)) g1).symm ?_
              exact congrArg (fun t => t ≫ g1)
                (Category.assoc a1 (b1 ≫ ((dr1 ≫ gu) ≫ e1)) f1).symm
          · exact congrArg (fun t => ((a1 ≫ t) ≫ f1) ≫ g1)
              (((Category.assoc b1 (dr1 ≫ gu) e1).symm).trans
                ((congrArg (fun t => t ≫ e1)
                    (congrArg (fun t => b1 ≫ t) hpnat1.symm)).trans
                  ((congrArg (fun t => t ≫ e1)
                      (Category.assoc b1 c1 d1).symm).trans
                    (Category.assoc (b1 ≫ c1) d1 e1))))
      apply hXext b'
      · exact (hpx_fst b' _).trans
          ((R.pointOf_eq_iff).2 ⟨isoIR⟩ |>.trans
            ((R.pointOf_restrict u _).trans
              ((congrArg _ (R.pointOf_objOf _)).trans
                ((pullback.fst R.toBase (yoneda.map h)).naturality_apply u _).symm)))
      · exact (hpx_snd b' _).trans
          ((Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
              (P := yoneda.obj V) u.toLoc _).trans
            ((pullback.snd R.toBase (yoneda.map h)).naturality_apply u _).symm)
    refine NatIso.ofComponents (fun M => ?_) (fun {M N} k => (htarg b' _ _).elim _ _)
    exact eqToIso (congrArg (Fobj b') (hpxeq M).symm) ≪≫
      Classical.choice (hEss b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν
        ((HodgeAtoms.schemeStackMap h).vcomp p) u).obj
        (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
          (P := pullback R.toBase (yoneda.map h)) b M))))
  let Rc : SpaceRep ν ((HodgeAtoms.schemeStackMap h).vcomp p) :=
    { space := pullback R.toBase (yoneda.map h)
      isAlgebraicSpace := isAlgebraicSpace_pullback R.toBase (yoneda.map h)
        R.isAlgebraicSpace
          (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj V)
          (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj U)
      equiv := E
      isEquivalence := hEquiv
      naturality := hNat }
  refine ⟨Rc, Iso.refl _, ?_, fun b x => ?_, ?_⟩
  · ext b x
    exact (SpaceRep.toBase_app Rc b x).symm
  · rfl
  · intro b b' u x
    have hisoIR : ∀ M : (Pseudofunctor.ofPresheaf.{u + 1} (pullback R.toBase (yoneda.map h))).obj ⟨b⟩,
        ∃ e : toR b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν
              ((HodgeAtoms.schemeStackMap h).vcomp p) u).obj
            (Fobj b (Pseudofunctor.ofPresheaf.objEquiv (P := pullback R.toBase (yoneda.map h)) b M))) ≅
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν p u).obj
            (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv (P := pullback R.toBase (yoneda.map h)) b M))),
          e.hom.fst = 𝟙 _ := by
      intro M
      have hsnd3 : (toR b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν
              ((HodgeAtoms.schemeStackMap h).vcomp p) u).obj
            (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
              (P := pullback R.toBase (yoneda.map h)) b M)))).snd =
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν p u).obj
            (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M)))).snd := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b').injective
        calc Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b'
              (toR b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν
                  ((HodgeAtoms.schemeStackMap h).vcomp p) u).obj
                (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
                  (P := pullback R.toBase (yoneda.map h)) b M)))).snd
            = (yoneda.map h).app b'
              (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b'
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν
                    ((HodgeAtoms.schemeStackMap h).vcomp p) u).obj
                  (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M))).snd) := rfl
          _ = (yoneda.map h).app b' ((yoneda.obj V).map u
              ((pullback.snd R.toBase (yoneda.map h)).app b
                (Pseudofunctor.ofPresheaf.objEquiv
                  (P := pullback R.toBase (yoneda.map h)) b M))) :=
              congrArg _ (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
                (P := yoneda.obj V) u.toLoc _)
          _ = (yoneda.obj U).map u ((yoneda.map h).app b
              ((pullback.snd R.toBase (yoneda.map h)).app b
                (Pseudofunctor.ofPresheaf.objEquiv
                  (P := pullback R.toBase (yoneda.map h)) b M))) := by
              show ((u.unop ≫ (pullback.snd R.toBase (yoneda.map h)).app b
                  (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M)) ≫ h) =
                (u.unop ≫ ((pullback.snd R.toBase (yoneda.map h)).app b
                    (Pseudofunctor.ofPresheaf.objEquiv
                      (P := pullback R.toBase (yoneda.map h)) b M) ≫ h))
              exact Category.assoc _ _ _
          _ = (yoneda.obj U).map u (R.toBase.app b
              ((pullback.fst R.toBase (yoneda.map h)).app b
                (Pseudofunctor.ofPresheaf.objEquiv
                  (P := pullback R.toBase (yoneda.map h)) b M))) :=
              congrArg _ (hcond b _).symm
          _ = (yoneda.obj U).map u
              (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b
                (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
                  (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M))).snd) :=
              congrArg _ (R.toBase_app b _)
          _ = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b'
              (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν p u).obj
                (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
                  (Pseudofunctor.ofPresheaf.objEquiv
                    (P := pullback R.toBase (yoneda.map h)) b M)))).snd) :=
              (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
                (P := yoneda.obj U) u.toLoc _).symm
      refine ⟨CategoricalPullback.mkIso (Iso.refl _) (eqToIso hsnd3) ?_, rfl⟩
      have hvnat : (((HodgeAtoms.schemeStackMap h).vcomp p).naturality u.toLoc).inv.toNatTrans.app
            (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
              (P := pullback R.toBase (yoneda.map h)) b M)).snd =
          (p.naturality u.toLoc).inv.toNatTrans.app
            (((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.obj
              (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M)).snd) ≫
          (p.app ⟨b'⟩).toFunctor.map
            (((HodgeAtoms.schemeStackMap h).naturality u.toLoc).inv.toNatTrans.app
              (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M)).snd) :=
        Pseudofunctor.StrongTrans.comp_naturality_inv_app
          (HodgeAtoms.schemeStackMap h) p u.toLoc _
      have hpnat : (G.map u.toLoc).toFunctor.map
            ((p.app ⟨b⟩).toFunctor.map
              (eqToHom (hsnd b (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M)))) ≫
          (p.naturality u.toLoc).inv.toNatTrans.app
            (((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.obj
              (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M)).snd) =
          (p.naturality u.toLoc).inv.toNatTrans.app
            (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M))).snd ≫
          (p.app ⟨b'⟩).toFunctor.map
            (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map
              (eqToHom (hsnd b (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M)))) :=
        (p.naturality u.toLoc).inv.toNatTrans.naturality
          (eqToHom (hsnd b (Pseudofunctor.ofPresheaf.objEquiv
            (P := pullback R.toBase (yoneda.map h)) b M)))
      show (ν.app ⟨b'⟩).toFunctor.map (𝟙 _) ≫
          ((ν.naturality u.toLoc).hom.toNatTrans.app
            (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M))).fst ≫
           (G.map u.toLoc).toFunctor.map
            (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M))).iso.hom ≫
           (p.naturality u.toLoc).inv.toNatTrans.app
            (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M))).snd) =
        ((((ν.naturality u.toLoc).hom.toNatTrans.app
            (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M))).fst ≫
         (G.map u.toLoc).toFunctor.map
            ((R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
                (Pseudofunctor.ofPresheaf.objEquiv
                  (P := pullback R.toBase (yoneda.map h)) b M))).iso.hom ≫
             (p.app ⟨b⟩).toFunctor.map
              (eqToHom (hsnd b (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M)))) ≫
         (((HodgeAtoms.schemeStackMap h).vcomp p).naturality u.toLoc).inv.toNatTrans.app
            (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
              (P := pullback R.toBase (yoneda.map h)) b M)).snd) ≫
        (p.app ⟨b'⟩).toFunctor.map
          (eqToHom (hs_c b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν
              ((HodgeAtoms.schemeStackMap h).vcomp p) u).obj
            (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
              (P := pullback R.toBase (yoneda.map h)) b M))))) ) ≫
        (p.app ⟨b'⟩).toFunctor.map (eqToHom hsnd3))
      simp only [Functor.map_comp, Category.assoc]
      have hid : (ν.app ⟨b'⟩).toFunctor.map
          (𝟙 ((F.map u.toLoc).toFunctor.obj
            (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M))).fst)) =
        𝟙 ((ν.app ⟨b'⟩).toFunctor.obj ((F.map u.toLoc).toFunctor.obj
            (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := pullback R.toBase (yoneda.map h)) b M))).fst)) :=
        (ν.app ⟨b'⟩).toFunctor.map_id _
      rw [hid, Category.id_comp, hvnat]
      set a1 := (ν.naturality u.toLoc).hom.toNatTrans.app
        (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
          (Pseudofunctor.ofPresheaf.objEquiv
            (P := pullback R.toBase (yoneda.map h)) b M))).fst with hA
      set b1 := (G.map u.toLoc).toFunctor.map
        (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
          (Pseudofunctor.ofPresheaf.objEquiv
            (P := pullback R.toBase (yoneda.map h)) b M))).iso.hom with hB
      set c1 := (G.map u.toLoc).toFunctor.map
        ((p.app ⟨b⟩).toFunctor.map
          (eqToHom (hsnd b (Pseudofunctor.ofPresheaf.objEquiv
            (P := pullback R.toBase (yoneda.map h)) b M)))) with hC
      set d1 := (p.naturality u.toLoc).inv.toNatTrans.app
        (((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.obj
          (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
            (P := pullback R.toBase (yoneda.map h)) b M)).snd) with hD
      set dr1 := (p.naturality u.toLoc).inv.toNatTrans.app
        (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
          (Pseudofunctor.ofPresheaf.objEquiv
            (P := pullback R.toBase (yoneda.map h)) b M))).snd with hDR
      set u0 := ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map
        (eqToHom (hsnd b (Pseudofunctor.ofPresheaf.objEquiv
          (P := pullback R.toBase (yoneda.map h)) b M))) with hU0
      set s0 := ((HodgeAtoms.schemeStackMap h).naturality u.toLoc).inv.toNatTrans.app
        (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
          (P := pullback R.toBase (yoneda.map h)) b M)).snd with hS0
      set h0 := eqToHom (hs_c b'
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν
            ((HodgeAtoms.schemeStackMap h).vcomp p) u).obj
          (Fobj b (Pseudofunctor.ofPresheaf.objEquiv
            (P := pullback R.toBase (yoneda.map h)) b M)))) with hH0
      set g0 := eqToHom hsnd3 with hG0
      set gu := (p.app ⟨b'⟩).toFunctor.map u0 with hGU
      set e1 := (p.app ⟨b'⟩).toFunctor.map s0 with hE
      set f1 := (p.app ⟨b'⟩).toFunctor.map h0 with hFf
      set g1 := (p.app ⟨b'⟩).toFunctor.map g0 with hGg
      have hpnat1 : c1 ≫ d1 = dr1 ≫ gu := hpnat
      have hcomp : u0 ≫ s0 ≫ h0 ≫ g0 = 𝟙 _ := hsub b' _ _
      refine Eq.trans (b := ((a1 ≫ (b1 ≫ ((dr1 ≫ gu) ≫ e1))) ≫ f1) ≫ g1) ?_ ?_
      · refine Eq.trans (b := a1 ≫ b1 ≫ dr1 ≫ gu ≫ e1 ≫ f1 ≫ g1) ?_ ?_
        · refine Eq.trans
            (b := a1 ≫ b1 ≫ dr1 ≫ (p.app ⟨b'⟩).toFunctor.map (u0 ≫ s0 ≫ h0 ≫ g0)) ?_ ?_
          · exact (((congrArg
                (fun t => a1 ≫ b1 ≫ dr1 ≫ (p.app ⟨b'⟩).toFunctor.map t) hcomp).trans
              (congrArg (fun t => a1 ≫ b1 ≫ dr1 ≫ t)
                ((p.app ⟨b'⟩).toFunctor.map_id _))).trans
              (congrArg (fun t => a1 ≫ b1 ≫ t) (Category.comp_id _))).symm
          · exact congrArg (fun t => a1 ≫ b1 ≫ dr1 ≫ t)
              (((p.app ⟨b'⟩).toFunctor.map_comp u0 (s0 ≫ h0 ≫ g0)).trans
                ((congrArg (fun t => gu ≫ t)
                    ((p.app ⟨b'⟩).toFunctor.map_comp s0 (h0 ≫ g0))).trans
                  (congrArg (fun t => gu ≫ e1 ≫ t)
                    ((p.app ⟨b'⟩).toFunctor.map_comp h0 g0))))
        · refine Eq.trans (b := a1 ≫ b1 ≫ dr1 ≫ gu ≫ ((e1 ≫ f1) ≫ g1))
            (congrArg (fun t => a1 ≫ b1 ≫ dr1 ≫ gu ≫ t)
              (Category.assoc e1 f1 g1).symm) ?_
          refine Eq.trans (b := a1 ≫ b1 ≫ dr1 ≫ ((gu ≫ (e1 ≫ f1)) ≫ g1))
            (congrArg (fun t => a1 ≫ b1 ≫ dr1 ≫ t)
              (Category.assoc gu (e1 ≫ f1) g1).symm) ?_
          refine Eq.trans (b := a1 ≫ b1 ≫ dr1 ≫ (((gu ≫ e1) ≫ f1) ≫ g1))
            (congrArg (fun t => a1 ≫ b1 ≫ dr1 ≫ t ≫ g1)
              (Category.assoc gu e1 f1).symm) ?_
          refine Eq.trans (b := a1 ≫ b1 ≫ ((dr1 ≫ ((gu ≫ e1) ≫ f1)) ≫ g1))
            (congrArg (fun t => a1 ≫ b1 ≫ t)
              (Category.assoc dr1 ((gu ≫ e1) ≫ f1) g1).symm) ?_
          refine Eq.trans (b := a1 ≫ b1 ≫ (((dr1 ≫ (gu ≫ e1)) ≫ f1) ≫ g1))
            (congrArg (fun t => a1 ≫ b1 ≫ t ≫ g1)
              (Category.assoc dr1 (gu ≫ e1) f1).symm) ?_
          refine Eq.trans (b := a1 ≫ b1 ≫ ((((dr1 ≫ gu) ≫ e1) ≫ f1) ≫ g1))
            (congrArg (fun t => a1 ≫ b1 ≫ (t ≫ f1) ≫ g1)
              (Category.assoc dr1 gu e1).symm) ?_
          refine Eq.trans (b := a1 ≫ ((b1 ≫ (((dr1 ≫ gu) ≫ e1) ≫ f1)) ≫ g1))
            (congrArg (fun t => a1 ≫ t)
              (Category.assoc b1 (((dr1 ≫ gu) ≫ e1) ≫ f1) g1).symm) ?_
          refine Eq.trans (b := a1 ≫ (((b1 ≫ ((dr1 ≫ gu) ≫ e1)) ≫ f1) ≫ g1))
            (congrArg (fun t => a1 ≫ t ≫ g1)
              (Category.assoc b1 ((dr1 ≫ gu) ≫ e1) f1).symm) ?_
          refine Eq.trans (b := (a1 ≫ (((b1 ≫ ((dr1 ≫ gu) ≫ e1)) ≫ f1))) ≫ g1)
            (Category.assoc a1 (((b1 ≫ ((dr1 ≫ gu) ≫ e1)) ≫ f1)) g1).symm ?_
          exact congrArg (fun t => t ≫ g1)
            (Category.assoc a1 (b1 ≫ ((dr1 ≫ gu) ≫ e1)) f1).symm
      · exact congrArg (fun t => ((a1 ≫ t) ≫ f1) ≫ g1)
          (((Category.assoc b1 (dr1 ≫ gu) e1).symm).trans
            ((congrArg (fun t => t ≫ e1)
                (congrArg (fun t => b1 ≫ t) hpnat1.symm)).trans
              ((congrArg (fun t => t ≫ e1)
                  (Category.assoc b1 c1 d1).symm).trans
                (Category.assoc (b1 ≫ c1) d1 e1))))
    obtain ⟨e2, he2fst⟩ := hisoIR (ULift.up (Discrete.mk x))
    obtain ⟨e1, he1fst, he1invfst⟩ : ∃ e : toR b' ((E b').obj (ULift.up (Discrete.mk ((pullback R.toBase (yoneda.map h)).map u x)))) ≅
        R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b' ((pullback R.toBase (yoneda.map h)).map u x)),
        e.hom.fst = 𝟙 _ ∧ (e.symm).hom.fst = 𝟙 _ := by
      have hsnd1 : (toR b' ((E b').obj (ULift.up (Discrete.mk ((pullback R.toBase (yoneda.map h)).map u x))))).snd =
          (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b' ((pullback R.toBase (yoneda.map h)).map u x))).snd := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b').injective
        calc Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b'
              (toR b' ((E b').obj (ULift.up (Discrete.mk ((pullback R.toBase (yoneda.map h)).map u x))))).snd
            = (yoneda.map h).app b' ((pullback.snd R.toBase (yoneda.map h)).app b'
                ((pullback R.toBase (yoneda.map h)).map u x)) := rfl
          _ = R.toBase.app b' ((pullback.fst R.toBase (yoneda.map h)).app b'
                ((pullback R.toBase (yoneda.map h)).map u x)) := (hcond b' _).symm
          _ = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b'
              (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b'
                ((pullback R.toBase (yoneda.map h)).map u x))).snd := (R.toBase_app b' _).symm
      refine ⟨CategoricalPullback.mkIso (Iso.refl _) (eqToIso hsnd1) ?_, rfl, rfl⟩
      have hw1 : eqToHom (hsnd b' ((pullback R.toBase (yoneda.map h)).map u x)) ≫
          eqToHom (hs_c b' (Fobj b' ((pullback R.toBase (yoneda.map h)).map u x))) ≫
          eqToHom hsnd1 = 𝟙 _ := by
        calc eqToHom (hsnd b' ((pullback R.toBase (yoneda.map h)).map u x)) ≫
              eqToHom (hs_c b' (Fobj b' ((pullback R.toBase (yoneda.map h)).map u x))) ≫
              eqToHom hsnd1
            = eqToHom (hsnd b' ((pullback R.toBase (yoneda.map h)).map u x)) ≫
              eqToHom ((hs_c b' (Fobj b' ((pullback R.toBase (yoneda.map h)).map u x))).trans hsnd1) :=
              congrArg (eqToHom (hsnd b' ((pullback R.toBase (yoneda.map h)).map u x)) ≫ ·)
                (eqToHom_trans _ _)
          _ = eqToHom ((hsnd b' ((pullback R.toBase (yoneda.map h)).map u x)).trans
                ((hs_c b' (Fobj b' ((pullback R.toBase (yoneda.map h)).map u x))).trans hsnd1)) :=
              eqToHom_trans _ _
          _ = 𝟙 _ := by exact eqToHom_refl _ _
      calc (ν.app ⟨b'⟩).toFunctor.map (Iso.refl _).hom ≫
            (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b'
              ((pullback R.toBase (yoneda.map h)).map u x))).iso.hom
          = (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b'
              ((pullback R.toBase (yoneda.map h)).map u x))).iso.hom := by simp
        _ = (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b'
              ((pullback R.toBase (yoneda.map h)).map u x))).iso.hom ≫
            (p.app ⟨b'⟩).toFunctor.map (𝟙 _) := by simp
        _ = (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b'
              ((pullback R.toBase (yoneda.map h)).map u x))).iso.hom ≫
            (p.app ⟨b'⟩).toFunctor.map
              (eqToHom (hsnd b' ((pullback R.toBase (yoneda.map h)).map u x)) ≫
                eqToHom (hs_c b' (Fobj b' ((pullback R.toBase (yoneda.map h)).map u x))) ≫
                eqToHom hsnd1) := by rw [hw1]
        _ = (toR b' (Fobj b' ((pullback R.toBase (yoneda.map h)).map u x))).iso.hom ≫
            (p.app ⟨b'⟩).toFunctor.map (eqToHom hsnd1) := by
            change (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b'
                ((pullback R.toBase (yoneda.map h)).map u x))).iso.hom ≫
              (p.app ⟨b'⟩).toFunctor.map
                (eqToHom (hsnd b' ((pullback R.toBase (yoneda.map h)).map u x)) ≫
                  eqToHom (hs_c b' (Fobj b' ((pullback R.toBase (yoneda.map h)).map u x))) ≫
                  eqToHom hsnd1) =
              (((R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b'
                ((pullback R.toBase (yoneda.map h)).map u x))).iso.hom ≫
              (p.app ⟨b'⟩).toFunctor.map (eqToHom (hsnd b' ((pullback R.toBase (yoneda.map h)).map u x)))) ≫
              (p.app ⟨b'⟩).toFunctor.map (eqToHom (hs_c b' (Fobj b' ((pullback R.toBase (yoneda.map h)).map u x))))) ≫
              (p.app ⟨b'⟩).toFunctor.map (eqToHom hsnd1)
            rw [(p.app ⟨b'⟩).toFunctor.map_comp (eqToHom (hsnd b' ((pullback R.toBase (yoneda.map h)).map u x)))
              (eqToHom (hs_c b' (Fobj b' ((pullback R.toBase (yoneda.map h)).map u x))) ≫ eqToHom hsnd1),
            (p.app ⟨b'⟩).toFunctor.map_comp (eqToHom (hs_c b' (Fobj b' ((pullback R.toBase (yoneda.map h)).map u x)))) (eqToHom hsnd1)]
            simp only [Category.assoc]
    have hE1 : e1.inv ≫ toRmap b' ((hNat u).hom.app (ULift.up (Discrete.mk x))) ≫ e2.hom =
        eqToHom (congrArg (fun t => (R.equiv b').obj (ULift.up (Discrete.mk t)))
          ((pullback.fst R.toBase (yoneda.map h)).naturality_apply u x) :
          R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b'
            ((pullback R.toBase (yoneda.map h)).map u x)) =
          (((Pseudofunctor.ofPresheaf R.space).map u.toLoc).toFunctor ⋙ R.equiv b').obj
            (ULift.up (Discrete.mk ((pullback.fst R.toBase (yoneda.map h)).app b x)))) ≫
          ((R.naturality u).hom.app (ULift.up (Discrete.mk ((pullback.fst R.toBase (yoneda.map h)).app b x)))) ≫
          eqToHom (rfl : (R.equiv b ⋙ TauCeti.Stack.twoFiberProduct.map ν p u).obj
              (ULift.up (Discrete.mk ((pullback.fst R.toBase (yoneda.map h)).app b x))) =
            (TauCeti.Stack.twoFiberProduct.map ν p u).obj
              (R.objOf ((pullback.fst R.toBase (yoneda.map h)).app b
                (Pseudofunctor.ofPresheaf.objEquiv (P := pullback R.toBase (yoneda.map h)) b
                  (ULift.up (Discrete.mk x)))))) :=
      (R.subsingleton_hom b' _ _).elim _ _
    have hfst := congrArg CategoricalPullback.Hom.fst hE1
    have heqfst : ∀ {X Y : CategoricalPullback (ν.app ⟨b'⟩).toFunctor (p.app ⟨b'⟩).toFunctor} (h : X = Y),
        (eqToHom h).fst = eqToHom (congrArg (fun Z => Z.fst) h) := fun h => by cases h; rfl
    simp only [CategoricalPullback.comp_fst, heqfst] at hfst
    have he1invfst' : (e1.inv).fst = 𝟙 _ := he1invfst
    rw [he1invfst', he2fst, toRmap_fst] at hfst
    simp only [Category.id_comp, Category.comp_id] at hfst
    show (𝟙 _ ≫ eqToHom (congrArg (fun y => ((R.equiv b').obj (ULift.up (Discrete.mk y))).fst)
        ((pullback.fst R.toBase (yoneda.map h)).naturality_apply u x)) ≫
        ((R.naturality u).hom.app (ULift.up (Discrete.mk
        ((pullback.fst R.toBase (yoneda.map h)).app b x)))).fst) =
      (𝟙 _ ≫ ((hNat u).hom.app (ULift.up (Discrete.mk x))).fst ≫
        (F.map u.toLoc).toFunctor.map (𝟙 _))
    exact (Category.id_comp _).trans
      ((congrArg _ (Category.comp_id _).symm).trans
        ((congrArg (fun z => z ≫ (((R.naturality u).hom.app (ULift.up (Discrete.mk
            ((pullback.fst R.toBase (yoneda.map h)).app b x)))).fst ≫ 𝟙 _))
          (congrArg eqToHom (Subsingleton.elim _ _))).trans
          (hfst.symm.trans (congrArg (fun z => 𝟙 _ ≫ ((hNat u).hom.app (ULift.up (Discrete.mk x))).fst ≫ z) ((F.map u.toLoc).toFunctor.map_id _).symm))))

/-- A representation of the 2-fibre product of `ν : F ⟶ G` with a scheme test `p : h_U ⟶ G` by an
algebraic space `X` base-changes along any morphism of schemes `h : V ⟶ U`: the 2-fibre product of
`ν` with the composite test `h_V ⟶ h_U ⟶ G` is represented by the pullback of `X ⟶ h_U` along
`h_V ⟶ h_U`, with projection the second projection. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map"]
theorem spaceRep_comp_schemeStackMap {F G : SchPseudofunctor.{u}} (ν : F.StrongTrans G)
    {U V : Scheme.{u}} (p : (schemeStack U).toSchPseudofunctor.StrongTrans G)
    (R : SpaceRep ν p) (h : V ⟶ U) :
    ∃ (Rc : SpaceRep ν ((HodgeAtoms.schemeStackMap h).vcomp p))
      (e : Rc.space ≅ pullback R.toBase (yoneda.map h)),
      e.hom ≫ pullback.snd R.toBase (yoneda.map h) = Rc.toBase := by
  obtain ⟨Rc, e, he, -, -⟩ := spaceRep_comp_schemeStackMap_fst ν p R h
  exact ⟨Rc, e, he⟩

end HodgeAtoms.Stack
