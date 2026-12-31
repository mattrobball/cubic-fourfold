module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.SpaceRepGroupoidMatch
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

/-!
# The identification theta from the groupoid homomorphism

Step of `finite_inertia_slice_quotient_map_descent`: an isomorphism between two points
of `W0` coming from `U'` is given by a point of `P`; transporting it along the groupoid
homomorphism `ι : P ⟶ R'` gives an isomorphism between the corresponding points of
`X`. This assignment `θ` is natural in the base scheme, satisfies the cocycle
condition, and on an isomorphism attached to `p : T ⟶ P` it is the isomorphism attached
to `p ≫ ι`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The identification `θ` on isomorphisms between points coming from `U'`: given the
presentation of `W0` by the groupoid `P ⇒ U'` and of the relation of `a'` by `R' ⇒ U'`,
both matching the canonical groupoid structures, and a groupoid homomorphism
`ι : P ⟶ R'`, every isomorphism in the fibre of `W0` between two images of points of
`U'` determines an isomorphism in the fibre of `X` between the images of the same two
points under `a'`. The assignment is natural in the base scheme, respects composition
of isomorphisms, and on the isomorphism attached to `p : T ⟶ P` by the `a0`
representation it is, after the source and target identifications, the isomorphism
attached to `p ≫ ι` by the `a'` representation. -/
@[blueprint "finite_inertia_slice_quotient_map_descent_theta"]
theorem finiteInertia_sliceQuotientMapDescentTheta (X : StackInGroupoids.{u})
    (U' P : Scheme.{u}) (GP : AffineSchemeGroupoid U' P)
    (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (R0rep : SpaceRep a0 a0) (ε : yoneda.obj P ≅ R0rep.space)
    (hεs : ε.hom ≫ R0rep.toSource = yoneda.map GP.source)
    (hεt : ε.hom ≫ R0rep.toBase = yoneda.map GP.target)
    (hmatch0 : SpaceRepGroupoidMatch R0rep ε GP)
    (a' : StackInGroupoids.Hom (schemeStack U') X)
    (R'rep : SpaceRep a' a') (R' : Scheme.{u}) (ε' : yoneda.obj R' ≅ R'rep.space)
    (s' t' : R' ⟶ U')
    (hε's : ε'.hom ≫ R'rep.toSource = yoneda.map s')
    (hε't : ε'.hom ≫ R'rep.toBase = yoneda.map t')
    (GR' : AffineSchemeGroupoid U' R') (hGR's : GR'.source = s') (hGR't : GR'.target = t')
    (hmatch' : SpaceRepGroupoidMatch R'rep ε' GR')
    (ι : P ⟶ R')
    (hGPs : ι ≫ s' = GP.source) (hGPt : ι ≫ t' = GP.target)
    (hunit : GP.unit ≫ ι = GR'.unit)
    (hinv : GP.inverse ≫ ι = ι ≫ GR'.inverse)
    (hcomp : ∀ {T : Scheme.{u}} (p q : T ⟶ P) (h : p ≫ GP.target = q ≫ GP.source),
      pullback.lift (p ≫ ι) (q ≫ ι)
          (by simpa only [Category.assoc, hGR't, hGR's, hGPt, hGPs] using h) ≫
          GR'.composition =
        pullback.lift p q h ≫ GP.composition ≫ ι) :
    ∃ θ : ∀ {T : Scheme.{u}}
        {a b : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))},
        ((a0.app (.mk (op T))).toFunctor.obj a ≅
          (a0.app (.mk (op T))).toFunctor.obj b) →
        ((a'.app (.mk (op T))).toFunctor.obj a ≅
          (a'.app (.mk (op T))).toFunctor.obj b),
      (∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
        {a b : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))}
        (e : (a0.app (.mk (op T))).toFunctor.obj a ≅
          (a0.app (.mk (op T))).toFunctor.obj b),
        ((Cat.Hom.toNatIso (a'.naturality f.op.toLoc)).app a).hom ≫
          ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (θ e).hom) =
        (θ ((Cat.Hom.toNatIso (a0.naturality f.op.toLoc)).app a ≪≫
          ((W0.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e) ≪≫
          ((Cat.Hom.toNatIso (a0.naturality f.op.toLoc)).app b).symm)).hom ≫
          ((Cat.Hom.toNatIso (a'.naturality f.op.toLoc)).app b).hom) ∧
      (∀ {T : Scheme.{u}}
        {a b c : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))}
        (e₁ : (a0.app (.mk (op T))).toFunctor.obj a ≅
          (a0.app (.mk (op T))).toFunctor.obj b)
        (e₂ : (a0.app (.mk (op T))).toFunctor.obj b ≅
          (a0.app (.mk (op T))).toFunctor.obj c),
        θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂) ∧
      ∀ {T : Scheme.{u}} (p : T ⟶ P)
        (hsrc : (R0rep.objOf (ε.hom.app (Opposite.op T) p)).fst =
          (R'rep.objOf (ε'.hom.app (Opposite.op T) (p ≫ ι))).fst)
        (htgt : (R0rep.objOf (ε.hom.app (Opposite.op T) p)).snd =
          (R'rep.objOf (ε'.hom.app (Opposite.op T) (p ≫ ι))).snd),
        θ (R0rep.objOf (ε.hom.app (Opposite.op T) p)).iso =
          eqToIso (congrArg ((a'.app ⟨Opposite.op T⟩).toFunctor.obj) hsrc) ≪≫
            (R'rep.objOf (ε'.hom.app (Opposite.op T) (p ≫ ι))).iso ≪≫
            (eqToIso (congrArg ((a'.app ⟨Opposite.op T⟩).toFunctor.obj) htgt)).symm := by
  classical
  -- Auxiliary facts about a representation of a self 2-fibre product, for either rep.
  have htoSource_pointOf : ∀ {Y : StackInGroupoids.{u}} {U : Scheme.{u}}
      {a : StackInGroupoids.Hom (schemeStack U) Y} (R : SpaceRep a a) {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (a.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor),
      R.toSource.app b (R.pointOf c) = Pseudofunctor.ofPresheaf.objEquiv b c.fst := by
    intro Y U a R b c
    rw [R.toSource_app]
    obtain ⟨e⟩ := R.pointOf_eq_iff.mp (R.pointOf_objOf (R.pointOf c))
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U) e.hom.fst
  have htoBase_pointOf : ∀ {Y : StackInGroupoids.{u}} {U : Scheme.{u}}
      {a : StackInGroupoids.Hom (schemeStack U) Y} (R : SpaceRep a a) {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (a.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor),
      R.toBase.app b (R.pointOf c) = Pseudofunctor.ofPresheaf.objEquiv b c.snd := by
    intro Y U a R b c
    rw [R.toBase_app]
    obtain ⟨e⟩ := R.pointOf_eq_iff.mp (R.pointOf_objOf (R.pointOf c))
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U) e.hom.snd
  have hsource_objOf : ∀ {Y : StackInGroupoids.{u}} {U : Scheme.{u}}
      {a : StackInGroupoids.Hom (schemeStack U) Y} (R : SpaceRep a a) {b : Scheme.{u}ᵒᵖ}
      (x : R.space.obj b),
      Pseudofunctor.ofPresheaf.objEquiv b (R.objOf x).fst = R.toSource.app b x := by
    intro Y U a R b x
    exact (R.toSource_app b x).symm
  have hbase_objOf : ∀ {Y : StackInGroupoids.{u}} {U : Scheme.{u}}
      {a : StackInGroupoids.Hom (schemeStack U) Y} (R : SpaceRep a a) {b : Scheme.{u}ᵒᵖ}
      (x : R.space.obj b),
      Pseudofunctor.ofPresheaf.objEquiv b (R.objOf x).snd = R.toBase.app b x := by
    intro Y U a R b x
    exact (R.toBase_app b x).symm
  -- The point of `P` attached to an isomorphism in the fibre of `W0`.
  let pOf : ∀ {T : Scheme.{u}} {a b : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))},
      ((a0.app (.mk (op T))).toFunctor.obj a ≅ (a0.app (.mk (op T))).toFunctor.obj b) → (T ⟶ P) :=
    fun {T a b} e => ε.inv.app (op T) (R0rep.pointOf ⟨a, b, e⟩)
  have hpOf_spec : ∀ {T : Scheme.{u}} {a b : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))}
      (e : (a0.app (.mk (op T))).toFunctor.obj a ≅ (a0.app (.mk (op T))).toFunctor.obj b),
      ε.hom.app (op T) (pOf e) = R0rep.pointOf ⟨a, b, e⟩ := by
    intro T a b e
    show ε.hom.app (op T) (ε.inv.app (op T) (R0rep.pointOf ⟨a, b, e⟩)) = _
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app ε.inv_hom_id (op T))
      (R0rep.pointOf ⟨a, b, e⟩)
    simpa using h
  have hpOf_source : ∀ {T : Scheme.{u}} {a b : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))}
      (e : (a0.app (.mk (op T))).toFunctor.obj a ≅ (a0.app (.mk (op T))).toFunctor.obj b),
      pOf e ≫ GP.source = Pseudofunctor.ofPresheaf.objEquiv (op T) a := by
    intro T a b e
    have happ : (yoneda.map GP.source).app (op T) (pOf e) =
        Pseudofunctor.ofPresheaf.objEquiv (op T) a := by
      rw [← hεs]
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, hpOf_spec e,
        htoSource_pointOf R0rep ⟨a, b, e⟩]
    exact happ
  have hpOf_target : ∀ {T : Scheme.{u}} {a b : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))}
      (e : (a0.app (.mk (op T))).toFunctor.obj a ≅ (a0.app (.mk (op T))).toFunctor.obj b),
      pOf e ≫ GP.target = Pseudofunctor.ofPresheaf.objEquiv (op T) b := by
    intro T a b e
    have happ : (yoneda.map GP.target).app (op T) (pOf e) =
        Pseudofunctor.ofPresheaf.objEquiv (op T) b := by
      rw [← hεt]
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, hpOf_spec e,
        htoBase_pointOf R0rep ⟨a, b, e⟩]
    exact happ
  -- Source and target of the `R'`-object attached to `e` are `a` and `b`.
  have hfstE : ∀ {T : Scheme.{u}} {a b : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))}
      (e : (a0.app (.mk (op T))).toFunctor.obj a ≅ (a0.app (.mk (op T))).toFunctor.obj b),
      (R'rep.objOf (ε'.hom.app (op T) (pOf e ≫ ι))).fst = a := by
    intro T a b e
    apply (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective
    rw [hsource_objOf R'rep]
    have e1 : R'rep.toSource.app (op T) (ε'.hom.app (op T) (pOf e ≫ ι)) =
        (pOf e ≫ ι) ≫ s' := by
      have h := congrArg (fun α : yoneda.obj R' ⟶ yoneda.obj U' =>
        α.app (op T) (pOf e ≫ ι)) hε's
      simpa using h
    rw [e1, Category.assoc, hGPs]
    exact hpOf_source e
  have hsndE : ∀ {T : Scheme.{u}} {a b : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))}
      (e : (a0.app (.mk (op T))).toFunctor.obj a ≅ (a0.app (.mk (op T))).toFunctor.obj b),
      (R'rep.objOf (ε'.hom.app (op T) (pOf e ≫ ι))).snd = b := by
    intro T a b e
    apply (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective
    rw [hbase_objOf R'rep]
    have e1 : R'rep.toBase.app (op T) (ε'.hom.app (op T) (pOf e ≫ ι)) =
        (pOf e ≫ ι) ≫ t' := by
      have h := congrArg (fun α : yoneda.obj R' ⟶ yoneda.obj U' =>
        α.app (op T) (pOf e ≫ ι)) hε't
      simpa using h
    rw [e1, Category.assoc, hGPt]
    exact hpOf_target e
  -- `eqToHom` does not depend on the proof of the equality (in the two fibres used).
  have eqToHom_eqX : ∀ {T : Scheme.{u}}
      {x y : X.toSchPseudofunctor.obj (.mk (op T))} (p q : x = y), eqToHom p = eqToHom q := by
    intro T x y p q
    cases p
    cases q
    rfl
  have eqToHom_eqS : ∀ {T : Scheme.{u}}
      {x y : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))} (p q : x = y),
      eqToHom p = eqToHom q := by
    intro T x y p q
    cases p
    cases q
    rfl
  have eqToIso_eqX : ∀ {T : Scheme.{u}}
      {x y : X.toSchPseudofunctor.obj (.mk (op T))} (p q : x = y), eqToIso p = eqToIso q := by
    intro T x y p q
    apply Iso.ext
    exact eqToHom_eqX p q
  have eqToIso_symmX : ∀ {T : Scheme.{u}}
      {x y : X.toSchPseudofunctor.obj (.mk (op T))} (p : x = y),
      (eqToIso p).symm = eqToIso p.symm := by
    intro T x y p
    cases p
    rfl
  -- Transport of an isomorphism in the fibre of `X` along equalities of scheme points.
  let tr : ∀ {T : Scheme.{u}}
      {x x' y y' : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))},
      x' = x → y' = y →
      (((a'.app (.mk (op T))).toFunctor.obj x' ≅ (a'.app (.mk (op T))).toFunctor.obj y') →
       ((a'.app (.mk (op T))).toFunctor.obj x ≅ (a'.app (.mk (op T))).toFunctor.obj y)) :=
    fun hs ht iso => (eqToIso (congrArg ((a'.app _).toFunctor.obj) hs)).symm ≪≫ iso ≪≫
      eqToIso (congrArg ((a'.app _).toFunctor.obj) ht)
  -- Morphisms in a fibre of the scheme stack are unique.
  have hsubS : ∀ {T : Scheme.{u}} {x y : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))}
      (f g : x ⟶ y), f = g := by
    intro T x y f g
    have h : ∀ a c : (x.down ⟶ y.down), a = c := fun a c => by cases a; cases c; rfl
    exact h f g
  -- Transport along an equality of representing objects.
  have tr_eq_of_eq : ∀ {T : Scheme.{u}}
      {d₁ d₂ : CategoricalPullback (a'.app ⟨op T⟩).toFunctor (a'.app ⟨op T⟩).toFunctor}
      (hd : d₁ = d₂)
      {x y : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))}
      (hs₁ : d₁.fst = x) (ht₁ : d₁.snd = y) (hs₂ : x = d₂.fst) (ht₂ : y = d₂.snd),
      tr hs₁ ht₁ d₁.iso =
        eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) hs₂) ≪≫ d₂.iso ≪≫
          (eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) ht₂)).symm := by
    intro T d₁ d₂ hd x y hs₁ ht₁ hs₂ ht₂
    obtain ⟨x₁, y₁, i₁⟩ := d₁
    obtain ⟨x₂, y₂, i₂⟩ := d₂
    cases hd
    cases hs₁
    cases ht₁
    show (eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) rfl)).symm ≪≫ i₁ ≪≫
        eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) rfl) = _
    simp
  -- Transport is unchanged under an isomorphism of representing objects.
  have tr_eq_of_iso : ∀ {T : Scheme.{u}}
      {d₁ d₂ : CategoricalPullback (a'.app ⟨op T⟩).toFunctor (a'.app ⟨op T⟩).toFunctor}
      (k : d₁ ≅ d₂)
      {x y : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))}
      (hs₁ : d₁.fst = x) (ht₁ : d₁.snd = y) (hs₂ : d₂.fst = x) (ht₂ : d₂.snd = y),
      tr hs₁ ht₁ d₁.iso = tr hs₂ ht₂ d₂.iso := by
    intro T d₁ d₂ k x y hs₁ ht₁ hs₂ ht₂
    obtain ⟨x₁, y₁, i₁⟩ := d₁
    obtain ⟨x₂, y₂, i₂⟩ := d₂
    cases hs₁
    cases hs₂
    cases ht₁
    cases ht₂
    have hf1 : k.hom.fst = 𝟙 _ := hsubS _ _
    have hf2 : k.hom.snd = 𝟙 _ := hsubS _ _
    have hw := k.hom.w
    simp only [hf1, hf2, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at hw
    show (eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) rfl)).symm ≪≫ i₁ ≪≫
        eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) rfl) =
      (eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) rfl)).symm ≪≫ i₂ ≪≫
        eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) rfl)
    simp
    apply Iso.ext
    exact hw.symm
  -- Transport respects composition of representing objects.
  have tr_comp : ∀ {T : Scheme.{u}}
      {d₁ d₂ : CategoricalPullback (a'.app ⟨op T⟩).toFunctor (a'.app ⟨op T⟩).toFunctor}
      {x₁ x₂ x₃ : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))}
      (hs₁ : d₁.fst = x₁) (ht₁ : d₁.snd = x₂) (hs₂ : d₂.fst = x₂) (ht₂ : d₂.snd = x₃)
      (hmid : d₁.snd = d₂.fst),
      tr hs₁ ht₁ d₁.iso ≪≫ tr hs₂ ht₂ d₂.iso =
        tr hs₁ ht₂ (d₁.iso ≪≫ eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) hmid) ≪≫ d₂.iso) := by
    intro T d₁ d₂ x₁ x₂ x₃ hs₁ ht₁ hs₂ ht₂ hmid
    obtain ⟨u₁, v₁, i₁⟩ := d₁
    obtain ⟨u₂, v₂, i₂⟩ := d₂
    cases hs₁
    cases ht₁
    cases hs₂
    cases ht₂
    show ((eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) rfl)).symm ≪≫ i₁ ≪≫
        eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) rfl)) ≪≫
      ((eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) rfl)).symm ≪≫ i₂ ≪≫
        eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) rfl)) =
      (eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) rfl)).symm ≪≫
        (i₁ ≪≫ eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) hmid) ≪≫ i₂) ≪≫
        eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) rfl)
    simp
  -- Transport commutes with restriction along a morphism of schemes.
  have tr_restrict : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
      {d : CategoricalPullback (a'.app ⟨op T⟩).toFunctor (a'.app ⟨op T⟩).toFunctor}
      {d' : CategoricalPullback (a'.app ⟨op T'⟩).toFunctor (a'.app ⟨op T'⟩).toFunctor}
      (k : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' a' f.op).obj d ≅ d')
      {a b : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))}
      (hs : d.fst = a) (ht : d.snd = b)
      (hs' : d'.fst = ((schemeStack U').toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)
      (ht' : d'.snd = ((schemeStack U').toSchPseudofunctor.map f.op.toLoc).toFunctor.obj b),
      ((Cat.Hom.toNatIso (a'.naturality f.op.toLoc)).app a).hom ≫
          ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (tr hs ht d.iso).hom) =
        (tr hs' ht' d'.iso).hom ≫
          ((Cat.Hom.toNatIso (a'.naturality f.op.toLoc)).app b).hom := by
    intro T' T f d d' k a b hs ht hs' ht'
    obtain ⟨x₁, y₁, i₁⟩ := d
    obtain ⟨x₂, y₂, i₂⟩ := d'
    cases hs
    cases ht
    cases hs'
    cases ht'
    have hf1 : k.hom.fst = 𝟙 _ := hsubS _ _
    have hf2 : k.hom.snd = 𝟙 _ := hsubS _ _
    have hw := k.hom.w
    rw [hf1, hf2] at hw
    have h0 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} a' a' f.op ⟨x₁, y₁, i₁⟩
    change (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' a' f.op).obj
      ⟨x₁, y₁, i₁⟩).iso).hom = _ at h0
    have hw2 : i₂.hom = (a'.naturality f.op.toLoc).hom.toNatTrans.app x₁ ≫
        (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map i₁.hom ≫
        (a'.naturality f.op.toLoc).inv.toNatTrans.app y₁ := by
      refine Eq.trans ?_ (Eq.trans hw ?_)
      · exact (Category.id_comp _).symm.trans
          (congrArg (· ≫ i₂.hom) (CategoryTheory.Functor.map_id _ _).symm)
      · exact (congrArg ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' a' f.op).obj
            ⟨x₁, y₁, i₁⟩).iso).hom ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
          ((Category.comp_id _).trans h0)
    show ((Cat.Hom.toNatIso (a'.naturality f.op.toLoc)).app x₁).hom ≫
        ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          (((eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) rfl)).symm ≪≫ i₁ ≪≫
            eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) rfl))).hom) =
      (((eqToIso (congrArg ((a'.app ⟨op T'⟩).toFunctor.obj) rfl)).symm ≪≫ i₂ ≪≫
        eqToIso (congrArg ((a'.app ⟨op T'⟩).toFunctor.obj) rfl))).hom ≫
        ((Cat.Hom.toNatIso (a'.naturality f.op.toLoc)).app y₁).hom
    simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.trans_hom,
      Category.comp_id, Category.id_comp]
    have hw3 : i₂.hom = ((Cat.Hom.toNatIso (a'.naturality f.op.toLoc)).app x₁).hom ≫
        (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map i₁.hom ≫
        ((Cat.Hom.toNatIso (a'.naturality f.op.toLoc)).app y₁).inv := hw2
    rw [hw3]
    refine Eq.symm ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (congrArg _ (Category.assoc _ _ _)) ?_
    refine Eq.trans (congrArg (fun φ => ((Cat.Hom.toNatIso (a'.naturality f.op.toLoc)).app x₁).hom ≫
      (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map i₁.hom ≫ φ) (Iso.inv_hom_id _)) ?_
    exact congrArg _ (Category.comp_id _)
  -- Composition of representing objects is respected by isomorphisms of them.
  have comp_iso : ∀ {Y : StackInGroupoids.{u}} {a : StackInGroupoids.Hom (schemeStack U') Y}
      {T : Scheme.{u}}
      {d₁ d₂ e₁ e₂ : CategoricalPullback (a.app ⟨op T⟩).toFunctor (a.app ⟨op T⟩).toFunctor}
      (j₁ : d₁ ≅ e₁) (j₂ : d₂ ≅ e₂) (h : d₁.snd = d₂.fst) (h' : e₁.snd = e₂.fst),
      Nonempty ((⟨d₁.fst, d₂.snd,
          d₁.iso ≪≫ eqToIso (congrArg ((a.app ⟨op T⟩).toFunctor.obj) h) ≪≫ d₂.iso⟩ :
          CategoricalPullback (a.app ⟨op T⟩).toFunctor (a.app ⟨op T⟩).toFunctor) ≅
        (⟨e₁.fst, e₂.snd,
          e₁.iso ≪≫ eqToIso (congrArg ((a.app ⟨op T⟩).toFunctor.obj) h') ≪≫ e₂.iso⟩ :
          CategoricalPullback (a.app ⟨op T⟩).toFunctor (a.app ⟨op T⟩).toFunctor)) := by
    intro Y a T d₁ d₂ e₁ e₂ j₁ j₂ h h'
    obtain ⟨x₁, y₁, i₁⟩ := d₁
    obtain ⟨x₂, y₂, i₂⟩ := d₂
    obtain ⟨x₁', y₁', i₁'⟩ := e₁
    obtain ⟨x₂', y₂', i₂'⟩ := e₂
    cases h
    cases h'
    have ex₁ : x₁ = x₁' := (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective
      (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U') j₁.hom.fst)
    have ey₁ : y₁ = y₁' := (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective
      (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U') j₁.hom.snd)
    have ey₂ : y₂ = y₂' := (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective
      (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U') j₂.hom.snd)
    cases ex₁
    cases ey₁
    cases ey₂
    have hf1 : j₁.hom.fst = 𝟙 _ := hsubS _ _
    have hf2 : j₁.hom.snd = 𝟙 _ := hsubS _ _
    have hg1 : j₂.hom.fst = 𝟙 _ := hsubS _ _
    have hg2 : j₂.hom.snd = 𝟙 _ := hsubS _ _
    have hw1 := j₁.hom.w
    have hw2 := j₂.hom.w
    simp only [hf1, hf2, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at hw1
    simp only [hg1, hg2, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at hw2
    refine ⟨?_⟩
    exact CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by simp [hw1, hw2])
  refine ⟨fun e => tr (hfstE e) (hsndE e)
      (R'rep.objOf (ε'.hom.app _ (pOf e ≫ ι))).iso, ?_, ?_, ?_⟩
  · intro T' T f a b e
    set E := (Cat.Hom.toNatIso (a0.naturality f.op.toLoc)).app a ≪≫
      ((W0.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e) ≪≫
      ((Cat.Hom.toNatIso (a0.naturality f.op.toLoc)).app b).symm with hE
    have hpull : pOf E = f ≫ pOf e := by
      have hptmap : ε.hom.app (op T') (f ≫ pOf e) =
          R0rep.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 f.op).obj ⟨a, b, e⟩) := by
        have hn : R0rep.space.map f.op (ε.hom.app (op T) (pOf e)) =
            ε.hom.app (op T') (f ≫ pOf e) := by
          have h := NatTrans.naturality_apply ε.hom f.op (pOf e)
          simpa using h.symm
        rw [← hn, hpOf_spec e]
        exact (R0rep.pointOf_restrict f.op ⟨a, b, e⟩).symm
      have hk : Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 f.op).obj ⟨a, b, e⟩ ≅
          (⟨((schemeStack U').toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a,
            ((schemeStack U').toSchPseudofunctor.map f.op.toLoc).toFunctor.obj b, E⟩ :
            CategoricalPullback (a0.app ⟨op T'⟩).toFunctor (a0.app ⟨op T'⟩).toFunctor)) := by
        refine ⟨?_⟩
        refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
        have h0 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} a0 a0 f.op ⟨a, b, e⟩
        change (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 f.op).obj ⟨a, b, e⟩).iso).hom = _ at h0
        simp [hE, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv]
        exact ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
          (Category.id_comp _)).trans
          ((Category.comp_id _).symm.trans
            (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm))
      obtain ⟨k⟩ := hk
      have hptEq : ε.hom.app (op T') (pOf E) = ε.hom.app (op T') (f ≫ pOf e) :=
        (hpOf_spec E).trans ((R0rep.pointOf_eq_iff.mpr ⟨k⟩).symm.trans hptmap.symm)
      have h2 := congrArg (fun z => ε.inv.app (op T') z) hptEq
      simpa using h2
    have hn : R'rep.space.map f.op (ε'.hom.app (op T) (pOf e ≫ ι)) =
        ε'.hom.app (op T') (f ≫ (pOf e ≫ ι)) := by
      have h := NatTrans.naturality_apply ε'.hom f.op (pOf e ≫ ι : T ⟶ R')
      simpa using h.symm
    have hcong : ε'.hom.app (op T') (f ≫ (pOf e ≫ ι)) =
        ε'.hom.app (op T') (pOf E ≫ ι) :=
      congrArg (fun q : T' ⟶ R' => ε'.hom.app (op T') q) (by rw [← Category.assoc, ← hpull])
    have hpt' : R'rep.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' a' f.op).obj
          (R'rep.objOf (ε'.hom.app (op T) (pOf e ≫ ι)))) =
        ε'.hom.app (op T') (pOf E ≫ ι) :=
      (R'rep.pointOf_restrict f.op _).trans
        ((congrArg (R'rep.space.map f.op) (R'rep.pointOf_objOf _)).trans (hn.trans hcong))
    obtain ⟨k'⟩ : Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' a' f.op).obj
          (R'rep.objOf (ε'.hom.app (op T) (pOf e ≫ ι))) ≅
        R'rep.objOf (ε'.hom.app (op T') (pOf E ≫ ι))) := by
      apply R'rep.pointOf_eq_iff.mp
      rw [hpt', R'rep.pointOf_objOf]
    dsimp only
    exact tr_restrict f k' (hfstE e) (hsndE e) (hfstE E) (hsndE E)
  · intro T a b c e₁ e₂
    have hmid' : (R'rep.objOf (ε'.hom.app (op T) (pOf e₁ ≫ ι))).snd =
        (R'rep.objOf (ε'.hom.app (op T) (pOf e₂ ≫ ι))).fst := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective
      rw [hbase_objOf R'rep, hsource_objOf R'rep]
      have e1 : R'rep.toBase.app (op T) (ε'.hom.app (op T) (pOf e₁ ≫ ι)) =
          (pOf e₁ ≫ ι) ≫ t' := by
        have h := congrArg (fun α : yoneda.obj R' ⟶ yoneda.obj U' =>
          α.app (op T) (pOf e₁ ≫ ι)) hε't
        simpa using h
      have e2 : R'rep.toSource.app (op T) (ε'.hom.app (op T) (pOf e₂ ≫ ι)) =
          (pOf e₂ ≫ ι) ≫ s' := by
        have h := congrArg (fun α : yoneda.obj R' ⟶ yoneda.obj U' =>
          α.app (op T) (pOf e₂ ≫ ι)) hε's
        simpa using h
      rw [e1, e2, Category.assoc, Category.assoc, hGPt, hGPs, hpOf_target e₁, hpOf_source e₂]
    have hcompPQ : pOf e₁ ≫ GP.target = pOf e₂ ≫ GP.source := by
      rw [hpOf_target e₁, hpOf_source e₂]
    have hp12 : pOf (e₁ ≪≫ e₂) =
        pullback.lift (pOf e₁) (pOf e₂) hcompPQ ≫ GP.composition := by
      have hmid0 : (R0rep.objOf (ε.hom.app (op T) (pOf e₁))).snd =
          (R0rep.objOf (ε.hom.app (op T) (pOf e₂))).fst := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective
        rw [hbase_objOf R0rep, hsource_objOf R0rep]
        have e1 : R0rep.toBase.app (op T) (ε.hom.app (op T) (pOf e₁)) =
            pOf e₁ ≫ GP.target := by
          have h := congrArg (fun α : yoneda.obj P ⟶ yoneda.obj U' =>
            α.app (op T) (pOf e₁)) hεt
          simpa using h
        have e2 : R0rep.toSource.app (op T) (ε.hom.app (op T) (pOf e₂)) =
            pOf e₂ ≫ GP.source := by
          have h := congrArg (fun α : yoneda.obj P ⟶ yoneda.obj U' =>
            α.app (op T) (pOf e₂)) hεs
          simpa using h
        rw [e1, e2, hcompPQ]
      have hj1 : Nonempty (R0rep.objOf (ε.hom.app (op T) (pOf e₁)) ≅ ⟨a, b, e₁⟩) := by
        apply R0rep.pointOf_eq_iff.mp
        rw [R0rep.pointOf_objOf]
        exact hpOf_spec e₁
      have hj2 : Nonempty (R0rep.objOf (ε.hom.app (op T) (pOf e₂)) ≅ ⟨b, c, e₂⟩) := by
        apply R0rep.pointOf_eq_iff.mp
        rw [R0rep.pointOf_objOf]
        exact hpOf_spec e₂
      obtain ⟨j₁⟩ := hj1
      obtain ⟨j₂⟩ := hj2
      obtain ⟨k⟩ := comp_iso j₁ j₂ hmid0 rfl
      have hmatchpt := hmatch0.composition_match (pOf e₁) (pOf e₂) hcompPQ hmid0
      have hptEq : R0rep.pointOf ⟨(R0rep.objOf (ε.hom.app (op T) (pOf e₁))).fst,
          (R0rep.objOf (ε.hom.app (op T) (pOf e₂))).snd,
          (R0rep.objOf (ε.hom.app (op T) (pOf e₁))).iso ≪≫
            eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) hmid0) ≪≫
            (R0rep.objOf (ε.hom.app (op T) (pOf e₂))).iso⟩ =
          R0rep.pointOf ⟨a, c, e₁ ≪≫ e₂⟩ := by
        have hobj : (⟨a, c, e₁ ≪≫ eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj)
            (rfl : b = b)) ≪≫ e₂⟩ :
            CategoricalPullback (a0.app ⟨op T⟩).toFunctor (a0.app ⟨op T⟩).toFunctor) =
            ⟨a, c, e₁ ≪≫ e₂⟩ := by
          simp
        rw [← hobj]
        exact R0rep.pointOf_eq_iff.mpr ⟨k⟩
      have hεq : ε.hom.app (op T) (pullback.lift (pOf e₁) (pOf e₂) hcompPQ ≫ GP.composition) =
          ε.hom.app (op T) (pOf (e₁ ≪≫ e₂)) :=
        hmatchpt.trans (hptEq.trans (hpOf_spec (e₁ ≪≫ e₂)).symm)
      have h2 := congrArg (fun z => ε.inv.app (op T) z) hεq
      have h3 : pullback.lift (pOf e₁) (pOf e₂) hcompPQ ≫ GP.composition =
          pOf (e₁ ≪≫ e₂) := by
        simpa using h2
      exact h3.symm
    have hpt' : ε'.hom.app (op T) (pOf (e₁ ≪≫ e₂) ≫ ι) =
        R'rep.pointOf ⟨(R'rep.objOf (ε'.hom.app (op T) (pOf e₁ ≫ ι))).fst,
          (R'rep.objOf (ε'.hom.app (op T) (pOf e₂ ≫ ι))).snd,
          (R'rep.objOf (ε'.hom.app (op T) (pOf e₁ ≫ ι))).iso ≪≫
            eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) hmid') ≪≫
            (R'rep.objOf (ε'.hom.app (op T) (pOf e₂ ≫ ι))).iso⟩ := by
      rw [hp12]
      have hlift : (pullback.lift (pOf e₁ ≫ ι) (pOf e₂ ≫ ι)
          (by simpa only [Category.assoc, hGR't, hGR's, hGPt, hGPs] using hcompPQ)) ≫
          GR'.composition =
          (pullback.lift (pOf e₁) (pOf e₂) hcompPQ ≫ GP.composition) ≫ ι :=
        hcomp (pOf e₁) (pOf e₂) hcompPQ
      rw [← hlift]
      exact hmatch'.composition_match (pOf e₁ ≫ ι) (pOf e₂ ≫ ι) _ hmid'
    obtain ⟨k'⟩ : Nonempty (R'rep.objOf (ε'.hom.app (op T) (pOf (e₁ ≪≫ e₂) ≫ ι)) ≅
        ⟨(R'rep.objOf (ε'.hom.app (op T) (pOf e₁ ≫ ι))).fst,
         (R'rep.objOf (ε'.hom.app (op T) (pOf e₂ ≫ ι))).snd,
         (R'rep.objOf (ε'.hom.app (op T) (pOf e₁ ≫ ι))).iso ≪≫
           eqToIso (congrArg ((a'.app ⟨op T⟩).toFunctor.obj) hmid') ≪≫
           (R'rep.objOf (ε'.hom.app (op T) (pOf e₂ ≫ ι))).iso⟩) := by
      apply R'rep.pointOf_eq_iff.mp
      rw [R'rep.pointOf_objOf]
      exact hpt'
    dsimp only
    rw [tr_comp (hfstE e₁) (hsndE e₁) (hfstE e₂) (hsndE e₂) hmid']
    exact tr_eq_of_iso k' (hfstE (e₁ ≪≫ e₂)) (hsndE (e₁ ≪≫ e₂)) (hfstE e₁) (hsndE e₂)
  · intro T p hsrc htgt
    have h1 : ε.hom.app (op T)
        (pOf (R0rep.objOf (ε.hom.app (op T) p)).iso) = ε.hom.app (op T) p := by
      rw [hpOf_spec]
      exact R0rep.pointOf_objOf _
    have hp : pOf (R0rep.objOf (ε.hom.app (op T) p)).iso = p := by
      have h2 := congrArg (fun z => ε.inv.app (op T) z) h1
      simpa using h2
    have hd : R'rep.objOf (ε'.hom.app (op T)
        (pOf (R0rep.objOf (ε.hom.app (op T) p)).iso ≫ ι)) =
        R'rep.objOf (ε'.hom.app (op T) (p ≫ ι)) :=
      congrArg (fun q : T ⟶ P => R'rep.objOf (ε'.hom.app (op T) (q ≫ ι))) hp
    dsimp only
    exact tr_eq_of_eq hd (hfstE _) (hsndE _) hsrc htgt
end HodgeAtoms.Stack
