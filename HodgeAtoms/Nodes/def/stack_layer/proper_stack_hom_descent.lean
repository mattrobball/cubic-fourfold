module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_morphism_faithful
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.proper_descent_fppf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.space_rep_from_iso_classes
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.exists_isoClass_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.iso_class_presheaf_two_fibre_product_isSheaf_of_thin
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.alg_space_fppf_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

/-! # Properness of representable morphisms of stacks descends along covers -/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry.Spaces

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
/-- Restriction of an object of a stack along a morphism of test schemes. -/
local notation "res" Z:max g:max z:max =>
  (((StackInGroupoids.toSchPseudofunctor Z).map (Quiver.Hom.toLoc (Quiver.Hom.op g))).toFunctor.obj
    z)

set_option quotPrecheck false in
/-- Restriction of a morphism of a stack along a morphism of test schemes. -/
local notation "resm" Z:max g:max m:max =>
  (((StackInGroupoids.toSchPseudofunctor Z).map (Quiver.Hom.toLoc (Quiver.Hom.op g))).toFunctor.map
    m)

/-- The morphism of schemes under a section of the stack of a scheme. -/
local notation "pt" s:max => Pseudofunctor.ofPresheaf.objEquiv _ s

/-- Morphisms of a stack which agree after a flat surjective base change locally of finite
presentation are equal. -/
private theorem hom_ext_of_cover (Z : StackInGroupoids.{u}) {V W : Scheme.{u}} (w : W ⟶ V)
    [Flat w] [LocallyOfFinitePresentation w] [Surjective w]
    {z z' : Z.toSchPseudofunctor.obj ⟨op V⟩} (α α' : z ⟶ z') (h : resm Z w α = resm Z w α') :
    α = α' := by
  have := Z.isStack
  have hR : Sieve.generate (Presieve.singleton w) ∈ Scheme.fppfTopology V :=
    Precoverage.generate_mem_toGrothendieck w.singleton_mem_fppfPrecoverage
  have ff := (Z.toSchPseudofunctor.isPrestackFor' _ hR).fullyFaithful
  refine ff.map_injective (Pseudofunctor.DescentData.hom_ext fun i => ?_)
  obtain ⟨Y, a, b, hb, hab⟩ := i.property
  cases hb
  let e := Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp' w.op.toLoc a.op.toLoc
    i.obj.hom.op.toLoc (by rw [← hab]; rfl))
  change resm Z i.obj.hom α = resm Z i.obj.hom α'
  have h₁ := e.hom.naturality α
  have h₂ := e.hom.naturality α'
  dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at h₁ h₂
  rw [h] at h₁
  exact (cancel_mono (e.hom.app z')).1 (h₁.trans h₂.symm)

/-- In a stack with at most one morphism between any two objects, two objects which are isomorphic
after a flat surjective base change locally of finite presentation are isomorphic. -/
private theorem nonempty_iso_of_cover (Z : StackInGroupoids.{u}) {V W : Scheme.{u}} (w : W ⟶ V)
    [Flat w] [LocallyOfFinitePresentation w] [Surjective w]
    (thin : ∀ (U : Scheme.{u}) (a b : Z.toSchPseudofunctor.obj ⟨op U⟩), Subsingleton (a ⟶ b))
    (z z' : Z.toSchPseudofunctor.obj ⟨op V⟩) (e : res Z w z ≅ res Z w z') :
    Nonempty (z ≅ z') := by
  have := Z.isStack
  have := Z.isGroupoid
  have hR : Sieve.generate (Presieve.singleton w) ∈ Scheme.fppfTopology V :=
    Precoverage.generate_mem_toGrothendieck w.singleton_mem_fppfPrecoverage
  have ff := (Z.toSchPseudofunctor.isPrestackFor' _ hR).fullyFaithful
  have loc : ∀ i : (Sieve.generate (Presieve.singleton w)).arrows.category,
      Nonempty (res Z i.obj.hom z ⟶ res Z i.obj.hom z') := fun i => by
    obtain ⟨Y, a, b, hb, hab⟩ := i.property
    cases hb
    let c := Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp' w.op.toLoc a.op.toLoc
      i.obj.hom.op.toLoc (by rw [← hab]; rfl))
    exact ⟨c.hom.app z ≫ resm Z a e.hom ≫ c.inv.app z'⟩
  let φ : (Z.toSchPseudofunctor.toDescentData
        (fun i : (Sieve.generate (Presieve.singleton w)).arrows.category => i.obj.hom)).obj z ⟶
      (Z.toSchPseudofunctor.toDescentData
        (fun i : (Sieve.generate (Presieve.singleton w)).arrows.category => i.obj.hom)).obj z' :=
    { hom := fun i => Classical.choice (loc i)
      comm := fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ => by
        have c₁ := Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp' i₁.obj.hom.op.toLoc
          f₁.op.toLoc q.op.toLoc (by rw [← hf₁]; rfl))
        have c₂ := Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp' i₂.obj.hom.op.toLoc
          f₂.op.toLoc q.op.toLoc (by rw [← hf₂]; rfl))
        have : Subsingleton (res Z f₁ (res Z i₁.obj.hom z) ⟶ res Z f₂ (res Z i₂.obj.hom z')) :=
          (Iso.homCongr (c₁.app z) (c₂.app z')).symm.subsingleton
        exact Subsingleton.elim (α := res Z f₁ (res Z i₁.obj.hom z) ⟶
          res Z f₂ (res Z i₂.obj.hom z')) _ _ }
  exact ⟨asIso (ff.preimage φ)⟩

/-- The base change of a representable morphism along a locally surjective morphism of stacks is
faithful, hence so is the morphism. -/
private theorem faithful_of_locallyLiftable
    {X A Y B : StackInGroupoids.{u}} {k : StackInGroupoids.Hom X A}
    {j : StackInGroupoids.Hom X Y} {f : StackInGroupoids.Hom A B} {t : StackInGroupoids.Hom Y B}
    (hsq : IsTwoCartesian k j f t) (hj : IsRepresentableWith IsProperHom j)
    (ht : ∀ (T : Scheme.{u}) (b : B.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
        ∃ y : Y.toSchPseudofunctor.obj ⟨op W⟩,
          Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅ res B g b))
    {V : Scheme.{u}} {a a' : A.toSchPseudofunctor.obj ⟨op V⟩} (α α' : a ⟶ a')
    (h : (f.app ⟨op V⟩).toFunctor.map α = (f.app ⟨op V⟩).toFunctor.map α') : α = α' := by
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
  obtain ⟨W, w, hflat, hlfp, hsurj, y₀, ⟨e⟩⟩ := ht V ((f.app ⟨op V⟩).toFunctor.obj a')
  have := hflat
  have := hlfp
  have := hsurj
  refine hom_ext_of_cover A w α α' ?_
  let n := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.naturality
    (show A.toSchPseudofunctor.StrongTrans B.toSchPseudofunctor from f) w.op.toLoc)
  have hf : (f.app ⟨op W⟩).toFunctor.map (resm A w α) =
      (f.app ⟨op W⟩).toFunctor.map (resm A w α') := by
    have h₁ := n.hom.naturality α
    have h₂ := n.hom.naturality α'
    dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at h₁ h₂
    rw [h] at h₁
    exact (cancel_mono (n.hom.app a')).1 (h₁.trans h₂.symm)
  let d : CategoricalPullback (f.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor :=
    ⟨res A w a', y₀, n.app a' ≪≫ e.symm⟩
  let c : CategoricalPullback (f.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor :=
    ⟨res A w a, y₀, asIso ((f.app ⟨op W⟩).toFunctor.map (resm A w α)) ≪≫ d.iso⟩
  let m : c ⟶ d := { fst := resm A w α, snd := 𝟙 y₀, w := by simp [c, d] }
  let m' : c ⟶ d := { fst := resm A w α', snd := 𝟙 y₀, w := by simp [c, d, hf] }
  let L := ((twoFibreProductLift.{u, u + 1, u, u + 1} f t k j θ).app ⟨op W⟩).toFunctor
  have : L.IsEquivalence := hθ ⟨op W⟩
  let ec := L.objObjPreimageIso c
  let ed := L.objObjPreimageIso d
  let μ := L.preimage (ec.hom ≫ m ≫ ed.inv)
  let μ' := L.preimage (ec.hom ≫ m' ≫ ed.inv)
  have hj' : (j.app ⟨op W⟩).toFunctor.map μ = (j.app ⟨op W⟩).toFunctor.map μ' := by
    have h₁ : (L.map μ).snd = (ec.hom ≫ m ≫ ed.inv).snd :=
      congrArg CategoricalPullback.Hom.snd (L.map_preimage _)
    have h₂ : (L.map μ').snd = (ec.hom ≫ m' ≫ ed.inv).snd :=
      congrArg CategoricalPullback.Hom.snd (L.map_preimage _)
    exact h₁.trans h₂.symm
  have hμ := faithful_of_representable hj μ μ' hj'
  have : ec.hom ≫ m ≫ ed.inv = ec.hom ≫ m' ≫ ed.inv := by
    rw [← L.map_preimage (ec.hom ≫ m ≫ ed.inv), ← L.map_preimage (ec.hom ≫ m' ≫ ed.inv)]
    exact congrArg L.map hμ
  rw [cancel_epi, cancel_mono] at this
  exact congrArg CategoricalPullback.Hom.fst this

/-- Properness of representable morphisms of stacks descends along a base change which is flat
surjective and locally of finite presentation on objects. -/
@[blueprint "proper_stack_hom_descent"]
theorem isProperStack_of_isTwoCartesian_of_locallyLiftable
    {X A Y B : StackInGroupoids.{u}} {k : StackInGroupoids.Hom X A}
    {j : StackInGroupoids.Hom X Y} {f : StackInGroupoids.Hom A B} {t : StackInGroupoids.Hom Y B}
    (hsq : IsTwoCartesian k j f t)
    (ht : ∀ (T : Scheme.{u}) (b : B.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
        ∃ y : Y.toSchPseudofunctor.obj ⟨op W⟩,
          Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅ res B g b))
    (hj : IsProperStack j) : IsProperStack f := by
  have hj' : IsRepresentableWith IsProperHom j := (IsProperStack.iff_representable _).1 hj
  refine (IsProperStack.iff_representable _).2 ((isRepresentableWith_iff _).2
    ⟨fun _ => A.isGroupoid _, fun _ => B.isGroupoid _, fun T s => ?_⟩)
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
  obtain ⟨W, w, hflat, hlfp, hsurj, y₀, ⟨e₀⟩⟩ :=
    ht T ((Pseudofunctor.yonedaEvaluation.{u + 1} B.toSchPseudofunctor T).obj s)
  have := hflat
  have := hlfp
  have := hsurj
  obtain ⟨y, ⟨α⟩⟩ : ∃ y : (schemeStack W).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor,
      Nonempty (
        ((show (schemeStack W).toSchPseudofunctor ⟶ Y.toSchPseudofunctor from y) ≫
          (show Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor from t)) ≅
        ((show (schemeStack W).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor from
            schemeStackMap w) ≫
          (show (schemeStack T).toSchPseudofunctor ⟶ B.toSchPseudofunctor from s))) := by
    let E := Pseudofunctor.yonedaEquiv.{u + 1} Y.toSchPseudofunctor W
    refine ⟨E.inverse.obj y₀,
      ⟨(Pseudofunctor.yonedaEquiv.{u + 1} B.toSchPseudofunctor W).functor.preimageIso ?_⟩⟩
    refine (show _ ≅ (t.app ⟨op W⟩).toFunctor.obj y₀ from
      (t.app ⟨op W⟩).toFunctor.mapIso (E.counitIso.app y₀)) ≪≫ e₀ ≪≫ ?_
    refine ((Cat.Hom.toNatIso (s.naturality w.op.toLoc)).app
      ((Pseudofunctor.ofPresheaf.objEquiv (op T)).symm (𝟙 T))).symm ≪≫
      eqToIso (congrArg (s.app ⟨op W⟩).toFunctor.obj ?_)
    refine (Pseudofunctor.ofPresheaf.objEquiv (op W)).injective ?_
    change w ≫ 𝟙 T = 𝟙 W ≫ w
    rw [Category.comp_id, Category.id_comp]
  obtain ⟨R', hR'⟩ := ((isRepresentableWith_iff _).1 hj').2.2 W y
  let Fj := twoFibreProductStack j y
  let F := twoFibreProductStack f s
  have thin : ∀ (V : Scheme.{u}) (c d : F.toSchPseudofunctor.obj ⟨op V⟩), Subsingleton (c ⟶ d) := by
    intro V c d
    refine ⟨fun φ ψ => ?_⟩
    have hs : φ.snd = ψ.snd :=
      ((Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj T) ⟨op V⟩).subsingleton
        c.snd d.snd).elim _ _
    refine CategoricalPullback.hom_ext
      (faithful_of_locallyLiftable hsq hj' ht φ.fst ψ.fst ?_) hs
    have h₁ := φ.w
    have h₂ := ψ.w
    rw [hs] at h₁
    exact (cancel_mono d.iso.hom).1 (h₁.trans h₂.symm)
  let p : Fj.toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} j y
  let q : Fj.toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j y
  let cell : (p ≫ (show X.toSchPseudofunctor ⟶ A.toSchPseudofunctor from k)) ≫
        (show A.toSchPseudofunctor ⟶ B.toSchPseudofunctor from f) ≅
      (q ≫ (show (schemeStack W).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor from
          schemeStackMap w)) ≫
        (show (schemeStack T).toSchPseudofunctor ⟶ B.toSchPseudofunctor from s) :=
    α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso p θ ≪≫ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} j y)
        (show Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor from t) ≪≫
      α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso q α ≪≫ (α_ _ _ _).symm
  let Φ : Fj.toSchPseudofunctor.StrongTrans F.toSchPseudofunctor :=
    twoFibreProductLift.{u, u + 1, u, u + 1} f s (p ≫ k)
      (q ≫ (show (schemeStack W).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor from
        schemeStackMap w)) cell
  have hΦ : ∀ (V : Scheme.{u}) (c : Fj.toSchPseudofunctor.obj ⟨op V⟩),
      ((Φ.app ⟨op V⟩).toFunctor.obj c).iso.hom =
        (θ.hom.as.app ⟨op V⟩).toNatTrans.app c.fst ≫
          (t.app ⟨op V⟩).toFunctor.map c.iso.hom ≫
            (α.hom.as.app ⟨op V⟩).toNatTrans.app c.snd := by
    intro V c
    change (cell.hom.as.app ⟨op V⟩).toNatTrans.app c = _
    simp [cell, p, q, twoFibreProductComm]
    rfl
  have subT : ∀ (V : Scheme.{u}) (x x' : (schemeStack T).toSchPseudofunctor.obj ⟨op V⟩),
      Subsingleton (x ⟶ x') := fun V x x' =>
    (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj T) ⟨op V⟩).subsingleton x x'
  have natα : ∀ (V : Scheme.{u}) {v v' : (schemeStack W).toSchPseudofunctor.obj ⟨op V⟩}
      (σ : v ⟶ v'),
      (t.app ⟨op V⟩).toFunctor.map ((y.app ⟨op V⟩).toFunctor.map σ) ≫
          (α.hom.as.app ⟨op V⟩).toNatTrans.app v' =
        (α.hom.as.app ⟨op V⟩).toNatTrans.app v ≫
          (s.app ⟨op V⟩).toFunctor.map (((schemeStackMap w).app ⟨op V⟩).toFunctor.map σ) :=
    fun V _ _ σ => (α.hom.as.app ⟨op V⟩).toNatTrans.naturality σ
  have key : ∀ (V : Scheme.{u}) (v : V ⟶ W) (z : F.toSchPseudofunctor.obj ⟨op V⟩),
      (pt z.snd : V ⟶ T) = v ≫ w →
      ∃ c : Fj.toSchPseudofunctor.obj ⟨op V⟩, (pt c.snd : V ⟶ W) = v ∧
        Nonempty ((Φ.app ⟨op V⟩).toFunctor.obj c ≅ z) := by
    intro V v z hz
    let v' : (schemeStack W).toSchPseudofunctor.obj ⟨op V⟩ :=
      (Pseudofunctor.ofPresheaf.objEquiv (op V)).symm v
    have e : ((schemeStackMap w).app ⟨op V⟩).toFunctor.obj v' = z.snd :=
      (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective hz.symm
    let c₁ : (t.app ⟨op V⟩).toFunctor.obj ((y.app ⟨op V⟩).toFunctor.obj v') ≅
        (s.app ⟨op V⟩).toFunctor.obj z.snd :=
      asIso ((α.hom.as.app ⟨op V⟩).toNatTrans.app v') ≪≫
        eqToIso (congrArg (s.app ⟨op V⟩).toFunctor.obj e)
    let d : CategoricalPullback (f.app ⟨op V⟩).toFunctor (t.app ⟨op V⟩).toFunctor :=
      ⟨z.fst, (y.app ⟨op V⟩).toFunctor.obj v', z.iso ≪≫ c₁.symm⟩
    let L := ((twoFibreProductLift.{u, u + 1, u, u + 1} f t k j θ).app ⟨op V⟩).toFunctor
    have : L.IsEquivalence := hθ ⟨op V⟩
    let x := L.objPreimage d
    let m : L.obj x ≅ d := L.objObjPreimageIso d
    let c' : (j.app ⟨op V⟩).toFunctor.obj x ≅ (y.app ⟨op V⟩).toFunctor.obj v' :=
      (CategoricalPullback.π₂ _ _).mapIso m
    let c : Fj.toSchPseudofunctor.obj ⟨op V⟩ := ⟨x, v', c'⟩
    refine ⟨c, rfl, ⟨CategoricalPullback.mkIso ((CategoricalPullback.π₁ _ _).mapIso m)
      (eqToIso e) ?_⟩⟩
    have hm : (f.app ⟨op V⟩).toFunctor.map m.hom.fst ≫ z.iso.hom ≫ c₁.inv =
        (θ.hom.as.app ⟨op V⟩).toNatTrans.app x ≫ (t.app ⟨op V⟩).toFunctor.map m.hom.snd := m.hom.w
    have h := congrArg (· ≫ c₁.hom) hm
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    rw [hΦ]
    change (f.app ⟨op V⟩).toFunctor.map m.hom.fst ≫ z.iso.hom =
      ((θ.hom.as.app ⟨op V⟩).toNatTrans.app x ≫ (t.app ⟨op V⟩).toFunctor.map m.hom.snd ≫
        ((α.hom.as.app ⟨op V⟩).toNatTrans.app v')) ≫
        (s.app ⟨op V⟩).toFunctor.map (eqToHom e)
    refine h.trans ?_
    simp only [c₁, Iso.trans_hom, asIso_hom, eqToIso.hom, eqToHom_map, Category.assoc]
  have inj : ∀ (V : Scheme.{u}) (c c' : Fj.toSchPseudofunctor.obj ⟨op V⟩),
      (pt c.snd : V ⟶ W) = pt c'.snd →
      ((Φ.app ⟨op V⟩).toFunctor.obj c ≅ (Φ.app ⟨op V⟩).toFunctor.obj c') → Nonempty (c ≅ c') := by
    intro V c c' hc n
    have e : c.snd = c'.snd := (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective hc
    let σ : c.snd ⟶ c'.snd := eqToHom e
    have hn : (f.app ⟨op V⟩).toFunctor.map n.hom.fst ≫ ((Φ.app ⟨op V⟩).toFunctor.obj c').iso.hom =
        ((Φ.app ⟨op V⟩).toFunctor.obj c).iso.hom ≫
          (s.app ⟨op V⟩).toFunctor.map n.hom.snd := n.hom.w
    have hs : n.hom.snd = ((schemeStackMap w).app ⟨op V⟩).toFunctor.map σ := (subT V _ _).elim _ _
    rw [hΦ, hΦ, hs, Category.assoc, Category.assoc, ← natα] at hn
    simp only [← Category.assoc] at hn
    rw [cancel_mono] at hn
    let γ : (j.app ⟨op V⟩).toFunctor.obj c.fst ⟶ (j.app ⟨op V⟩).toFunctor.obj c'.fst :=
      c.iso.hom ≫ (y.app ⟨op V⟩).toFunctor.map σ ≫ c'.iso.inv
    let L := ((twoFibreProductLift.{u, u + 1, u, u + 1} f t k j θ).app ⟨op V⟩).toFunctor
    have : L.IsEquivalence := hθ ⟨op V⟩
    have hγ : (t.app ⟨op V⟩).toFunctor.map γ ≫ (t.app ⟨op V⟩).toFunctor.map c'.iso.hom =
        (t.app ⟨op V⟩).toFunctor.map c.iso.hom ≫
          (t.app ⟨op V⟩).toFunctor.map ((y.app ⟨op V⟩).toFunctor.map σ) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ (by simp only [γ, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    let n' : L.obj c.fst ⟶ L.obj c'.fst :=
      { fst := n.hom.fst
        snd := γ
        w := by
          change (f.app ⟨op V⟩).toFunctor.map n.hom.fst ≫
              (θ.hom.as.app ⟨op V⟩).toNatTrans.app c'.fst =
            (θ.hom.as.app ⟨op V⟩).toNatTrans.app c.fst ≫ (t.app ⟨op V⟩).toFunctor.map γ
          rw [← cancel_mono ((t.app ⟨op V⟩).toFunctor.map c'.iso.hom), Category.assoc,
            Category.assoc, hγ]
          simpa only [Category.assoc] using hn }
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
    have := Fj.isGroupoid V
    have : IsIso μ := IsGroupoid.all_isIso μ
    exact ⟨asIso μ⟩
  have square : ∀ (Q : SchemePresheaf.{u}) (πQ : Q ⟶ yoneda.obj T)
      (e : ∀ V : Scheme.{u}, Q.obj (op V) → F.toSchPseudofunctor.obj ⟨op V⟩),
      (∀ (V V' : Scheme.{u}) (g : V' ⟶ V) (x : Q.obj (op V)),
        Nonempty (res F g (e V x) ≅ e V' (Q.map g.op x))) →
      (∀ (V : Scheme.{u}) (x x' : Q.obj (op V)), Nonempty (e V x ≅ e V x') → x = x') →
      (∀ (V : Scheme.{u}) (z : F.toSchPseudofunctor.obj ⟨op V⟩), ∃ x, Nonempty (e V x ≅ z)) →
      (∀ (V : Scheme.{u}) (x : Q.obj (op V)), πQ.app (op V) x = (pt (e V x).snd : V ⟶ T)) →
      ∃ a : R'.space ⟶ Q, IsPullback a R'.toBase πQ (yoneda.map w) := by
    intro Q πQ e hmap hinj hsur hπ
    let cr : ∀ V : Scheme.{u}, R'.space.obj (op V) → Fj.toSchPseudofunctor.obj ⟨op V⟩ :=
      fun V r => (R'.equiv (op V)).obj
        (show ULift.{u + 1} (Discrete (R'.space.obj (op V))) from ⟨⟨r⟩⟩)
    have crmap : ∀ (V V' : Scheme.{u}) (g : V' ⟶ V) (r : R'.space.obj (op V)),
        Nonempty (cr V' (R'.space.map g.op r) ≅ res Fj g (cr V r)) := fun V V' g r =>
      ⟨(R'.naturality g.op).app (show ULift.{u + 1} (Discrete (R'.space.obj (op V))) from ⟨⟨r⟩⟩)⟩
    have crinj : ∀ (V : Scheme.{u}) (r r' : R'.space.obj (op V)),
        Nonempty (cr V r ≅ cr V r') → r = r' := fun V r r' ⟨i⟩ => by
      have := R'.isEquivalence (op V)
      exact Pseudofunctor.ofPresheaf.eq_of_hom (P := R'.space) ((R'.equiv (op V)).preimageIso i).hom
    have crsurj : ∀ (V : Scheme.{u}) (c : Fj.toSchPseudofunctor.obj ⟨op V⟩),
        ∃ r, Nonempty (cr V r ≅ c) := fun V c => by
      have := R'.isEquivalence (op V)
      exact ⟨((R'.equiv (op V)).objPreimage c).down.as,
        ⟨(R'.equiv (op V)).objObjPreimageIso c⟩⟩
    choose a ha using fun (V : Scheme.{u}) (r : R'.space.obj (op V)) =>
      hsur V ((Φ.app ⟨op V⟩).toFunctor.obj (cr V r))
    have anat : ∀ (V V' : Scheme.{u}) (g : V' ⟶ V) (r : R'.space.obj (op V)),
        a V' (R'.space.map g.op r) = Q.map g.op (a V r) := by
      intro V V' g r
      refine hinj V' _ _ ?_
      obtain ⟨i₁⟩ := ha V' (R'.space.map g.op r)
      obtain ⟨i₂⟩ := crmap V V' g r
      obtain ⟨i₃⟩ := ha V r
      obtain ⟨i₄⟩ := hmap V V' g (a V r)
      exact ⟨i₁ ≪≫ (Φ.app ⟨op V'⟩).toFunctor.mapIso i₂ ≪≫
        (Cat.Hom.toNatIso (Φ.naturality g.op.toLoc)).app (cr V r) ≪≫
        ((F.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso i₃.symm) ≪≫ i₄⟩
    let aN : R'.space ⟶ Q :=
      { app := fun V => TypeCat.ofHom fun r => a V.unop r
        naturality := fun V V' g => by
          ext r
          exact anat V.unop V'.unop g.unop r }
    have hbase : ∀ (V : Scheme.{u}) (r : R'.space.obj (op V)),
        πQ.app (op V) (a V r) = (pt (cr V r).snd : V ⟶ W) ≫ w := by
      intro V r
      rw [hπ]
      obtain ⟨i⟩ := ha V r
      exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) i.hom.snd
    refine ⟨aN, IsPullback.of_forall_isPullback_app fun V => ?_⟩
    obtain ⟨V⟩ := V
    refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun r r' h => ?_, fun x v h => ?_⟩
    · ext r
      exact hbase V r
    · obtain ⟨h₁, h₂⟩ := h
      change a V r = a V r' at h₁
      change (pt (cr V r).snd : V ⟶ W) = pt (cr V r').snd at h₂
      obtain ⟨i⟩ := ha V r
      obtain ⟨i'⟩ := ha V r'
      rw [h₁] at i
      exact crinj V r r' (inj V _ _ h₂ (i.symm ≪≫ i'))
    · have h' : (pt (e V x).snd : V ⟶ T) = (v : V ⟶ W) ≫ w := (hπ V x).symm.trans h
      obtain ⟨c, hc, ⟨i⟩⟩ := key V v (e V x) h'
      obtain ⟨r, ⟨i'⟩⟩ := crsurj V c
      refine ⟨r, ?_, ?_⟩
      · change a V r = x
        refine hinj V _ _ ?_
        obtain ⟨i₁⟩ := ha V r
        exact ⟨i₁ ≪≫ (Φ.app ⟨op V⟩).toFunctor.mapIso i' ≪≫ i⟩
      · change (pt (cr V r).snd : V ⟶ W) = v
        rw [← hc]
        exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj W) i'.hom.snd
  have small : ∀ V : Scheme.{u}ᵒᵖ, Small.{u} (Quotient (isIsomorphicSetoid
      (CategoricalPullback (f.app ⟨V⟩).toFunctor (s.app ⟨V⟩).toFunctor))) := by
    rintro ⟨V⟩
    have rep : ∀ c : F.toSchPseudofunctor.obj ⟨op V⟩, ∃ p : Σ τ : V ⟶ T,
        R'.space.obj (op (Limits.pullback τ w)), (pt c.snd : V ⟶ T) = p.1 ∧
        ∃ c₀ : Fj.toSchPseudofunctor.obj ⟨op (Limits.pullback p.1 w)⟩,
          Nonempty ((R'.equiv (op (Limits.pullback p.1 w))).obj
              (show ULift.{u + 1} (Discrete (R'.space.obj (op (Limits.pullback p.1 w)))) from
                ⟨⟨p.2⟩⟩) ≅ c₀) ∧
          Nonempty ((Φ.app ⟨op (Limits.pullback p.1 w)⟩).toFunctor.obj c₀ ≅
            res F (Limits.pullback.fst p.1 w) c) := by
      intro c
      let τ : V ⟶ T := pt c.snd
      have hz : (pt (res F (Limits.pullback.fst τ w) c).snd : Limits.pullback τ w ⟶ T) =
          Limits.pullback.snd τ w ≫ w :=
        (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj T)
          (Limits.pullback.fst τ w).op.toLoc c.snd).trans
          (Limits.pullback.condition :
            Limits.pullback.fst τ w ≫ τ = Limits.pullback.snd τ w ≫ w)
      obtain ⟨c₀, -, i⟩ := key _ (Limits.pullback.snd τ w) _ hz
      have := R'.isEquivalence (op (Limits.pullback τ w))
      exact ⟨⟨τ, ((R'.equiv (op (Limits.pullback τ w))).objPreimage c₀).down.as⟩, rfl, c₀,
        ⟨(R'.equiv (op (Limits.pullback τ w))).objObjPreimageIso c₀⟩, i⟩
    choose g hg using rep
    have : Small.{u} (Quotient (isIsomorphicSetoid (F.toSchPseudofunctor.obj ⟨op V⟩))) := by
      refine small_of_injective (f := fun q => g q.out) fun q q' h => ?_
      have main : ∀ (p : Σ τ : V ⟶ T, R'.space.obj (op (Limits.pullback τ w)))
          (c c' : F.toSchPseudofunctor.obj ⟨op V⟩),
          (∃ c₀ : Fj.toSchPseudofunctor.obj ⟨op (Limits.pullback p.1 w)⟩,
            Nonempty ((R'.equiv (op (Limits.pullback p.1 w))).obj
              (show ULift.{u + 1} (Discrete (R'.space.obj (op (Limits.pullback p.1 w)))) from
                ⟨⟨p.2⟩⟩) ≅ c₀) ∧
            Nonempty ((Φ.app ⟨op (Limits.pullback p.1 w)⟩).toFunctor.obj c₀ ≅
              res F (Limits.pullback.fst p.1 w) c)) →
          (∃ c₀ : Fj.toSchPseudofunctor.obj ⟨op (Limits.pullback p.1 w)⟩,
            Nonempty ((R'.equiv (op (Limits.pullback p.1 w))).obj
              (show ULift.{u + 1} (Discrete (R'.space.obj (op (Limits.pullback p.1 w)))) from
                ⟨⟨p.2⟩⟩) ≅ c₀) ∧
            Nonempty ((Φ.app ⟨op (Limits.pullback p.1 w)⟩).toFunctor.obj c₀ ≅
              res F (Limits.pullback.fst p.1 w) c')) → Nonempty (c ≅ c') := by
        rintro p c c' ⟨c₀, ⟨i₁⟩, ⟨i₂⟩⟩ ⟨c₀', ⟨i₁'⟩, ⟨i₂'⟩⟩
        exact nonempty_iso_of_cover F (Limits.pullback.fst p.1 w) thin c c'
          (i₂.symm ≪≫ (Φ.app ⟨op (Limits.pullback p.1 w)⟩).toFunctor.mapIso (i₁.symm ≪≫ i₁') ≪≫ i₂')
      have h₁ := (hg q.out).2
      have h₂ := (hg q'.out).2
      change g q.out = g q'.out at h
      rw [← h] at h₂
      have := main _ _ _ h₁ h₂
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      exact Quotient.sound this
    exact this
  have hsheaf := iso_class_presheaf_two_fibre_product_isSheaf_of_thin f s (fun V => thin V.unop)
  let P : SchemePresheaf.{u} := isoClassPresheaf
    (fun b : Scheme.{u}ᵒᵖ => CategoricalPullback (f.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor)
    (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f s v)
    (fun b => twoFibreProductMapId.{u, u + 1} f s b)
    (fun v v' => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f s v v' (v ≫ v') rfl)
  have hex : ∀ (V : Scheme.{u}) (x : P.obj (op V)), ∃ c : F.toSchPseudofunctor.obj ⟨op V⟩,
      isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f s v)
        (fun b => twoFibreProductMapId.{u, u + 1} f s b)
        (fun v v' => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f s v v' (v ≫ v') rfl)
        (b := op V) c = x := fun V x => exists_isoClass_eq _ _ _ x
  choose e he using hex
  have hmap : ∀ (V V' : Scheme.{u}) (g : V' ⟶ V) (x : P.obj (op V)),
      Nonempty (res F g (e V x) ≅ e V' (P.map g.op x)) := by
    intro V V' g x
    refine (isoClass_eq_iff (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f s v)
      (fun b => twoFibreProductMapId.{u, u + 1} f s b)
      (fun v v' => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f s v v' (v ≫ v') rfl)
      (b := op V')).1 ?_
    rw [he]
    conv_rhs => rw [← he V x]
    exact (map_isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f s v)
      (fun b => twoFibreProductMapId.{u, u + 1} f s b)
      (fun v v' => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f s v v' (v ≫ v') rfl)
      (b := op V) g.op (e V x)).symm
  let πP : P ⟶ yoneda.obj T :=
    { app := fun V => TypeCat.ofHom fun x => (pt (e V.unop x).snd : V.unop ⟶ T)
      naturality := fun V V' g => by
        ext x
        obtain ⟨i⟩ := hmap V.unop V'.unop g.unop x
        exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) i.hom.snd).symm.trans
          (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj T)
            g.unop.op.toLoc (e V.unop x).snd) }
  have hP : IsAlgebraicSpace P := by
    obtain ⟨a, hsqP⟩ := square P πP e hmap
      (fun V x x' h => by
        have := (isoClass_eq_iff (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f s v)
          (fun b => twoFibreProductMapId.{u, u + 1} f s b)
          (fun v v' => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f s v v' (v ≫ v') rfl)
          (b := op V)).2 h
        rwa [he, he] at this)
      (fun V z => ⟨_, (isoClass_eq_iff
        (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f s v)
        (fun b => twoFibreProductMapId.{u, u + 1} f s b)
        (fun v v' => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f s v v' (v ≫ v') rfl)
        (b := op V)).1 (he V _)⟩)
      (fun V x => rfl)
    refine isAlgebraicSpace_of_fppf_pullbacks (T := T) (ι := PUnit.{u + 1}) (U := fun _ => W)
      (fun _ => w) ?_ P ((isSheaf_iff_isSheaf_of_type _ _).2 hsheaf) πP fun _ => ?_
    · rw [Sieve.ofArrows, Presieve.ofArrows_pUnit]
      exact Precoverage.generate_mem_toGrothendieck w.singleton_mem_fppfPrecoverage
    · exact R'.isAlgebraicSpace.of_iso hsqP.isoPullback
  obtain ⟨R⟩ := spaceRep_from_isoClasses f s hP (fun V => by
    have := F.isGroupoid
    exact this V.unop) (fun V => thin V.unop)
  refine ⟨R, ?_⟩
  obtain ⟨a, hsqR⟩ : ∃ a : R'.space ⟶ R.space, IsPullback a R'.toBase R.toBase (yoneda.map w) := by
    refine square R.space R.toBase (fun V x => (R.equiv (op V)).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op V))) from ⟨⟨x⟩⟩))
      (fun V V' g x => ⟨((R.naturality g.op).app
        (show ULift.{u + 1} (Discrete (R.space.obj (op V))) from ⟨⟨x⟩⟩)).symm⟩)
      (fun V x x' ⟨i⟩ => ?_) (fun V z => ?_) (fun V x => rfl)
    · have := R.isEquivalence (op V)
      exact Pseudofunctor.ofPresheaf.eq_of_hom (P := R.space) ((R.equiv (op V)).preimageIso i).hom
    · have := R.isEquivalence (op V)
      exact ⟨((R.equiv (op V)).objPreimage z).down.as, ⟨(R.equiv (op V)).objObjPreimageIso z⟩⟩
  exact isProperHom_of_isPullback_fppf w R.space R.isAlgebraicSpace R.toBase R'.space
    R'.isAlgebraicSpace R'.toBase a hsqR hR'

end HodgeAtoms.Stack
