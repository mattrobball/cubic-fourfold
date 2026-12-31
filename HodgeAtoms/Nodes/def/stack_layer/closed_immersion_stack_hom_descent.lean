module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.etale_atlas_fppf_descent
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom_descent
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.proper_space_hom_comp_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent

/-! # Representable closed immersions of stacks descend along fppf covers -/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- The morphism of schemes under a section of the stack of a scheme. -/
local notation "pt" s:max => Pseudofunctor.ofPresheaf.objEquiv _ s

/-- An fppf sheaf over `T` which is a closed subscheme after a flat surjective base change
locally of finite presentation is a closed subscheme of `T`. -/
private theorem exists_isClosedImmersion_of_local {T W Z : Scheme.{u}} (g : W ⟶ T) [Flat g]
    [LocallyOfFinitePresentation g] [Surjective g] (F : SchemePresheaf.{u})
    (hF : Presheaf.IsSheaf Scheme.fppfTopology F) (q : F ⟶ yoneda.obj T) (ι : Z ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion ι]
    (h₁ : ∀ (V : Scheme.{u}) (a : V ⟶ W) (x x' : F.obj (op V)),
      q.app (op V) x = a ≫ g → q.app (op V) x' = a ≫ g → x = x')
    (h₂ : ∀ (V : Scheme.{u}) (a : V ⟶ W),
      (∃ x : F.obj (op V), q.app (op V) x = a ≫ g) ↔ ∃ b : V ⟶ Z, b ≫ ι = a) :
    ∃ (Z' : Scheme.{u}) (ι' : Z' ⟶ T), AlgebraicGeometry.IsClosedImmersion ι' ∧
      ∃ e : yoneda.obj Z' ≅ F, e.hom ≫ q = yoneda.map ι' := by
  have factor : ∀ {X Y V : Scheme.{u}} (m : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion m] (a : V ⟶ Y),
      (∃ b : V ⟶ X, b ≫ m = a) ↔ m.ker ≤ a.ker := by
    intro X Y V m _ a
    constructor
    · rintro ⟨b, rfl⟩
      exact Scheme.Hom.le_ker_comp b m
    · intro h
      exact ⟨IsClosedImmersion.lift m a h, IsClosedImmersion.lift_fac _ _ _⟩
  have ker_le : ∀ {Y V : Scheme.{u}} (J : Y.IdealSheafData) (a : V ⟶ Y),
      J ≤ a.ker ↔ J.comap a = ⊥ := by
    intro Y V J a
    rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le,
      le_bot_iff]
  have hcompat : ι.ker.comap (pullback.fst g g) = ι.ker.comap (pullback.snd g g) := by
    have step : ∀ (m n : pullback g g ⟶ W), m ≫ g = n ≫ g → ι.ker.comap n ≤ ι.ker.comap m := by
      intro m n hmn
      let J := ι.ker.comap m
      have h₀ : ι.ker ≤ (J.subschemeι ≫ m).ker := by
        rw [ker_le, Scheme.IdealSheafData.comap_comp, ← ker_le, J.ker_subschemeι]
      obtain ⟨x, hx⟩ := (h₂ _ _).2 ((factor ι _).2 h₀)
      have h₃ : ι.ker ≤ (J.subschemeι ≫ n).ker :=
        (factor ι _).1 ((h₂ _ _).1 ⟨x, hx.trans (by rw [Category.assoc, Category.assoc, hmn])⟩)
      rw [ker_le, Scheme.IdealSheafData.comap_comp, ← ker_le, J.ker_subschemeι] at h₃
      exact h₃
    exact le_antisymm (step _ _ pullback.condition.symm) (step _ _ pullback.condition)
  obtain ⟨J, hJ, -⟩ := FppfClosedSchemeDescent.fppf_closed_scheme_descent.{u, u, u}
    (A := PUnit.{u + 1}) (Ta := fun _ => W) (fun _ => g)
    (fun t => ⟨⟨⟩, g.surjective t⟩) (fun _ => ι.ker) (fun _ _ => hcompat)
  have reflect : ∀ {V V' : Scheme.{u}} (c : V' ⟶ V) [Flat c] [LocallyOfFinitePresentation c]
      [Surjective c] (I : V.IdealSheafData), I.comap c = ⊥ → I = ⊥ := by
    intro V V' c _ _ _ I hI
    obtain ⟨K, -, huniq, -⟩ := FppfClosedSchemeDescent.fppf_closed_scheme_descent.{u, u, u}
      (A := PUnit.{u + 1}) (Ta := fun _ => V') (fun _ => c)
      (fun t => ⟨⟨⟩, c.surjective t⟩) (fun _ => (⊥ : V'.IdealSheafData))
      (fun _ _ => by rw [Scheme.IdealSheafData.comap_bot, Scheme.IdealSheafData.comap_bot])
    exact (huniq I fun _ => hI).trans
      (huniq ⊥ fun _ => Scheme.IdealSheafData.comap_bot _).symm
  have cover : ∀ {V V' : Scheme.{u}} (c : V' ⟶ V) [Flat c] [LocallyOfFinitePresentation c]
      [Surjective c], Presieve.IsSheafFor F (Presieve.singleton c) := by
    intro V V' c _ _ _
    exact ((isSheaf_iff_isSheaf_of_type _ _).1 hF).isSheafFor _
      (Precoverage.generate_mem_toGrothendieck c.singleton_mem_fppfPrecoverage)
  have nat : ∀ {V V' : Scheme.{u}} (c : V' ⟶ V) (x : F.obj (op V)),
      q.app (op V') (F.map c.op x) = c ≫ q.app (op V) x := fun c x =>
    NatTrans.naturality_apply q c.op x
  have key : ∀ {V : Scheme.{u}} (a : V ⟶ T),
      (∀ x x' : F.obj (op V), q.app (op V) x = a → q.app (op V) x' = a → x = x') ∧
        ((∃ x : F.obj (op V), q.app (op V) x = a) ↔ J ≤ a.ker) := by
    intro V a
    let c : pullback a g ⟶ V := pullback.fst a g
    let w : pullback a g ⟶ W := pullback.snd a g
    have hcw : c ≫ a = w ≫ g := pullback.condition
    have : Flat c := inferInstanceAs (Flat (pullback.fst a g))
    have : LocallyOfFinitePresentation c :=
      inferInstanceAs (LocallyOfFinitePresentation (pullback.fst a g))
    have : Surjective c := inferInstanceAs (Surjective (pullback.fst a g))
    have uniq : ∀ x x' : F.obj (op V), q.app (op V) x = a → q.app (op V) x' = a → x = x' := by
      intro x x' hx hx'
      refine (cover c).isSeparatedFor.ext fun _ f hf => ?_
      cases hf
      exact h₁ _ w _ _ ((nat c x).trans ((congrArg (c ≫ ·) hx).trans hcw))
        ((nat c x').trans ((congrArg (c ≫ ·) hx').trans hcw))
    have pull : J.comap (c ≫ a) = ι.ker.comap w := by
      rw [hcw, Scheme.IdealSheafData.comap_comp, hJ ⟨⟩]
    refine ⟨uniq, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      have hw : ι.ker ≤ w.ker := (factor ι w).1 ((h₂ _ w).1
        ⟨F.map c.op x, (nat c x).trans ((congrArg (c ≫ ·) hx).trans hcw)⟩)
      rw [ker_le] at hw ⊢
      refine reflect c _ ?_
      rw [← Scheme.IdealSheafData.comap_comp, pull, hw]
    · intro h
      rw [ker_le] at h
      have hw : ι.ker ≤ w.ker := by
        rw [ker_le, ← pull, Scheme.IdealSheafData.comap_comp, h,
          Scheme.IdealSheafData.comap_bot]
      obtain ⟨y, hy⟩ := (h₂ _ w).2 ((factor ι w).2 hw)
      have hy' : q.app (op (pullback a g)) y = c ≫ a := hy.trans hcw.symm
      obtain ⟨x, hx, -⟩ := Presieve.isSheafFor_singleton.1 (cover c) y (fun p₁ p₂ hp => by
        refine h₁ _ (p₁ ≫ w) _ _ ?_ ?_
        · rw [nat, hy', Category.assoc, hcw]
        · rw [nat, hy', ← Category.assoc, ← hp, Category.assoc, hcw, Category.assoc])
      refine ⟨x, ?_⟩
      have : c ≫ q.app (op V) x = c ≫ a := by rw [← nat, hx, hy']
      have : Epi c := Flat.epi_of_flat_of_surjective c
      exact (cancel_epi c).1 ‹c ≫ q.app (op V) x = c ≫ a›
  have fac : ∀ (V : Scheme.{u}) (x : F.obj (op V)), J.subschemeι.ker ≤
      (q.app (op V) x : V ⟶ T).ker := fun V x => by
    rw [J.ker_subschemeι]
    exact (key _).2.1 ⟨x, rfl⟩
  let α : F ⟶ yoneda.obj J.subscheme :=
    { app := fun V => TypeCat.ofHom fun x =>
        IsClosedImmersion.lift J.subschemeι (q.app V x) (fac V.unop x)
      naturality := fun V V' c => by
        ext x
        change IsClosedImmersion.lift J.subschemeι (q.app V' (F.map c x)) _ =
          c.unop ≫ IsClosedImmersion.lift J.subschemeι (q.app V x) _
        rw [← cancel_mono J.subschemeι, Category.assoc, IsClosedImmersion.lift_fac,
          IsClosedImmersion.lift_fac]
        exact nat c.unop x }
  have hα : α ≫ yoneda.map J.subschemeι = q := by
    ext V x
    exact IsClosedImmersion.lift_fac _ _ _
  have : IsIso α := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro V
    rw [isIso_iff_bijective]
    constructor
    · intro x x' h
      have h' : q.app V x = q.app V x' := by
        have := congrArg (· ≫ J.subschemeι) h
        change IsClosedImmersion.lift J.subschemeι (q.app V x) _ ≫ J.subschemeι =
          IsClosedImmersion.lift J.subschemeι (q.app V x') _ ≫ J.subschemeι at this
        rwa [IsClosedImmersion.lift_fac, IsClosedImmersion.lift_fac] at this
      exact (key _).1 x x' rfl h'.symm
    · intro b
      let b' : V.unop ⟶ J.subscheme := b
      obtain ⟨x, hx⟩ := (key (b' ≫ J.subschemeι)).2.2 (by
        have h := Scheme.Hom.le_ker_comp b' J.subschemeι
        rwa [J.ker_subschemeι] at h)
      refine ⟨x, ?_⟩
      change IsClosedImmersion.lift J.subschemeι (q.app V x) _ = b'
      rw [← cancel_mono J.subschemeι, IsClosedImmersion.lift_fac]
      exact hx
  refine ⟨J.subscheme, J.subschemeι, inferInstance, (asIso α).symm, ?_⟩
  rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, hα]

/-- Representable closed immersions of stacks descend along a base change which is flat
surjective and locally of finite presentation on objects. -/
@[blueprint "closed_immersion_stack_hom_descent"]
theorem isClosedImmersion_of_isTwoCartesian_of_locallyLiftable
    {X A Y B : StackInGroupoids.{u}} {k : StackInGroupoids.Hom X A}
    {j : StackInGroupoids.Hom X Y} {f : StackInGroupoids.Hom A B} {t : StackInGroupoids.Hom Y B}
    (hsq : IsTwoCartesian k j f t)
    (ht : ∀ (T : Scheme.{u}) (b : B.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
        ∃ y : Y.toSchPseudofunctor.obj ⟨op W⟩,
          Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅
            (((StackInGroupoids.toSchPseudofunctor B).map
              (Quiver.Hom.toLoc (Quiver.Hom.op g))).toFunctor.obj b)))
    (hj : IsClosedImmersion j) : IsClosedImmersion f := by
  have hjp : IsProperStack j := by
    refine (IsProperStack.iff_representable _).2 ⟨hj.1, hj.2.1, fun T y => ?_⟩
    obtain ⟨R, hR⟩ := hj.2.2 T y
    have h := isProperHom_comp_closedImmersion R.toBase (𝟙 _) R.isAlgebraicSpace
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T).property hR (isProperHom_id T)
    rw [Category.comp_id] at h
    exact ⟨R, h⟩
  have hf := (IsProperStack.iff_representable _).1
    (isProperStack_of_isTwoCartesian_of_locallyLiftable hsq ht hjp)
  refine ⟨hf.1, hf.2.1, fun T s => ?_⟩
  obtain ⟨R, -⟩ := hf.2.2 T s
  refine ⟨R, ?_⟩
  obtain ⟨W, g, hflat, hlfp, hsurj, y, ⟨α⟩⟩ := exists_lift_of_locallyLiftable ht T s
  have := hflat
  have := hlfp
  have := hsurj
  obtain ⟨Φ, hΦ⟩ := exists_isTwoCartesian_baseChange hsq g s y α
  obtain ⟨R', hR'⟩ := hj.2.2 W y
  have hpb := hR'.1.isPullback (𝟙 (yoneda.obj W))
  have hι : AlgebraicGeometry.IsClosedImmersion (hR'.1.snd (𝟙 (yoneda.obj W))) := hR'.2 _ _ _ hpb
  have : IsIso (hR'.1.fst (𝟙 (yoneda.obj W))) := hpb.isIso_fst_of_isIso
  have hR'base : R'.toBase =
      inv (hR'.1.fst (𝟙 (yoneda.obj W))) ≫ yoneda.map (hR'.1.snd (𝟙 (yoneda.obj W))) := by
    rw [IsIso.eq_inv_comp, hpb.w, Category.comp_id]
  have : Mono R'.toBase := by
    rw [hR'base]
    infer_instance
  have inj' : ∀ (V : Scheme.{u}) (x x' : R'.space.obj (op V)),
      R'.toBase.app (op V) x = R'.toBase.app (op V) x' → x = x' := fun V x x' h =>
    (mono_iff_injective (R'.toBase.app (op V))).1 inferInstance h
  obtain ⟨θ, hθ⟩ := hΦ.exists_lift_isEquivalence
  have := (twoFibreProductStack f s).isGroupoid
  have := (twoFibreProductStack j y).isGroupoid
  let q := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s
  let M : ∀ V : Scheme.{u}, _ := fun V =>
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q (schemeStackMap g) Φ
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j y) θ).app ⟨op V⟩).toFunctor
  have hM : ∀ V : Scheme.{u}, (M V).IsEquivalence := fun V => hθ (op V)
  -- objects of the base change of `f` over `a ≫ g` come from objects of that of `j` over `a`
  have lift : ∀ (V : Scheme.{u}) (a : V ⟶ W)
      (z : (twoFibreProductStack f s).toSchPseudofunctor.obj ⟨op V⟩),
      (pt ((q.app ⟨op V⟩).toFunctor.obj z) : V ⟶ T) = a ≫ g →
      ∃ w : (twoFibreProductStack j y).toSchPseudofunctor.obj ⟨op V⟩,
        (pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j y).app ⟨op V⟩).toFunctor.obj w) :
          V ⟶ W) = a ∧ Nonempty ((Φ.app ⟨op V⟩).toFunctor.obj w ≅ z) := by
    intro V a z hz
    let a' : (schemeStack W).toSchPseudofunctor.obj ⟨op V⟩ :=
      (Pseudofunctor.ofPresheaf.objEquiv (op V)).symm a
    have e : (q.app ⟨op V⟩).toFunctor.obj z =
        ((schemeStackMap g).app ⟨op V⟩).toFunctor.obj a' :=
      (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective hz
    let target : CategoricalPullback (q.app ⟨op V⟩).toFunctor
        ((schemeStackMap g).app ⟨op V⟩).toFunctor := ⟨z, a', eqToIso e⟩
    have := hM V
    let w := (M V).objPreimage target
    let m : (M V).obj w ≅ target := (M V).objObjPreimageIso target
    refine ⟨w, ?_, ⟨(CategoricalPullback.π₁ _ _).mapIso m⟩⟩
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj W) m.hom.snd
  have point : ∀ (V : Scheme.{u})
      (w : (twoFibreProductStack j y).toSchPseudofunctor.obj ⟨op V⟩),
      ∃ x' : R'.space.obj (op V),
        Nonempty ((R'.equiv (op V)).obj
          (show ULift.{u + 1} (Discrete (R'.space.obj (op V))) from ⟨⟨x'⟩⟩) ≅ w) ∧
        R'.toBase.app (op V) x' =
          pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j y).app ⟨op V⟩).toFunctor.obj w) := by
    intro V w
    have := R'.isEquivalence (op V)
    let m := (R'.equiv (op V)).objObjPreimageIso w
    exact ⟨((R'.equiv (op V)).objPreimage w).down.as, ⟨m⟩,
      Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj W) m.hom.snd⟩
  have over : ∀ (V : Scheme.{u}) (a : V ⟶ W),
      (∃ x : R.space.obj (op V), R.toBase.app (op V) x = a ≫ g) ↔
        ∃ x' : R'.space.obj (op V), R'.toBase.app (op V) x' = a := by
    intro V a
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨w, hw, -⟩ := lift V a _ hx
      obtain ⟨x', -, hx'⟩ := point V w
      exact ⟨x', hx'.trans hw⟩
    · rintro ⟨x', hx'⟩
      let w := (R'.equiv (op V)).obj
        (show ULift.{u + 1} (Discrete (R'.space.obj (op V))) from ⟨⟨x'⟩⟩)
      let z := (Φ.app ⟨op V⟩).toFunctor.obj w
      have := R.isEquivalence (op V)
      let m := (R.equiv (op V)).objObjPreimageIso z
      refine ⟨((R.equiv (op V)).objPreimage z).down.as, ?_⟩
      refine (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) m.hom.snd).trans ?_
      refine (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T)
        ((θ.hom.as.app ⟨op V⟩).toNatTrans.app w)).trans ?_
      exact congrArg (· ≫ g) hx'
  have inj : ∀ (V : Scheme.{u}) (a : V ⟶ W) (x₁ x₂ : R.space.obj (op V)),
      R.toBase.app (op V) x₁ = a ≫ g → R.toBase.app (op V) x₂ = a ≫ g → x₁ = x₂ := by
    intro V a x₁ x₂ h₁ h₂
    obtain ⟨w₁, hw₁, ⟨m₁⟩⟩ := lift V a _ h₁
    obtain ⟨w₂, hw₂, ⟨m₂⟩⟩ := lift V a _ h₂
    obtain ⟨y₁, ⟨n₁⟩, hy₁⟩ := point V w₁
    obtain ⟨y₂, ⟨n₂⟩, hy₂⟩ := point V w₂
    have hy : y₁ = y₂ := inj' V _ _ ((hy₁.trans hw₁).trans (hy₂.trans hw₂).symm)
    subst hy
    exact eq_of_equiv_iso R V x₁ x₂
      (m₁.symm ≪≫ (Φ.app ⟨op V⟩).toFunctor.mapIso (n₁.symm ≪≫ n₂) ≪≫ m₂)
  have closed : ∀ (V : Scheme.{u}) (a : V ⟶ W),
      (∃ x : R.space.obj (op V), R.toBase.app (op V) x = a ≫ g) ↔
        ∃ b : V ⟶ hR'.1.pullback (𝟙 (yoneda.obj W)), b ≫ hR'.1.snd (𝟙 (yoneda.obj W)) = a := by
    intro V a
    rw [over]
    constructor
    · rintro ⟨x', hx'⟩
      refine ⟨(inv (hR'.1.fst (𝟙 (yoneda.obj W)))).app (op V) x', ?_⟩
      have h := congrArg (fun m => m.app (op V) x') hR'base
      exact h.symm.trans hx'
    · rintro ⟨b, rfl⟩
      refine ⟨(hR'.1.fst (𝟙 (yoneda.obj W))).app (op V) b, ?_⟩
      exact congrArg (fun m => m.app (op V) b) hpb.w
  obtain ⟨Z', ι', hι', e, he⟩ := exists_isClosedImmersion_of_local g R.space
    R.isAlgebraicSpace.isSheaf R.toBase (hR'.1.snd (𝟙 (yoneda.obj W))) inj closed
  have h : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (yoneda.map ι') :=
    MorphismProperty.relative_map (F := yoneda) hι'
  have he' : R.toBase = e.inv ≫ yoneda.map ι' := by rw [← he, Iso.inv_hom_id_assoc]
  rw [he']
  exact (MorphismProperty.cancel_left_of_respectsIso _ e.inv _).2 h

end HodgeAtoms.Stack
