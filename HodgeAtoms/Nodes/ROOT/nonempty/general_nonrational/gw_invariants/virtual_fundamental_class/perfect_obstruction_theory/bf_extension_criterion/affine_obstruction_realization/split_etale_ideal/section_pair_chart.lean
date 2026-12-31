module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "Chart" T:max A:max => ((schemeEtaleComparisonFunctor T).obj A).object

/-- A section pair of a morphism of scheme stacks is determined by its map of
algebraic spaces: the two-cell is unique because the stacks are discrete. -/
theorem schemeSectionPair_ext {T T' : Scheme.{u}} (f : T ⟶ T')
    (V : AlgebraicSpaceEtaleObject (schemeStack T').toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor)
    (p q : (sectionPairPresheaf (schemeStackMap f) V (SchemeDM T') (SchemeDM T)).obj (op W))
    (h : p.1 = q.1) : p = q := by
  have hsubT' : ∀ (C : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (M N : (schemeStack T').toSchPseudofunctor.obj C), Subsingleton (M ⟶ N) :=
    fun _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  obtain ⟨φ, ε⟩ := p
  obtain ⟨ψ, δ⟩ := q
  change φ = ψ at h
  subst ψ
  have hεδ : ε = δ := by
    apply Iso.ext
    ext C x
    exact (hsubT' C _ _).elim _ _
  rw [hεδ]

/-- A cartesian square of étale charts over a morphism of schemes `f` gives a
section pair, and any section pair over that square is universal: restricting it
identifies morphisms into the source chart with section pairs with target the
target chart. -/
theorem schemeChart_sectionPair_universal {T T' : Scheme.{u}} (f : T ⟶ T')
    (A : T'.Etale) (B : T.Etale) (c : B.left ⟶ A.left)
    (h : IsPullback c B.hom A.hom f) :
    (∃ s : (sectionPairPresheaf (schemeStackMap f) (Chart T' A) (SchemeDM T')
        (SchemeDM T)).obj (op (Chart T B)), s.1 = AlgSpace.ofScheme.map c) ∧
    ∀ s : (sectionPairPresheaf (schemeStackMap f) (Chart T' A) (SchemeDM T')
        (SchemeDM T)).obj (op (Chart T B)), s.1 = AlgSpace.ofScheme.map c →
      ∀ W : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor,
        Function.Bijective (fun a : W ⟶ Chart T B =>
          (sectionPairPresheaf (schemeStackMap f) (Chart T' A) (SchemeDM T')
            (SchemeDM T)).map a.op s) := by
  have hcomp : (schemeStackMap c).vcomp (schemeStackMap A.hom) =
      (schemeStackMap B.hom).vcomp (schemeStackMap f) := by
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, h.w]
  refine ⟨⟨⟨AlgSpace.ofScheme.map c, eqToIso hcomp⟩, rfl⟩, fun s hs1 W => ?_⟩
  have hsubT : ∀ (C : Scheme.{u}ᵒᵖ) (M N : (schemeStack T).toSchPseudofunctor.obj ⟨C⟩),
      Subsingleton (M ⟶ N) := fun C M N => inferInstanceAs
    (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  -- the point of `T` under a point of the chart `W`
  let π : W.V.obj ⟶ yoneda.obj T := homOfStrongTrans W.v
  have hpt : ∀ (a : W ⟶ Chart T B) (Z : Scheme.{u}ᵒᵖ) (x : W.V.obj.obj Z),
      π.app Z x =
        (show Z.unop ⟶ B.left from (EtaleSiteHom.φ a).hom.app Z x) ≫ B.hom := by
    intro a Z x
    have h1 : π.app Z x = pt (yoneda.obj T) ((W.v.app ⟨Z⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (W.V.obj.obj Z)) from ⟨⟨x⟩⟩)) :=
      homOfStrongTrans_app W.v Z x
    rw [h1]
    exact hom_eq (yoneda.obj T) (a.α Z x).hom
  have hfst := fun a : W ⟶ Chart T B =>
    sectionPairPresheaf_map_fst (schemeStackMap f) (SchemeDM T') (SchemeDM T)
      (Chart T' A) a s
  have hs : ∀ (Z : Scheme.{u}ᵒᵖ) (y : (Chart T B).V.obj.obj Z),
      (show Z.unop ⟶ A.left from s.1.hom.app Z y) =
        (show Z.unop ⟶ B.left from y) ≫ c := by
    intro Z y
    refine (congrArg (fun m : (Chart T B).V ⟶ (Chart T' A).V => m.hom.app Z y) hs1).trans ?_
    change (AlgSpace.ofScheme.map c).hom.app Z y = _
    rw [AlgSpace.ofScheme_map_hom]
    rfl
  constructor
  · intro a b hab
    have h1 := (hfst a).symm.trans ((congrArg (fun p => p.1) hab).trans (hfst b))
    have hφ : EtaleSiteHom.φ a = EtaleSiteHom.φ b := by
      apply ObjectProperty.hom_ext
      ext Z x
      refine h.hom_ext (W := Z.unop)
        (k := (EtaleSiteHom.φ a).hom.app Z x) (l := (EtaleSiteHom.φ b).hom.app Z x)
        ?_ ((hpt a Z x).symm.trans (hpt b Z x))
      have h2 : s.1.hom.app Z ((EtaleSiteHom.φ a).hom.app Z x) =
          s.1.hom.app Z ((EtaleSiteHom.φ b).hom.app Z x) :=
        congrArg (fun m => m.hom.app Z x) h1
      exact (hs Z _).symm.trans (h2.trans (hs Z _))
    exact EtaleSiteHom.ext_α hφ (fun C x => by
      rcases a with ⟨φa, αa⟩
      rcases b with ⟨φb, αb⟩
      change φa = φb at hφ
      subst hφ
      exact heq_of_eq ((hsubT _ _ _).elim _ _))
  · intro τ
    have hsq : ∀ (Z : Scheme.{u}ᵒᵖ) (x : W.V.obj.obj Z),
        (show Z.unop ⟶ A.left from τ.1.hom.app Z x) ≫ A.hom = π.app Z x ≫ f := by
      intro Z x
      have h1 : π.app Z x = pt (yoneda.obj T) ((W.v.app ⟨Z⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W.V.obj.obj Z)) from ⟨⟨x⟩⟩)) :=
        homOfStrongTrans_app W.v Z x
      rw [h1]
      exact hom_eq (yoneda.obj T') (T := Z.unop)
        ((τ.2.hom.as.app ⟨Z⟩).toNatTrans.app
          (show ULift.{u + 1} (Discrete (W.V.obj.obj Z)) from ⟨⟨x⟩⟩))
    let φ₀ : W.V.obj ⟶ yoneda.obj B.left :=
      { app := fun Z => TypeCat.ofHom fun x =>
          h.lift (W := Z.unop) (τ.1.hom.app Z x) (π.app Z x) (hsq Z x)
        naturality := fun Z Z' g => by
          ext x
          change h.lift (τ.1.hom.app Z' (W.V.obj.map g x)) (π.app Z' (W.V.obj.map g x)) _ =
            g.unop ≫ h.lift (τ.1.hom.app Z x) (π.app Z x) _
          have h1 : τ.1.hom.app Z' (W.V.obj.map g x) =
              g.unop ≫ (show Z.unop ⟶ A.left from τ.1.hom.app Z x) :=
            NatTrans.naturality_apply τ.1.hom g x
          have h2 : π.app Z' (W.V.obj.map g x) = g.unop ≫ π.app Z x :=
            NatTrans.naturality_apply π g x
          apply h.hom_ext
          · refine (h.lift_fst _ _ _).trans (h1.trans ?_)
            exact ((Category.assoc _ _ _).trans
              (congrArg (g.unop ≫ ·) (h.lift_fst _ _ _))).symm
          · refine (h.lift_snd _ _ _).trans (h2.trans ?_)
            exact ((Category.assoc _ _ _).trans
              (congrArg (g.unop ≫ ·) (h.lift_snd _ _ _))).symm }
    let φ : W.V ⟶ (Chart T B).V := ⟨φ₀⟩
    have isoOf : ∀ {C : Scheme.{u}ᵒᵖ} {M N : (schemeStack T).toSchPseudofunctor.obj ⟨C⟩},
        pt (yoneda.obj T) M = pt (yoneda.obj T) N → (M ≅ N) :=
      fun e => ⟨homOfEq _ e, homOfEq _ e.symm, (hsubT _ _ _).elim _ _, (hsubT _ _ _).elim _ _⟩
    let a : W ⟶ Chart T B := EtaleSiteHom.ofComponents (U := W) (V := Chart T B) φ
      (fun C x => isoOf (by
        have h1 : π.app C x = pt (yoneda.obj T) ((W.v.app ⟨C⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W.V.obj.obj C)) from ⟨⟨x⟩⟩)) :=
          homOfStrongTrans_app W.v C x
        refine h1.symm.trans ?_
        exact (h.lift_snd (W := C.unop) (τ.1.hom.app C x) (π.app C x) (hsq C x)).symm))
      (fun _ _ => (hsubT _ _ _).elim _ _)
    refine ⟨a, schemeSectionPair_ext f _ _ _ _ ((hfst a).trans ?_)⟩
    apply ObjectProperty.hom_ext
    ext Z x
    change s.1.hom.app Z (φ.hom.app Z x) = τ.1.hom.app Z x
    exact (hs Z _).trans (h.lift_fst (W := Z.unop) (τ.1.hom.app Z x) (π.app Z x) (hsq Z x))

end HodgeAtoms.Stack
