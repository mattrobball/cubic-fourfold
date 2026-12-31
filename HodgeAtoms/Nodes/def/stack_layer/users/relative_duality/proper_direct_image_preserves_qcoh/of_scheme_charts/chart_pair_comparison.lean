module

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.chart_pairs
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.chart_fibers
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
  (hS : IsDeligneMumford S) (hX : IsDeligneMumford X)

/-- A section pair between spaces over a discrete stack is just a commutative square. -/
private theorem discretePair_lift {A B : AlgSpace.{u}} (g : A ⟶ B)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor)
    (Z : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor)
    (a : Z.V ⟶ W.V) :
    let P := sectionPairPresheaf (algebraicSpaceStackMap g) W
      (algebraicSpace_isDeligneMumford B) (algebraicSpace_isDeligneMumford A)
    (∀ q : P.obj (op Z), q.1 ≫ sliceMap W = sliceMap Z ≫ g) ∧
    (a ≫ sliceMap W = sliceMap Z ≫ g → ∃! q : P.obj (op Z), q.1 = a) := by
  intro P
  constructor
  · intro q
    apply ObjectProperty.hom_ext
    ext T x
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := B.obj) (X := T)
      ((q.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
  · intro ha
    have ht (T : Scheme.{u}ᵒᵖ) (x : Z.V.obj.obj T) :
        (sliceMap W).hom.app T (a.hom.app T x) = g.hom.app T ((sliceMap Z).hom.app T x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg InducedCategory.Hom.hom ha) T) x
    refine ⟨⟨a, Pseudofunctor.StrongTrans.isoMk (fun T => Cat.Hom.isoMk
      (NatIso.ofComponents (fun x => Pseudofunctor.ofPresheaf.isoMk (P := B.obj)
        (X := T.as) (ht T.as x.down.as)) (fun _ =>
          (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} B.obj T).subsingleton _ _ |>.elim _ _)))
      (by intro T T' k; ext; exact Subsingleton.elim _ _)⟩, rfl, ?_⟩
    rintro ⟨b, η⟩ hb
    change b = a at hb
    subst b
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext T x
    exact (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} B.obj T).subsingleton _ _ |>.elim _ _

/-- Reindex the section pairs of the induced map of spaces by the cartesian pair. -/
private theorem chartLiftAt
    (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U))
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor) :
    let E := sliceChartFunctor hX U
    let F := sliceChartFunctor hS V
    let P := sectionPairFunctor f hS hX
    let Q := sectionPairFunctor (algebraicSpaceStackMap s.1)
      (algebraicSpace_isDeligneMumford V.V) (algebraicSpace_isDeligneMumford U.V)
    ∃ q : (Q.obj W).obj ⟶ E.op ⋙ (Over.forget U).op ⋙ (P.obj (F.obj W).left).obj,
      ∀ Z (x : (Q.obj W).obj.obj (op Z)), (q.app (op Z) x).1 = x.1 ∧
        (P.map (F.obj W).hom).hom.app (op (E.obj Z).left) (q.app (op Z) x) =
          (P.obj V).obj.map (E.obj Z).hom.op s := by
  intro E F P Q
  let ρ : yoneda.obj U ⟶ (P.obj V).obj := yonedaEquiv.symm s
  let φ := fun W => (P.map (F.obj W).hom).hom
  let r := fun Z => ρ.app (op (E.obj Z).left) (E.obj Z).hom
  have lifts : ∀ Z (x : (Q.obj W).obj.obj (op Z)),
      ∃! y : (P.obj (F.obj W).left).obj.obj (op (E.obj Z).left),
        y.1 = x.1 ∧ (φ W).app (op (E.obj Z).left) y = r Z := by
    intro Z x
    exact sectionPair_uniqueLift f hS hX (F.obj W).hom (E.obj Z).left (r Z) x.1
      ((discretePair_lift s.1 W Z x.1).1 x)
  unfold ExistsUnique at lifts
  choose l hl hu using lifts
  refine ⟨{ app := fun Z => ↾fun x => l Z.unop x
            naturality := ?_ }, hl⟩
  intro Z Z' k
  refine ConcreteCategory.hom_ext (CC := fun X => X) _ _ (fun x => ?_)
  let a := E.map k.unop
  refine (hu Z'.unop ((Q.obj W).obj.map k x)
    ((P.obj (F.obj W).left).obj.map a.left.op (l Z.unop x)) ?_).symm
  refine ⟨congrArg (fun b => EtaleSiteHom.φ a.left ≫ b) (hl Z.unop x).1, ?_⟩
  have hh := ConcreteCategory.congr_hom (CC := fun X => X)
    ((φ W).naturality a.left.op) (l Z.unop x)
  have hr := ConcreteCategory.congr_hom (CC := fun X => X)
    (ρ.naturality a.left.op) (E.obj Z.unop).hom
  exact hh.trans ((congrArg ((P.obj V).obj.map a.left.op) (hl Z.unop x).2).trans
    (hr.symm.trans (congrArg (ρ.app (op (E.obj Z'.unop).left)) (Over.w a))))

/-- Reindex the section pairs of the induced map of spaces by the cartesian pair. -/
private theorem chartNaturalLifts
    (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U))
    :
    let E := sliceChartFunctor hX U
    let F := sliceChartFunctor hS V
    let P := sectionPairFunctor f hS hX
    let Q := sectionPairFunctor (algebraicSpaceStackMap s.1)
      (algebraicSpace_isDeligneMumford V.V) (algebraicSpace_isDeligneMumford U.V)
    ∃ q : ∀ W, (Q.obj W).obj ⟶ E.op ⋙ (Over.forget U).op ⋙ (P.obj (F.obj W).left).obj,
      (∀ W Z (x : (Q.obj W).obj.obj (op Z)), ((q W).app (op Z) x).1 = x.1) ∧
      (∀ {W W'} (k : W ⟶ W'), (Q.map k).hom ≫ q W' =
        q W ≫ Functor.whiskerLeft E.op (Functor.whiskerLeft (Over.forget U).op
          (P.map (F.map k).left).hom)) ∧
      ∀ W Z (x : (Q.obj W).obj.obj (op Z)),
        (P.map (F.obj W).hom).hom.app (op (E.obj Z).left) ((q W).app (op Z) x) =
          (P.obj V).obj.map (E.obj Z).hom.op s := by
  intro E F P Q
  choose q hl using fun W => chartLiftAt f hS hX V U s W
  let φ := fun W => (P.map (F.obj W).hom).hom
  refine ⟨q, fun W Z x => (hl W Z x).1, ?_, fun W Z x => (hl W Z x).2⟩
  intro W W' k
  refine NatTrans.ext (funext fun Z => ?_)
  refine ConcreteCategory.hom_ext (CC := fun X => X) _ _ (fun x => ?_)
  let y := (Q.map k).hom.app Z x
  let z := (q W).app Z x
  let a := (F.map k).left
  have h : (P.map a).hom ≫ φ W' = φ W :=
    congrArg InducedCategory.Hom.hom ((P.map_comp a (F.obj W').hom).symm.trans
      (congrArg P.map (Over.w (F.map k))))
  have he := sectionPair_uniqueLift f hS hX (F.obj W').hom (E.obj Z.unop).left
    ((P.obj V).obj.map (E.obj Z.unop).hom.op s) y.1
    ((discretePair_lift s.1 W' Z.unop y.1).1 y)
  exact he.unique (hl W' Z.unop y)
    ⟨congrArg (fun b => b ≫ EtaleSiteHom.φ a) (hl W Z.unop x).1,
      (ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app h (op (E.obj Z.unop).left)) z).trans (hl W Z.unop x).2⟩

/-- Reindex the section pairs of the induced map of spaces by the cartesian pair. -/
theorem chartPairComparison
    (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U))
    (hcart : ∀ Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      Function.Bijective (fun a : Z ⟶ U => (sectionPairPresheaf f V hS hX).map a.op s)) :
    let E := sliceChartFunctor hX U
    let F := sliceChartFunctor hS V
    let P := sectionPairFunctor f hS hX
    let Q := sectionPairFunctor (algebraicSpaceStackMap s.1)
      (algebraicSpace_isDeligneMumford V.V) (algebraicSpace_isDeligneMumford U.V)
    ∃ q : ∀ W, (Q.obj W).obj ⟶ E.op ⋙ (Over.forget U).op ⋙ (P.obj (F.obj W).left).obj,
      (∀ W Z (x : (Q.obj W).obj.obj (op Z)), ((q W).app (op Z) x).1 = x.1) ∧
      (∀ {W W'} (k : W ⟶ W'), (Q.map k).hom ≫ q W' =
        q W ≫ Functor.whiskerLeft E.op (Functor.whiskerLeft (Over.forget U).op
          (P.map (F.map k).left).hom)) ∧
      ∀ W (H : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1)),
        Function.Bijective (fun t : (P.obj (F.obj W).left).obj ⟶ H =>
          q W ≫ Functor.whiskerLeft E.op (Functor.whiskerLeft (Over.forget U).op t)) := by
  intro E F P Q
  let ρ : yoneda.obj U ⟶ (P.obj V).obj := yonedaEquiv.symm s
  have : IsIso ρ := by
    have : ∀ Z, IsIso (ρ.app Z) := fun Z =>
      (CategoryTheory.isIso_iff_bijective _).2 (hcart Z.unop)
    exact NatIso.isIso_of_isIso_app ρ
  let φ := fun W => (P.map (F.obj W).hom).hom
  obtain ⟨q, hq, hn, hr⟩ := chartNaturalLifts f hS hX V U s
  refine ⟨q, hq, hn, ?_⟩
  · intro W H
    obtain ⟨η, ε, -⟩ := sliceSiteInverse hX U
    have : E.IsEquivalence := Functor.IsEquivalence.mk' (sliceForgetFunctor hX U) η.symm ε
    refine chartFiberHom_bijective E ρ (φ W) (q W) (hr W) ?_
    intro Z y hy
    have ha : y.1 ≫ sliceMap W = sliceMap Z ≫ s.1 := congrArg Sigma.fst hy
    obtain ⟨x, hx, huniq⟩ := (discretePair_lift s.1 W Z y.1).2 ha
    have h := sectionPair_uniqueLift f hS hX (F.obj W).hom (E.obj Z).left
      ((P.obj V).obj.map (E.obj Z).hom.op s) y.1 ha
    refine ⟨x, h.unique ⟨(hq W Z x).trans hx, hr W Z x⟩ ⟨rfl, hy⟩, ?_⟩
    intro x' hx'
    exact huniq x' ((hq W Z x').symm.trans (congrArg Sigma.fst hx'))

end HodgeAtoms.Stack
