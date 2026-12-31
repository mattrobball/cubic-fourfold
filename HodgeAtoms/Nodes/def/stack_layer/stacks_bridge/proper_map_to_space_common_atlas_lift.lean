module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentedTwoFibreProduct
public import StacksFrontier.AlgebraicGeometry.Stacks.ProperAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactPointRepresentative
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothAlgebraicStackBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_representable
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_smooth_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import StacksFrontier.AlgebraicGeometry.Stacks.InnerSquareOfOuterTwoFibreProduct
import StacksFrontier.AlgebraicGeometry.Stacks.SurjectiveBaseChange
import StacksFrontier.CategoryTheory.TwoYoneda.Basic
import StacksFrontier.CategoryTheory.TwoYoneda.RepresentedPoint
import StacksFrontier.AlgebraicGeometry.Stacks.SchemePullbackTwoFibreProduct
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- The lift `e` of the atlas composite and the projection to `A.U` into
`(X ×_M h_U) ×_X h_{A.U}` is an equivalence on every fibre: a fibre presents a pair
`(a, b)` agreed in `M` (by the pullback `hpb`, through `hptα` and `hptβ`), a scheme map
`w` into `W`, and the object `x₀` at `w` maps isomorphically to it. -/
theorem ca_lift_isFiberwiseEquiv {S : Scheme.{u}} (X : StackOver S)
    (M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S))
    (pL : X.X.toSchPseudofunctor ⟶ (StackOver.ofAlgSpace M).X.toSchPseudofunctor)
    (A : SmoothAtlas X.X.toSchPseudofunctor) {Uobj W : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack Uobj) (StackOver.ofAlgSpace M).X)
    (projA : W ⟶ A.U) (r : W ⟶ Uobj)
    {α : yoneda.obj A.U ⟶ M.left.obj} {β : yoneda.obj Uobj ⟶ M.left.obj}
    (hpb : IsPullback (yoneda.map projA) (yoneda.map r) α β)
    (hptα : ∀ {T' : Scheme.{u}} (a : T' ⟶ A.U),
      pt M.left.obj (((A.map ≫ pL).app (.mk (op T'))).toFunctor.obj
        (show (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')) from ⟨⟨a⟩⟩)) =
        α.app (op T') a)
    (hptβ : ∀ {T' : Scheme.{u}} (b : T' ⟶ Uobj),
      pt M.left.obj ((t.app (.mk (op T'))).toFunctor.obj
        (show (schemeStack Uobj).toSchPseudofunctor.obj (.mk (op T')) from ⟨⟨b⟩⟩)) =
        β.app (op T') b)
    (Acomp : (schemeStack W).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
    (hAcomp : Acomp = (HodgeAtoms.schemeStackMap projA :
      (schemeStack W).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor) ≫ A.map)
    (θ : Acomp ≫ pL ≅
      (HodgeAtoms.schemeStackMap r :
        (schemeStack W).toSchPseudofunctor ⟶ (schemeStack Uobj).toSchPseudofunctor) ≫ t) :
    ∀ T' : Scheme.{u},
      ((twoFibreProductLift.{u, u + 1}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL t) A.map
        (twoFibreProductLift.{u, u + 1} pL t Acomp (HodgeAtoms.schemeStackMap r) θ)
        (HodgeAtoms.schemeStackMap projA)
        (twoFibreProductLift_fstIso pL t Acomp (HodgeAtoms.schemeStackMap r) θ ≪≫
          eqToIso hAcomp)).app (.mk (op T'))).toFunctor.IsEquivalence := by
  intro T'
  let π₁ : StackInGroupoids.Hom (twoFibreProductStack pL t) X.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL t
  let L := twoFibreProductLift.{u, u + 1} pL t Acomp (HodgeAtoms.schemeStackMap r) θ
  let pr1 : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap projA
  let θ'' : L ≫ π₁ ≅ pr1 ≫ A.map :=
    twoFibreProductLift_fstIso pL t Acomp (HodgeAtoms.schemeStackMap r) θ ≪≫ eqToIso hAcomp
  let e : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack π₁ A.map) :=
    twoFibreProductLift.{u, u + 1} π₁ A.map L pr1 θ''
  have he : StackInGroupoids.Hom.IsFiberwiseEquiv e := by
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mpr fun T' => ?_
    let F := (e.app ⟨Opposite.op T'⟩).toFunctor
    have hobj : ∀ {V T2 : Scheme.{u}}
        {Mo No : (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op T2⟩}, (Mo ⟶ No) → Mo = No := by
      intro V T2 Mo No φ
      rcases Mo with ⟨⟨m⟩⟩
      rcases No with ⟨⟨n⟩⟩
      have h : m = n := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom φ
      subst h
      rfl
    have hsubS : ∀ {V T2 : Scheme.{u}}
        {Mo No : (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op T2⟩}
        (φ ψ : Mo ⟶ No), φ = ψ := by
      intro V T2 Mo No φ ψ
      exact Subsingleton.elim (α := Mo.down ⟶ No.down) φ ψ
    have hsubZ : ∀ {T2 : Scheme.{u}}
        {Mo No : (StackOver.ofAlgSpace M).X.toSchPseudofunctor.obj (.mk (op T2))}
        (φ ψ : Mo ⟶ No), φ = ψ := by
      intro T2 Mo No φ ψ
      exact Subsingleton.elim (α := Mo.down ⟶ No.down) φ ψ
    have hsubF : ∀ (a b : (schemeStack W).toSchPseudofunctor.obj ⟨Opposite.op T'⟩)
        (m m' : F.obj a ⟶ F.obj b), m = m' := by
      intro a b m m'
      have hs : m.snd = m'.snd := hsubS _ _
      have hfs : m.fst.snd = m'.fst.snd := hsubS _ _
      have hff : m.fst.fst = m'.fst.fst := by
        have w := m.w
        have w' := m'.w
        rw [hs] at w
        exact ((F.obj b).iso.cancel_iso_hom_right _ _).1 (w.trans w'.symm)
      exact Limits.CategoricalPullback.hom_ext (Limits.CategoricalPullback.hom_ext hff hfs) hs
    have hfaith : F.Faithful := ⟨fun {a b} m m' _ => hsubS m m'⟩
    have hfull : F.Full := ⟨fun {a b} m => by
      have h1 : (ULift.down a).as ≫ projA = (ULift.down b).as ≫ projA :=
        congrArg (fun z => (ULift.down z).as) (hobj m.snd)
      have h2 : (ULift.down a).as ≫ r = (ULift.down b).as ≫ r :=
        congrArg (fun z => (ULift.down z).as) (hobj m.fst.snd)
      have hab : a = b := by
        rcases a with ⟨⟨a⟩⟩
        rcases b with ⟨⟨b⟩⟩
        have h : a = b :=
          Types.ext_of_isPullback (hpb.map ((evaluation _ _).obj (op T'))) h1 h2
        subst h
        rfl
      subst hab
      exact ⟨𝟙 a, hsubF _ _ _ _⟩⟩
    have hess : F.EssSurj := ⟨fun z => by
      obtain ⟨y, aobj, j⟩ := z
      obtain ⟨x, yU, i1⟩ := y
      obtain ⟨⟨b⟩⟩ := yU
      obtain ⟨⟨a⟩⟩ := aobj
      have h1pt : pt M.left.obj ((pL.app (.mk (op T'))).toFunctor.obj x) =
          pt M.left.obj ((t.app (.mk (op T'))).toFunctor.obj
            (show (schemeStack Uobj).toSchPseudofunctor.obj (.mk (op T')) from ⟨⟨b⟩⟩)) :=
        CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom i1.hom
      have h2pt : pt M.left.obj ((pL.app (.mk (op T'))).toFunctor.obj x) =
          pt M.left.obj (((A.map ≫ pL).app (.mk (op T'))).toFunctor.obj
            (show (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')) from ⟨⟨a⟩⟩)) :=
        CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom
          ((pL.app (.mk (op T'))).toFunctor.map j.hom)
      have heq : α.app (op T') a = β.app (op T') b :=
        (hptα a).symm.trans (h2pt.symm.trans (h1pt.trans (hptβ b)))
      obtain ⟨w, hw1, hw2⟩ :=
        Types.exists_of_isPullback (hpb.map ((evaluation _ _).obj (op T'))) a b heq
      change w ≫ projA = a at hw1
      change w ≫ r = b at hw2
      have hwa : (show (schemeStack A.U).toSchPseudofunctor.obj ⟨Opposite.op T'⟩ from
          ⟨⟨w ≫ projA⟩⟩) = ⟨⟨a⟩⟩ :=
        congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (T' ⟶ A.U)))) hw1
      have hwt : (show (schemeStack Uobj).toSchPseudofunctor.obj ⟨Opposite.op T'⟩ from
          ⟨⟨w ≫ r⟩⟩) = ⟨⟨b⟩⟩ :=
        congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (T' ⟶ Uobj)))) hw2
      let x₀ : (schemeStack W).toSchPseudofunctor.obj ⟨Opposite.op T'⟩ := ⟨⟨w⟩⟩
      let e₁ := (F.obj x₀).iso ≪≫ (A.map.app ⟨Opposite.op T'⟩).toFunctor.mapIso (eqToIso hwa) ≪≫ j.symm
      refine ⟨x₀, ⟨Limits.CategoricalPullback.mkIso
        (Limits.CategoricalPullback.mkIso e₁ (eqToIso hwt) (hsubZ _ _)) (eqToIso hwa) ?_⟩⟩
      show e₁.hom ≫ j.hom = _
      simp only [e₁, Iso.trans_hom, Iso.symm_hom, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
      rfl⟩
    exact { faithful := hfaith, full := hfull, essSurj := hess }
  exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mp he T'

/-- The lift of the atlas composite and a projection to a test scheme into the 2-fibre
product over an algebraic space `M`, from the scheme fibre product `W = A.U ×_M Uobj`, is
representable by algebraic spaces with every property the atlas map has: it is, up to an
equivalence on every fibre, the first projection of `(X ×_M h_U) ×_X h_{A.U}`. -/
@[blueprint "def.stack_layer.stacks_bridge.proper_map_to_space_common_atlas_lift"]
theorem ca_lift_isRepresentableWith {S : Scheme.{u}} (X : StackOver S)
    (M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S))
    (p : StackOver.Hom X (StackOver.ofAlgSpace M))
    (pL : X.X.toSchPseudofunctor ⟶ (StackOver.ofAlgSpace M).X.toSchPseudofunctor)
    (_hpL : pL = p.left)
    (A : SmoothAtlas X.X.toSchPseudofunctor) {Uobj W : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack Uobj) (StackOver.ofAlgSpace M).X)
    (projA : W ⟶ A.U) (r : W ⟶ Uobj)
    {α : yoneda.obj A.U ⟶ M.left.obj} {β : yoneda.obj Uobj ⟶ M.left.obj}
    (hpb : IsPullback (yoneda.map projA) (yoneda.map r) α β)
    (hptα : ∀ {T' : Scheme.{u}} (a : T' ⟶ A.U),
      pt M.left.obj (((A.map ≫ pL).app (.mk (op T'))).toFunctor.obj
        (show (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')) from ⟨⟨a⟩⟩)) =
        α.app (op T') a)
    (hptβ : ∀ {T' : Scheme.{u}} (b : T' ⟶ Uobj),
      pt M.left.obj ((t.app (.mk (op T'))).toFunctor.obj
        (show (schemeStack Uobj).toSchPseudofunctor.obj (.mk (op T')) from ⟨⟨b⟩⟩)) =
        β.app (op T') b)
    (Acomp : (schemeStack W).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
    (hAcomp : Acomp = (HodgeAtoms.schemeStackMap projA :
      (schemeStack W).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor) ≫ A.map)
    (θ : Acomp ≫ pL ≅
      (HodgeAtoms.schemeStackMap r :
        (schemeStack W).toSchPseudofunctor ⟶ (schemeStack Uobj).toSchPseudofunctor) ≫ t)
    {P : BaseHomProperty.{u}} (hP : IsRepresentableWith P A.map) :
    IsRepresentableWith P (twoFibreProductLift.{u, u + 1} pL t Acomp
      (HodgeAtoms.schemeStackMap r) θ) := by
  let π₁ : StackInGroupoids.Hom (twoFibreProductStack pL t) X.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL t
  let L := twoFibreProductLift.{u, u + 1} pL t Acomp (HodgeAtoms.schemeStackMap r) θ
  let pr1 : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap projA
  let θ'' : L ≫ π₁ ≅ pr1 ≫ A.map :=
    twoFibreProductLift_fstIso pL t Acomp (HodgeAtoms.schemeStackMap r) θ ≪≫ eqToIso hAcomp
  let e : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack π₁ A.map) :=
    twoFibreProductLift.{u, u + 1} π₁ A.map L pr1 θ''
  have hFst := twoFibreProductFst_isRepresentableWith
    (X' := twoFibreProductStack pL t) (S' := X.X)
    (F' := schemeStack A.U) π₁ A.map hP
  have he : StackInGroupoids.Hom.IsFiberwiseEquiv e :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mpr
      (ca_lift_isFiberwiseEquiv X M pL A t projA r hpb hptα hptβ Acomp hAcomp θ)
  exact isRepresentableWith_of_iso
    (twoFibreProductLift_fstIso π₁ A.map L pr1 θ'')
    (IsRepresentableWith.precomp_fiberwiseEquiv e he _ hFst)

end HodgeAtoms.Stack.StacksBridge
