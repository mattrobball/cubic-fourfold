module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentedTwoFibreProduct
import StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsBigFppfRepresentable
public import StacksFrontier.AlgebraicGeometry.Stacks.ProperAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactPointRepresentative
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothAlgebraicStackBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.exists_atlasB_smooth_surjective
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.proper_map_to_space_common_atlas_square
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.proper_map_to_space_common_atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import StacksFrontier.AlgebraicGeometry.Stacks.InnerSquareOfOuterTwoFibreProduct
import StacksFrontier.AlgebraicGeometry.Stacks.SurjectiveBaseChange
import StacksFrontier.AlgebraicGeometry.Stacks.RepresentingMapFibrewisePullback
import StacksFrontier.AlgebraicGeometry.Stacks.VersalChartSmoothBaseChange
import StacksFrontier.CategoryTheory.FiberedCategory.DiscreteTwoFibreProduct
import StacksFrontier.AlgebraicGeometry.Stacks.SchemePullbackTwoFibreProduct
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- A commutative square of presheaves of sets which is a pullback at every object is a
pullback. -/
private theorem ca_isPullback_of_app {C : Type*} [Category.{u} C]
    {P X₂ X₃ X₄ : Cᵒᵖ ⥤ Type u}
    {t : P ⟶ X₂} {l : P ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (w : t ≫ r = l ≫ b)
    (h : ∀ T, IsPullback (t.app T) (l.app T) (r.app T) (b.app T)) : IsPullback t l r b := by
  refine IsPullback.of_isLimit' ⟨w⟩ ?_
  apply evaluationJointlyReflectsLimits
  intro T
  refine IsLimit.equivOfNatIsoOfIso ?_ _ _ ?_ (h T).isLimit
  · exact cospanIsoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · refine Cone.ext (Iso.refl _) ?_
    rintro (_ | _ | _)
    all_goals cat_disch

/-- The membership condition of a section of the restriction, applied to a restriction of it. -/
private theorem ca_q_map_eq {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {F : SchemePresheaf.{u}} {q : F ⟶ yoneda.obj S}
    {X : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (x : (spaceRestriction B S hS F q).toFunctor.obj (op X)) {W : Scheme.{u}}
    (p : W ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X) :
    q.app (op W) (F.map p.op x.1) = p ≫ B.inclusion.map X.hom := by
  rw [NatTrans.naturality_apply]
  change p ≫ q.app _ x.1 = _
  exact congrArg (p ≫ ·) ((mem_spaceRestriction_iff B S hS F q (op X) x.1).1 x.2)

/-- A pullback square of presheaves on all schemes, of two sections of the restriction, restricts
to a pullback square on the big fppf site, with the same scheme and maps. -/
private theorem ca_restrict_isPullback {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}}
    {S : Scheme.{u}} {hS : B.Contains S} {F : SchemePresheaf.{u}} {q : F ⟶ yoneda.obj S}
    {X T : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (x : (spaceRestriction B S hS F q).toFunctor.obj (op X))
    (t : (spaceRestriction B S hS F q).toFunctor.obj (op T))
    {W : Scheme.{u}} (p₁ : W ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X)
    (p₂ : W ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)
    (hpb : IsPullback (yoneda.map p₁) (yoneda.map p₂) (yonedaEquiv.symm x.1)
      (yonedaEquiv.symm t.1)) :
    ∃ (W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (fst : W' ⟶ X) (snd : W' ⟶ T),
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W' = W ∧
      HEq ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map fst) p₁ ∧
      HEq ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map snd) p₂ ∧
      IsPullback (yoneda.map fst) (yoneda.map snd) (yonedaEquiv.symm x)
        (yonedaEquiv.symm t) := by
  let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  have hw : F.map p₁.op x.1 = F.map p₂.op t.1 := by
    have := hpb.w
    rw [yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left] at this
    exact yonedaEquiv.symm.injective this
  have hq : p₁ ≫ B.inclusion.map X.hom = p₂ ≫ B.inclusion.map T.hom := by
    rw [← ca_q_map_eq x p₁, ← ca_q_map_eq t p₂, hw]
  have hW : B.Contains W := by
    let m := pullback.lift p₁ p₂ hq
    have hm : Mono m := ⟨fun {Z} k k' hk => by
      have e₁ : k ≫ p₁ = k' ≫ p₁ := by
        simpa [m] using congrArg (· ≫ pullback.fst _ _) hk
      have e₂ : k ≫ p₂ = k' ≫ p₂ := by
        simpa [m] using congrArg (· ≫ pullback.snd _ _) hk
      exact Types.ext_of_isPullback (hpb.map ((evaluation _ _).obj (op Z))) (x₁ := k) (y₁ := k')
        e₁ e₂⟩
    exact Stacks.AlgebraicGeometry.BigFppfSite.contains_of_mono B m
      (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ X.left.property T.left.property)
  let W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS :=
    Stacks.AlgebraicGeometry.siteObject B S hS hW (p₂ ≫ B.inclusion.map T.hom)
  let snd : W' ⟶ T := Over.homMk (ObjectProperty.homMk p₂) (B.inclusion.map_injective (by
    rw [Functor.map_comp]; rfl))
  let fst : W' ⟶ X := Over.homMk (ObjectProperty.homMk p₁) (B.inclusion.map_injective (by
    rw [Functor.map_comp]; exact hq))
  have hfst : ι.map fst = p₁ := rfl
  have hsnd : ι.map snd = p₂ := rfl
  refine ⟨W', fst, snd, rfl, HEq.rfl, HEq.rfl, ?_⟩
  have w : yoneda.map fst ≫ yonedaEquiv.symm x = yoneda.map snd ≫ yonedaEquiv.symm t := by
    rw [yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left]
    exact congrArg _ (Subtype.ext hw)
  refine ca_isPullback_of_app w (fun Y => ?_)
  have hY := hpb.map ((evaluation _ _).obj (op (ι.obj Y.unop)))
  rw [Types.isPullback_iff]
  refine ⟨congrArg (fun φ => φ.app Y) w, ?_, ?_⟩
  · rintro h h' ⟨e₁, e₂⟩
    apply ι.map_injective
    refine Types.ext_of_isPullback hY ?_ ?_
    · change ι.map h ≫ p₁ = ι.map h' ≫ p₁
      rw [← hfst, ← ι.map_comp, ← ι.map_comp]
      exact congrArg ι.map e₁
    · change ι.map h ≫ p₂ = ι.map h' ≫ p₂
      rw [← hsnd, ← ι.map_comp, ← ι.map_comp]
      exact congrArg ι.map e₂
  · intro f g e
    have e' : F.map (ι.map f).op x.1 = F.map (ι.map g).op t.1 := congrArg Subtype.val e
    obtain ⟨k, hk₁, hk₂⟩ := Types.exists_of_isPullback hY (ι.map f) (ι.map g) e'
    change k ≫ p₁ = ι.map f at hk₁
    change k ≫ p₂ = ι.map g at hk₂
    let h : Y.unop ⟶ W' := Over.homMk (ObjectProperty.homMk k) (B.inclusion.map_injective (by
      rw [Functor.map_comp]
      change k ≫ p₂ ≫ B.inclusion.map T.hom = _
      rw [← Category.assoc, hk₂, ← Over.w g]
      rfl))
    refine ⟨h, ι.map_injective ?_, ι.map_injective ?_⟩
    · change ι.map (h ≫ fst) = ι.map f
      rw [ι.map_comp, hfst, ← hk₁]
      rfl
    · change ι.map (h ≫ snd) = ι.map g
      rw [ι.map_comp, hsnd, ← hk₂]
      rfl

/-- The fibre product of two schemes over an algebraic space (through its representable
diagonal) is a scheme: it is the base change of the diagonal, and it lies in `B` since it
maps monomorphically into the fibre product of the two schemes over `S`. -/
private theorem ca_exists_scheme_pullback {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}}
    {F : SchemePresheaf.{u}} {q : F ⟶ yoneda.obj S}
    (hF : TauCeti.AlgebraicGeometry.Spaces.RepresentableDiagonal F)
    {A U : Scheme.{u}} {strA : A ⟶ S} {strU : U ⟶ S}
    {α : yoneda.obj A ⟶ F} {β : yoneda.obj U ⟶ F}
    (hAU : B.Contains A) (hU : B.Contains U)
    (hα : α ≫ q = yoneda.map strA) (hβ : β ≫ q = yoneda.map strU) :
    ∃ (W : Scheme.{u}) (projA : W ⟶ A) (r : W ⟶ U), B.Contains W ∧
      projA ≫ strA = r ≫ strU ∧ IsPullback (yoneda.map projA) (yoneda.map r) α β := by
  have hrep := hF.relativelyRepresentable β
  let W : Scheme.{u} := hrep.pullback α
  let r : W ⟶ U := yoneda.preimage (hrep.fst α)
  let projA : W ⟶ A := hrep.snd α
  have hpb : IsPullback (yoneda.map projA) (yoneda.map r) α β := by
    rw [yoneda.map_preimage]
    exact (hrep.isPullback α).flip
  have heqS : projA ≫ strA = r ≫ strU := by
    have h := congrArg (· ≫ q) hpb.w
    simp only [Category.assoc, hα, hβ, ← yoneda.map_comp] at h
    exact Functor.map_injective yoneda h
  have hW : B.Contains W := by
    let m := pullback.lift projA r heqS
    have hm : Mono m := ⟨fun {Z} k k' hk => by
      have e₁ : k ≫ projA = k' ≫ projA := by
        simpa [m] using congrArg (· ≫ pullback.fst _ _) hk
      have e₂ : k ≫ r = k' ≫ r := by
        simpa [m] using congrArg (· ≫ pullback.snd _ _) hk
      exact Types.ext_of_isPullback (hpb.map ((evaluation _ _).obj (op Z))) (x₁ := k) (y₁ := k')
        e₁ e₂⟩
    exact Stacks.AlgebraicGeometry.BigFppfSite.contains_of_mono B m (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt strA strU hAU hU)
  exact ⟨W, projA, r, hW, heqS, hpb⟩

/-- The point of a presheaf pseudofunctor at the object named by a scheme map `a` into `V`,
under a morphism out of the scheme stack of `V`, is the restriction along `a` of the point at
the identity of `V`. -/
private theorem ca_pt_eq_map_app {V : Scheme.{u}} {P : SchemePresheaf.{u}}
    (Φ : (schemeStack V).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P)
    {T' : Scheme.{u}} (a : T' ⟶ V) :
    pt P ((Φ.app (.mk (op T'))).toFunctor.obj
        (show (schemeStack V).toSchPseudofunctor.obj (.mk (op T')) from ⟨⟨a⟩⟩)) =
      P.map a.op (pt P ((Φ.app (.mk (op V))).toFunctor.obj
        (show (schemeStack V).toSchPseudofunctor.obj (.mk (op V)) from ⟨⟨𝟙 V⟩⟩))) := by
  have hobj' : (show (schemeStack V).toSchPseudofunctor.obj (.mk (op T')) from ⟨⟨a⟩⟩) =
      ((schemeStack V).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj
        (show (schemeStack V).toSchPseudofunctor.obj (.mk (op V)) from ⟨⟨𝟙 V⟩⟩) := by
    congr 1
  calc pt P ((Φ.app (.mk (op T'))).toFunctor.obj ⟨⟨a⟩⟩)
      = pt P ((Φ.app (.mk (op T'))).toFunctor.obj
          (((schemeStack V).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj
            (show (schemeStack V).toSchPseudofunctor.obj (.mk (op V)) from ⟨⟨𝟙 V⟩⟩))) :=
        congrArg _ (congrArg ((Φ.app (.mk (op T'))).toFunctor.obj) hobj')
    _ = pt P (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).map a.op.toLoc).toFunctor.obj
          ((Φ.app (.mk (op V))).toFunctor.obj
            (show (schemeStack V).toSchPseudofunctor.obj (.mk (op V)) from ⟨⟨𝟙 V⟩⟩))) :=
        Pseudofunctor.ofPresheaf.eq_of_hom
          ((Cat.Hom.toNatIso (Φ.naturality a.op.toLoc)).hom.app
            (show (schemeStack V).toSchPseudofunctor.obj (.mk (op V)) from ⟨⟨𝟙 V⟩⟩))
    _ = P.map a.op (pt P ((Φ.app (.mk (op V))).toFunctor.obj
          (show (schemeStack V).toSchPseudofunctor.obj (.mk (op V)) from ⟨⟨𝟙 V⟩⟩))) :=
        pt_map P a _

/-- The section of the representing map of a morphism into a discrete fibre product at
the identity is the given element, when the image object is the canonical object on that
element. -/
private theorem ca_section_atlasB {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {F : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {V : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (Φ : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V ⟶
      Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F)
    {xsec' xsec : F.obj (op V)} (hxsec' : xsec' = xsec)
    (hobj : Φ.hom.toFunctor.obj (Over.mk (𝟙 V)) = ⟨V, Discrete.mk xsec'⟩) :
    (Stacks.AlgebraicGeometry.Stack.representingMap B S hS _ _ (yoneda.obj V) F
      (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver V)
      (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _) Φ).app (op V) (𝟙 V) = xsec := by
  have h1slice : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
        (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver V)
        (Over.mk (𝟙 V)) rfl = 𝟙 V :=
    (Stacks.AlgebraicGeometry.Stack.sectionOfObj_sliceElementsEquivalenceOver
      (Over.mk (𝟙 V)) rfl).trans (by simp)
  have step2 := Stacks.AlgebraicGeometry.Stack.representingMap_app_sectionOfObj
    (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver V)
    (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _) Φ (Over.mk (𝟙 V)) rfl
  rw [← h1slice]
  refine step2.trans ?_
  show Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
      (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _)
      (Φ.hom.toFunctor.obj (Over.mk (𝟙 V))) _ = xsec
  simp only [hobj]
  exact (Stacks.CategoryTheory.PresheafOfCategories.elementOf_mk F _ xsec').trans hxsec'

/-- A common atlas for the two fibre products in
`def.stack_layer.stacks_bridge.proper_map_to_space_points`: a scheme of the site mapping to
the test scheme and to the atlas scheme of `X`, with the induced smooth surjective atlas map
to the restricted fibre product and the induced atlas map to the all-schemes fibre product,
compatible with both projections. -/
@[blueprint "def.stack_layer.stacks_bridge.proper_map_to_space_common_atlas"]
theorem exists_common_atlas_to_space {S : Scheme.{u}}
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains S) (X : StackOver S)
    (hXalg : IsAlgebraicStack X.X)
    (hAX : ∃ (A : SmoothAtlas X.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S))
    (πM : EtalePresentation M.left.obj) (hπM : B.Contains πM.U)
    (p : StackOver.Hom X (StackOver.ofAlgSpace M))
    (f : toCatFiberedInGroupoids B S hS X ⟶ Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
      (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor)
    (hf : ∀ a : ToBigFppfObj B S hS X,
      ∃ x : (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.obj (op a.base),
        x.1 = pt M.left.obj ((p.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber) ∧
        f.hom.obj (toCatFiberedInGroupoidsObj B S hS a) = ⟨a.base, Discrete.mk x⟩)
    (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (g : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U ⟶
      Stacks.AlgebraicGeometry.Stack.algebraicSpaceStack.{u, w} B S hS _
        (isAlgebraicSpace_spaceRestriction B S hS M.left.obj M.left.property M.hom.hom πM hπM)) :
    let F := (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor
    let ξ := Stacks.AlgebraicGeometry.Stack.representingMap B S hS _ _ (yoneda.obj U) F
      (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver.{u} U)
      (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _) g.hom
    let t : StackInGroupoids.Hom (schemeStack U.left.obj) (StackOver.ofAlgSpace M).X :=
      ofPresheafHom (yonedaEquiv.symm (yonedaEquiv ξ).val)
    let Xb : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS :=
      ⟨toCatFiberedInGroupoids B S hS X,
        isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS X hXalg hAX⟩
    let fb : Xb ⟶ Stacks.AlgebraicGeometry.Stack.algebraicSpaceStack.{u, w} B S hS F
        (isAlgebraicSpace_spaceRestriction B S hS M.left.obj M.left.property M.hom.hom πM hπM) :=
      Bicategory.InducedBicategory.mkHom f
    let Q := Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B S hS g fb
    let P := twoFibreProductStack p.left t
    ∃ (A : SmoothAtlas X.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space) (hAU : B.Contains A.U) (hπU : B.Contains π.U)
      (atlasB : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS
          (Stacks.AlgebraicGeometry.siteObject B S hS hAU (X.atlasStr A)) ⟶ Xb)
      (WB : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (r : WB ⟶ U)
      (projA : WB ⟶ Stacks.AlgebraicGeometry.siteObject B S hS hAU (X.atlasStr A))
      (aB : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS WB ⟶ Q.pt)
      (a : StackInGroupoids.Hom (schemeStack WB.left.obj) P),
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth B S hS aB ∧
      Function.Surjective (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS aB) ∧
      Nonempty (aB ≫ Q.fst ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r) ∧
      Nonempty (aB ≫ Q.snd ≅
        Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS projA ≫ atlasB) ∧
      (∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (s₁ s₂ : T ⟶ Stacks.AlgebraicGeometry.siteObject B S hS hAU (X.atlasStr A)),
        Nonempty (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS s₁ ≫ atlasB ≅
            Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS s₂ ≫ atlasB) ↔
          Nonempty ((A.map.app (.mk (Opposite.op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))).toFunctor.obj
              (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ⟶ A.U)) from
                ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s₁⟩⟩) ≅
            (A.map.app (.mk (Opposite.op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))).toFunctor.obj
              (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ⟶ A.U)) from
                ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s₂⟩⟩))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (Pseudofunctor.StrongTrans.vcomp a
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left t))
        ((HodgeAtoms.schemeStackMap ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map projA) :
            (schemeStack WB.left.obj).toSchPseudofunctor ⟶
              (schemeStack A.U).toSchPseudofunctor) ≫ A.map)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (Pseudofunctor.StrongTrans.vcomp a
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))
        (HodgeAtoms.schemeStackMap ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r))) ∧
      @Continuous WB.left.obj (dmFiniteTypeProperStacks.points P) inferInstance
        (dmFiniteTypeProperStacks.pointsTopology P)
        (fun s : WB.left.obj =>
          dmFiniteTypeProperStacks.pointOfScheme P WB.left.obj a s) ∧
      @IsOpenMap WB.left.obj (dmFiniteTypeProperStacks.points P) inferInstance
        (dmFiniteTypeProperStacks.pointsTopology P)
        (fun s : WB.left.obj =>
          dmFiniteTypeProperStacks.pointOfScheme P WB.left.obj a s) ∧
      Function.Surjective (fun s : WB.left.obj =>
        dmFiniteTypeProperStacks.pointOfScheme P WB.left.obj a s) := by
  intro F ξ t Xb fb Q P
  obtain ⟨A, R, π, hAU, hπU⟩ := hAX
  let V : Stacks.AlgebraicGeometry.BigFppfOver B S hS :=
    Stacks.AlgebraicGeometry.siteObject B S hS hAU (X.atlasStr A)
  obtain ⟨atlasB, hatlasBsm, hatlasBsurj, hatlasBiso, ⟨eiso⟩⟩ :=
    exists_atlasB_smooth_surjective.{u, w} B S hS X hXalg ⟨A, R, π, hAU, hπU⟩ A hAU
  let pL : X.X.toSchPseudofunctor ⟶ (StackOver.ofAlgSpace M).X.toSchPseudofunctor := p.left
  let idA : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op A.U)) :=
    show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩
  let idU : (schemeStack U.left.obj).toSchPseudofunctor.obj (.mk (op U.left.obj)) :=
    show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 U.left.obj⟩⟩
  let asec : M.left.obj.obj (op A.U) :=
    pt M.left.obj (((A.map ≫ pL).app (.mk (op A.U))).toFunctor.obj idA)
  let α : yoneda.obj A.U ⟶ M.left.obj := yonedaEquiv.symm asec
  let bsec : M.left.obj.obj (op U.left.obj) :=
    pt M.left.obj ((t.app (.mk (op U.left.obj))).toFunctor.obj idU)
  let β : yoneda.obj U.left.obj ⟶ M.left.obj := yonedaEquiv.symm bsec
  have hβsec : bsec = (yonedaEquiv ξ).1 := by
    show pt M.left.obj ((t.app (.mk (op U.left.obj))).toFunctor.obj idU) = (yonedaEquiv ξ).1
    rw [show t = ofPresheafHom (yonedaEquiv.symm
        (show M.left.obj.obj (op U.left.obj) from (yonedaEquiv ξ).val)) from rfl]
    show (yonedaEquiv.symm (show M.left.obj.obj (op U.left.obj) from (yonedaEquiv ξ).val)).app
        (op U.left.obj) (𝟙 U.left.obj) = (yonedaEquiv ξ).1
    simp [yonedaEquiv_symm_app_apply]
  have hptα : ∀ {T' : Scheme.{u}} (a : T' ⟶ A.U),
      pt M.left.obj (((A.map ≫ pL).app (.mk (op T'))).toFunctor.obj
        (show (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')) from ⟨⟨a⟩⟩)) =
        α.app (op T') a := by
    intro T' a
    calc pt M.left.obj (((A.map ≫ pL).app (.mk (op T'))).toFunctor.obj
          (show (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')) from ⟨⟨a⟩⟩))
        = M.left.obj.map a.op (pt M.left.obj (((A.map ≫ pL).app (.mk (op A.U))).toFunctor.obj idA)) :=
          ca_pt_eq_map_app (A.map ≫ pL) a
      _ = α.app (op T') a := by
          show M.left.obj.map a.op (pt M.left.obj (((A.map ≫ pL).app (.mk (op A.U))).toFunctor.obj idA)) =
            (yonedaEquiv.symm asec).app (op T') a
          exact (yonedaEquiv_symm_app_apply asec (op T') a).symm
  have hptβ : ∀ {T' : Scheme.{u}} (b : T' ⟶ U.left.obj),
      pt M.left.obj ((t.app (.mk (op T'))).toFunctor.obj
        (show (schemeStack U.left.obj).toSchPseudofunctor.obj (.mk (op T')) from ⟨⟨b⟩⟩)) =
        β.app (op T') b := by
    intro T' b
    calc pt M.left.obj ((t.app (.mk (op T'))).toFunctor.obj
          (show (schemeStack U.left.obj).toSchPseudofunctor.obj (.mk (op T')) from ⟨⟨b⟩⟩))
        = M.left.obj.map b.op (pt M.left.obj ((t.app (.mk (op U.left.obj))).toFunctor.obj idU)) :=
          ca_pt_eq_map_app t b
      _ = β.app (op T') b := by
          show M.left.obj.map b.op (pt M.left.obj ((t.app (.mk (op U.left.obj))).toFunctor.obj idU)) =
            (yonedaEquiv.symm bsec).app (op T') b
          exact (yonedaEquiv_symm_app_apply bsec (op T') b).symm
  have hpstr : pL ≫ (StackOver.ofAlgSpace M).toBase = X.toBase := by
    apply strongTrans_eq_of_pt
    intro T' x
    calc pt (yoneda.obj S) (((pL ≫ (StackOver.ofAlgSpace M).toBase).app (.mk (op T'))).toFunctor.obj x)
        = (StackOver.ofAlgSpace M).str ((pL.app (.mk (op T'))).toFunctor.obj x) := by
          show pt (yoneda.obj S) (((Pseudofunctor.ofPresheafMap M.hom.hom).app (.mk (op T'))).toFunctor.obj
              ((pL.app (.mk (op T'))).toFunctor.obj x)) =
            (StackOver.ofAlgSpace M).str ((pL.app (.mk (op T'))).toFunctor.obj x)
          exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj M.hom.hom _
      _ = X.str x := p.str_app T' x
      _ = pt (yoneda.obj S) ((X.toBase.app (.mk (op T'))).toFunctor.obj x) := rfl
  have hptA : ∀ {T' : Scheme.{u}}
      (y : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))),
      X.str ((A.map.app (.mk (op T'))).toFunctor.obj y) =
        (ULift.down y).as ≫ X.atlasStr A := by
    intro T' y
    have hstr_iso : ∀ {T' : Scheme.{u}} {a b : X.X.toSchPseudofunctor.obj (.mk (Opposite.op T'))}
        (e : a ⟶ b), X.str a = X.str b := by
      intro T' a b e
      show pt (yoneda.obj S) ((X.toBase.app (.mk (Opposite.op T'))).toFunctor.obj a) =
        pt (yoneda.obj S) ((X.toBase.app (.mk (Opposite.op T'))).toFunctor.obj b)
      exact hom_eq (yoneda.obj S) (((X.toBase.app (.mk (Opposite.op T'))).toFunctor.map e))
    show X.str ((A.map.app (.mk (op T'))).toFunctor.obj y) =
      (ULift.down y).as ≫ X.atlasStr A
    have e := (Cat.Hom.toNatIso
      (A.map.naturality ((ULift.down y).as).op.toLoc)).hom.app
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
    have h1 : X.str ((A.map.app (.mk (op T'))).toFunctor.obj y) =
        X.str ((X.X.toSchPseudofunctor.map ((ULift.down y).as).op.toLoc).toFunctor.obj
          ((A.map.app (.mk (op A.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) :=
      hstr_iso e
    rw [h1, str_pullback]
  have hcompAp : (A.map ≫ pL) ≫ (StackOver.ofAlgSpace M).toBase =
      Pseudofunctor.ofPresheafMap (yoneda.map (X.atlasStr A)) := by
    apply strongTrans_eq_of_pt
    intro T' y
    calc pt (yoneda.obj S) ((((A.map ≫ pL) ≫ (StackOver.ofAlgSpace M).toBase).app
            (.mk (op T'))).toFunctor.obj y)
        = (StackOver.ofAlgSpace M).str (((A.map ≫ pL).app (.mk (op T'))).toFunctor.obj y) := by
          show pt (yoneda.obj S) (((Pseudofunctor.ofPresheafMap M.hom.hom).app (.mk (op T'))).toFunctor.obj
              (((A.map ≫ pL).app (.mk (op T'))).toFunctor.obj y)) = _
          exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj M.hom.hom _
      _ = X.str ((A.map.app (.mk (op T'))).toFunctor.obj y) := by
          show pt (yoneda.obj S) ((((pL ≫ (StackOver.ofAlgSpace M).toBase).app (.mk (op T'))).toFunctor.obj
              ((A.map.app (.mk (op T'))).toFunctor.obj y))) = X.str _
          rw [hpstr]
          rfl
      _ = (ULift.down y).as ≫ X.atlasStr A := hptA y
      _ = pt (yoneda.obj S) (((Pseudofunctor.ofPresheafMap (yoneda.map (X.atlasStr A))).app
            (.mk (op T'))).toFunctor.obj y) := rfl
  have hqα : M.hom.hom.app (op A.U) asec = X.atlasStr A := by
    have hh : M.hom.hom.app (op A.U) asec =
        pt (yoneda.obj S) ((((A.map ≫ pL) ≫ (StackOver.ofAlgSpace M).toBase).app
          (.mk (op A.U))).toFunctor.obj idA) := by
      show M.hom.hom.app (op A.U) (pt M.left.obj (((A.map ≫ pL).app (.mk (op A.U))).toFunctor.obj idA)) =
        pt (yoneda.obj S) ((((Pseudofunctor.ofPresheafMap M.hom.hom).app (.mk (op A.U))).toFunctor.obj
          (((A.map ≫ pL).app (.mk (op A.U))).toFunctor.obj idA)))
      exact (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj M.hom.hom _).symm
    rw [hh, hcompAp]
    exact (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      (yoneda.map (X.atlasStr A)) idA).trans (by
        show (yoneda.map (X.atlasStr A)).app (op A.U) (𝟙 A.U) = X.atlasStr A
        simp only [yoneda_map_app, TypeCat.ofHom_apply, Category.id_comp])
  have hαapp : α.app (op A.U) (𝟙 A.U) = asec := by
    show (yonedaEquiv.symm asec).app (op A.U) (𝟙 A.U) = asec
    simp [yonedaEquiv_symm_app_apply]
  have hα : α ≫ M.hom.hom = yoneda.map (X.atlasStr A) := by
    apply yonedaEquiv.injective
    show M.hom.hom.app (op A.U) (α.app (op A.U) (𝟙 A.U)) =
      (yoneda.map (X.atlasStr A)).app (op A.U) (𝟙 A.U)
    rw [hαapp, hqα]
    simp only [yoneda_map_app, TypeCat.ofHom_apply, Category.id_comp]
    rfl
  have hqsec : M.hom.hom.app (op U.left.obj) bsec = U.hom.hom := by
    rw [hβsec]
    exact (mem_spaceRestriction_iff B S hS M.left.obj M.hom.hom (op U) (yonedaEquiv ξ).1).1
      (yonedaEquiv ξ).2
  have hβ : β ≫ M.hom.hom = yoneda.map U.hom.hom := by
    apply yonedaEquiv.injective
    show M.hom.hom.app (op U.left.obj) (β.app (op U.left.obj) (𝟙 U.left.obj)) =
      (yoneda.map U.hom.hom).app (op U.left.obj) (𝟙 U.left.obj)
    have hβid : β.app (op U.left.obj) (𝟙 U.left.obj) = bsec := by
      show (yonedaEquiv.symm bsec).app (op U.left.obj) (𝟙 U.left.obj) = bsec
      simp [yonedaEquiv_symm_app_apply]
    rw [hβid, hqsec]
    simp only [yoneda_map_app, TypeCat.ofHom_apply, Category.id_comp]
    rfl
  obtain ⟨Wsch, projA_sch, r_sch, hWsch, heqS, hpb_sch⟩ :=
    ca_exists_scheme_pullback M.left.property.representableDiagonal hAU U.left.property hα hβ
  let xsec : F.obj (op V) :=
    ⟨asec, (mem_spaceRestriction_iff B S hS M.left.obj M.hom.hom (op V) asec).2 hqα⟩
  let tsec : F.obj (op U) := yonedaEquiv ξ
  have hαeq : α = yonedaEquiv.symm (show M.left.obj.obj (op V.left.obj) from xsec.1) := rfl
  have hβeq : β = yonedaEquiv.symm (show M.left.obj.obj (op U.left.obj) from tsec.1) := by
    show yonedaEquiv.symm bsec = yonedaEquiv.symm
      (show M.left.obj.obj (op U.left.obj) from (yonedaEquiv ξ).1)
    rw [hβsec]
  obtain ⟨WB', fst', snd', hobj', hfst', hsnd', hpb_site⟩ :=
    ca_restrict_isPullback xsec tsec projA_sch r_sch (by
      rw [← hαeq, ← hβeq]
      exact hpb_sch)
  subst hobj'
  have hfst_eq : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map fst' = projA_sch :=
    eq_of_heq hfst'
  have hsnd_eq : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map snd' = r_sch :=
    eq_of_heq hsnd'
  let atlasPoint : (toCatFiberedInGroupoids B S hS X).val.p.Fiber V :=
    ⟨toCatFiberedInGroupoidsObj B S hS
      (⟨⟨V, (A.map.app (.mk (op A.U))).toFunctor.obj idA⟩, rfl⟩ : ToBigFppfObj B S hS X),
      toCatFiberedInGroupoids_p_obj B S hS _⟩
  obtain ⟨xsec', hx1, hx2⟩ := hf
    (⟨⟨V, (A.map.app (.mk (op A.U))).toFunctor.obj idA⟩, rfl⟩ : ToBigFppfObj B S hS X)
  have hxsec' : xsec' = xsec := by
    apply Subtype.ext
    show xsec'.1 = asec
    rw [hx1]
    exact (hptα (𝟙 A.U)).trans hαapp
  have hobjEq : (atlasB ≫ fb).hom.hom.toFunctor.obj (Over.mk (𝟙 V)) =
      ⟨V, Discrete.mk xsec'⟩ := by
    let hmap := f.hom.map eiso.hom.val
    have hdom_eq : f.hom.obj (atlasB.hom.hom.toFunctor.obj (Over.mk (𝟙 V))) =
        (atlasB ≫ fb).hom.hom.toFunctor.obj (Over.mk (𝟙 V)) := rfl
    have hcod_eq : f.hom.obj atlasPoint.val = ⟨V, Discrete.mk xsec'⟩ := hx2
    have hb1 : (f.hom.obj (atlasB.hom.hom.toFunctor.obj (Over.mk (𝟙 V)))).base = V :=
      (Functor.congr_obj f.hom.w _).trans
        ((Functor.congr_obj atlasB.hom.hom.w (Over.mk (𝟙 V))) :
          (toCatFiberedInGroupoids B S hS X).val.p.obj
            (atlasB.hom.hom.toFunctor.obj (Over.mk (𝟙 V))) = V)
    have hb2 : (f.hom.obj atlasPoint.val).base = V :=
      (Functor.congr_obj f.hom.w _).trans atlasPoint.property
    have hbase_eq : hmap.base = eqToHom (hb1.trans hb2.symm) := by
      haveI : (toCatFiberedInGroupoids B S hS X).val.p.IsHomLift (𝟙 V) eiso.hom.val :=
        eiso.hom.property
      have hlift : (toCatFiberedInGroupoids B S hS X).val.p.map eiso.hom.val =
          eqToHom (CategoryTheory.IsHomLift.domain_eq (toCatFiberedInGroupoids B S hS X).val.p (𝟙 V) eiso.hom.val) ≫
            𝟙 V ≫ eqToHom (CategoryTheory.IsHomLift.codomain_eq (toCatFiberedInGroupoids B S hS X).val.p (𝟙 V) eiso.hom.val).symm :=
        CategoryTheory.IsHomLift.fac' (toCatFiberedInGroupoids B S hS X).val.p (𝟙 V) eiso.hom.val
      have hfw : (f.hom.toFunctor ⋙
          (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
            (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor).val.p).map eiso.hom.val =
          eqToHom (Functor.congr_obj f.hom.w _) ≫
            (toCatFiberedInGroupoids B S hS X).val.p.map eiso.hom.val ≫
            eqToHom (Functor.congr_obj f.hom.w _).symm :=
        Functor.congr_hom f.hom.w eiso.hom.val
      change (f.hom.toFunctor ⋙
          (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
            (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor).val.p).map eiso.hom.val =
          eqToHom (hb1.trans hb2.symm)
      rw [hfw, hlift]
      simp only [Category.id_comp, eqToHom_trans]
      rfl
    have hobj_eq : ∀ {C : Type (u + 1)} [Category C] {G : Cᵒᵖ ⥤ Type u}
        {x y : (Stacks.CategoryTheory.presheafOfCategories (G ⋙ typeToCat)).obj}
        (φ : x ⟶ y) (h : x.base = y.base) (hbase : φ.base = eqToHom h),
        x = y := by
      intro C _ G x y φ h hbase
      rcases x with ⟨bx, ⟨fx⟩⟩
      rcases y with ⟨by_, ⟨fy⟩⟩
      dsimp only at h
      subst h
      have hf : fx = G.map φ.base.op fy := Discrete.eq_of_hom φ.fiber
      rw [hbase, eqToHom_refl, op_id, CategoryTheory.Functor.map_id] at hf
      have hf' : fx = fy := hf
      subst hf'
      rfl
    exact hdom_eq.symm.trans ((hobj_eq hmap (hb1.trans hb2.symm) hbase_eq).trans hcod_eq)
  let αB : yoneda.obj V ⟶ F :=
    Stacks.AlgebraicGeometry.Stack.representingMap B S hS
      (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
      (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F) _ F
      (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver _)
      (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _) (atlasB ≫ fb).hom
  have hαB : αB = yonedaEquiv.symm xsec := by
    apply yonedaEquiv.injective
    show yonedaEquiv αB = yonedaEquiv (yonedaEquiv.symm xsec)
    rw [Equiv.apply_symm_apply]
    exact ca_section_atlasB (atlasB ≫ fb).hom hxsec' hobjEq
  have hpb_site' : IsPullback (yoneda.map snd') (yoneda.map fst') ξ αB := by
    have h := hpb_site.flip
    have hξ : yonedaEquiv.symm tsec = ξ := Equiv.symm_apply_apply yonedaEquiv ξ
    rw [hξ, ← hαB] at h
    exact h
  obtain ⟨isoN, ⟨hN⟩⟩ := exists_iso_isTwoFibreProduct_schemeSquare B S hS
    (isAlgebraicSpace_spaceRestriction B S hS M.left.obj M.left.property M.hom.hom πM hπM)
    g (atlasB ≫ fb) snd' fst' hpb_site'
  let N : Stacks.CategoryTheory.Bicategory.TwoCommSq g (atlasB ≫ fb) :=
    ⟨Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS WB',
      Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS snd',
      Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS fst', isoN⟩
  let hPY := Stacks.AlgebraicGeometry.Stack.isTwoFibreProduct_twoFibreProductSquareAlgebraicStacks
    B S hS g fb
  let inner := Stacks.AlgebraicGeometry.Stack.innerSquareOfOuter B S hS Q hPY (Iso.refl _) N
  let hinner := Stacks.AlgebraicGeometry.Stack.isTwoFibreProduct_innerSquareOfOuter
    B S hS Q hPY (Iso.refl _) N hN
  let aB := inner.fst
  have haBfst : Nonempty (aB ≫ Q.fst ≅
      Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS snd') :=
    ⟨(Stacks.AlgebraicGeometry.Stack.innerSquareOfOuter_fst_comp_iso
      B S hS Q hPY (Iso.refl _) N).symm⟩
  have haBsnd : Nonempty (aB ≫ Q.snd ≅
      Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS fst' ≫ atlasB) :=
    ⟨inner.iso ≪≫ Bicategory.whiskerRightIso
      (Stacks.AlgebraicGeometry.Stack.innerSquareOfOuter_snd_iso
        B S hS Q hPY (Iso.refl _) N).symm atlasB⟩
  have haBsm : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth B S hS aB :=
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isSmooth_baseChange
      B S hS atlasB Q.snd inner hinner hatlasBsm
  have haBsurj : Function.Surjective
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS aB) := by
    intro z
    obtain ⟨x, hx⟩ := hatlasBsurj
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS Q.snd z)
    obtain ⟨ptQ, hptQ, -⟩ :=
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.exists_point_of_isTwoFibreProduct
        B S hS inner hinner z x hx.symm
    exact ⟨ptQ, hptQ⟩
  have hθa : ((HodgeAtoms.schemeStackMap projA_sch ≫ A.map) ≫ pL) ≅
      (HodgeAtoms.schemeStackMap r_sch ≫ t) := by
    refine eqToIso (strongTrans_eq_of_pt (fun T' y => ?_))
    rcases y with ⟨⟨m⟩⟩
    exact (hptα (m ≫ projA_sch)).trans
      ((congrFun (congrArg (fun η => η.app (op T')) hpb_sch.w) m).trans
        (hptβ (m ≫ r_sch)).symm)
  let a : StackInGroupoids.Hom (schemeStack WB'.left.obj) (twoFibreProductStack.{u} pL t) :=
    twoFibreProductLift.{u, u + 1} pL t
      (HodgeAtoms.schemeStackMap projA_sch ≫ A.map) (HodgeAtoms.schemeStackMap r_sch) hθa
  have haFst : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Pseudofunctor.StrongTrans.vcomp a (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL t))
      ((HodgeAtoms.schemeStackMap ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map fst') :
          (schemeStack WB'.left.obj).toSchPseudofunctor ⟶
            (schemeStack A.U).toSchPseudofunctor) ≫ A.map)) := by
    rw [hfst_eq]
    let Acomp : (schemeStack WB'.left.obj).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
      HodgeAtoms.schemeStackMap projA_sch ≫ A.map
    let Bcomp : (schemeStack WB'.left.obj).toSchPseudofunctor ⟶
        (schemeStack U.left.obj).toSchPseudofunctor :=
      HodgeAtoms.schemeStackMap r_sch
    have hfstIso : (a ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL t) ≅ Acomp :=
      twoFibreProductLift_fstIso pL t Acomp Bcomp hθa
    exact ⟨hfstIso.hom.as⟩
  have haSnd : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Pseudofunctor.StrongTrans.vcomp a (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL t))
      (HodgeAtoms.schemeStackMap ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map snd'))) := by
    rw [hsnd_eq]
    let Acomp : (schemeStack WB'.left.obj).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
      HodgeAtoms.schemeStackMap projA_sch ≫ A.map
    let Bcomp : (schemeStack WB'.left.obj).toSchPseudofunctor ⟶
        (schemeStack U.left.obj).toSchPseudofunctor :=
      HodgeAtoms.schemeStackMap r_sch
    have hsndIso : (a ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL t) ≅ Bcomp :=
      twoFibreProductLift_sndIso pL t Acomp Bcomp hθa
    exact ⟨hsndIso.hom.as⟩
  let AP : SmoothAtlas (twoFibreProductStack.{u} pL t).toSchPseudofunctor :=
    ⟨WB'.left.obj, a,
      ca_lift_isRepresentableWith X M p pL rfl A t projA_sch r_sch hpb_sch hptα hptβ
        (HodgeAtoms.schemeStackMap projA_sch ≫ A.map) rfl hθa A.isSmooth,
      ca_lift_isRepresentableWith X M p pL rfl A t projA_sch r_sch hpb_sch hptα hptβ
        (HodgeAtoms.schemeStackMap projA_sch ≫ A.map) rfl hθa A.isSurjective⟩
  have hcont := smoothAtlas_pointOfScheme_continuous (twoFibreProductStack.{u} pL t) AP
  have hopen := smoothAtlas_pointOfScheme_isOpenMap (twoFibreProductStack.{u} pL t) AP
  have hsurj := smoothAtlas_pointOfScheme_surjective (twoFibreProductStack.{u} pL t) AP
  exact ⟨A, R, π, hAU, hπU, atlasB, WB', snd', fst', aB, a,
    haBsm, haBsurj, haBfst, haBsnd, hatlasBiso, haFst, haSnd, hcont, hopen, hsurj⟩

end HodgeAtoms.Stack.StacksBridge
