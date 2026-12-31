module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentedTwoFibreProduct
public import StacksFrontier.AlgebraicGeometry.Stacks.ProperAlgebraicStack
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.proper_map_to_space_common_atlas
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.proper_map_to_space_atlas_homeomorph
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import StacksFrontier.AlgebraicGeometry.Stacks.ClosureImageValuativePoint
import StacksFrontier.AlgebraicGeometry.Stacks.Points
import StacksFrontier.AlgebraicGeometry.Stacks.SchemeAlgebraicStack
import StacksFrontier.AlgebraicGeometry.Stacks.ValuativeExistenceUniversallyClosed
import StacksFrontier.AlgebraicGeometry.Stacks.ObjectMorphismFactor
import StacksFrontier.AlgebraicGeometry.Stacks.DenseTestValuative.SchemeTwoCells
import StacksFrontier.AlgebraicGeometry.Stacks.ClosedSubsetSeparationAlgebraicStack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- The projection identity for a common atlas: if a point-surjective atlas map `aB` to the
restricted fibre product and an atlas map `a` to the all-schemes fibre product induce the
same map `r` to the test scheme, and the point homeomorphisms carry atlas points to atlas
points and the test-scheme points compatibly, then the homeomorphisms intertwine the
projections, for every map on points specified on scheme points by the second projection. -/
private theorem points_intertwine_of_common_atlas
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    {U WB : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (r : WB ⟶ U)
    {𝒳 ℳ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS}
    {g : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U ⟶ ℳ} {fb : 𝒳 ⟶ ℳ}
    (Q : Stacks.CategoryTheory.Bicategory.TwoCommSq g fb)
    {X Z : StackInGroupoids.{u}} (p : StackInGroupoids.Hom X Z)
    (t : StackInGroupoids.Hom (schemeStack U.left.obj) Z)
    (φ : @Homeomorph (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.points B S hS Q.pt)
      (dmFiniteTypeProperStacks.points (twoFibreProductStack p t))
      (Stacks.AlgebraicGeometry.Stack.pointTopology B S hS Q.pt.val)
      (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack p t)))
    (ψ : @Homeomorph (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.points B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U))
      (dmFiniteTypeProperStacks.points (schemeStack U.left.obj))
      (Stacks.AlgebraicGeometry.Stack.pointTopology B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U).val)
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack U.left.obj)))
    (aB : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS WB ⟶ Q.pt)
    (a : StackInGroupoids.Hom (schemeStack WB.left.obj) (twoFibreProductStack p t))
    (haBsurj : Function.Surjective
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS aB))
    (haBfst : Nonempty (aB ≫ Q.fst ≅
      Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r))
    (haSnd : Pseudofunctor.StrongTrans.Modification
      (Pseudofunctor.StrongTrans.vcomp a (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t))
      (HodgeAtoms.schemeStackMap ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r)))
    (hψ : ∀ y, ψ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r) y) =
      dmFiniteTypeProperStacks.pointOfScheme (schemeStack U.left.obj) WB.left.obj
        (HodgeAtoms.schemeStackMap ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r))
        (Stacks.AlgebraicGeometry.Stack.schemePoint B S hS WB y))
    (hcarry : ∀ y, φ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS aB y) =
      dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack p t) WB.left.obj a
        (Stacks.AlgebraicGeometry.Stack.schemePoint B S hS WB y))
    (m : dmFiniteTypeProperStacks.points (twoFibreProductStack p t) →
      dmFiniteTypeProperStacks.points (schemeStack U.left.obj))
    (hm : ∀ (T : Scheme.{u})
      (a' : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack p t)) (x : T),
      m (dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack p t) T a' x) =
        dmFiniteTypeProperStacks.pointOfScheme (schemeStack U.left.obj) T
          (Pseudofunctor.StrongTrans.vcomp a'
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)) x) :
    ∀ x, ψ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS Q.fst x) =
      m (φ x) := by
  intro x
  obtain ⟨y, rfl⟩ := haBsurj x
  have hfst : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS Q.fst
        (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS aB y) =
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r) y := by
    calc Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS Q.fst
          (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS aB y)
        = Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS (aB ≫ Q.fst) y :=
          (congrFun (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap_comp B S hS aB Q.fst)
            y).symm
      _ = Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r) y :=
          congrFun (Stacks.AlgebraicGeometry.Stack.pointsMap_eq_of_basedNatTrans B S hS _ _ _
            (haBfst.some.hom.hom.hom : BasedNatTrans (aB ≫ Q.fst).hom.hom
              (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r).hom.hom)) y
  have hR : m (φ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS aB y)) =
      dmFiniteTypeProperStacks.pointOfScheme (schemeStack U.left.obj) WB.left.obj
        (HodgeAtoms.schemeStackMap ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r))
        (Stacks.AlgebraicGeometry.Stack.schemePoint B S hS WB y) := by
    rw [hcarry y, hm WB.left.obj a (Stacks.AlgebraicGeometry.Stack.schemePoint B S hS WB y),
      dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme]
    exact StackPoints.ofScheme_eq_of_modification haSnd _
  rw [hfst, hψ y]
  exact hR.symm

/-- The two constructions of the points of a scheme base change of a map into an algebraic
space give homeomorphic point spaces, with the same projection to the points of the scheme. -/
@[blueprint "def.stack_layer.stacks_bridge.proper_map_to_space_points"]
theorem exists_homeomorph_baseChangePoints_to_space {S : Scheme.{u}}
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
    letI := Stacks.AlgebraicGeometry.Stack.pointTopology B S hS Q.pt.val
    letI := Stacks.AlgebraicGeometry.Stack.pointTopology B S hS
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U).val
    letI := dmFiniteTypeProperStacks.pointsTopology P
    letI := dmFiniteTypeProperStacks.pointsTopology (schemeStack U.left.obj)
    ∃ (φ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.points B S hS Q.pt ≃ₜ
          dmFiniteTypeProperStacks.points P)
      (ψ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.points B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U) ≃ₜ
          dmFiniteTypeProperStacks.points (schemeStack U.left.obj)),
      ∀ (m : dmFiniteTypeProperStacks.points P →
          dmFiniteTypeProperStacks.points (schemeStack U.left.obj)),
        (∀ (T : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack T) P) (x : T),
          m (dmFiniteTypeProperStacks.pointOfScheme P T a x) =
            dmFiniteTypeProperStacks.pointOfScheme (schemeStack U.left.obj) T
              (Pseudofunctor.StrongTrans.vcomp a
                (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t)) x) →
        ∀ x, ψ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS Q.fst x) = m (φ x) := by
  obtain ⟨A, R, π, hAU, hπU, atlasB, WB, r, projA, aB, a, haBsm, haBsurj, haBfst, haBsnd,
    hatlasBiso, haFst, haSnd, hcont, hopen, hsurj⟩ :=
    exists_common_atlas_to_space B hS X hXalg hAX M πM hπM p f hf U g
  obtain ⟨φ, hcarry⟩ :=
    exists_homeomorph_of_common_atlas_to_space B hS X hXalg hAX M πM hπM p f hf U g
      A R π hAU hπU atlasB WB r projA aB a haBsm haBsurj haBfst haBsnd hatlasBiso haFst
      haSnd hcont hopen hsurj
  let ψ := @Homeomorph.trans _ _ _
    (Stacks.AlgebraicGeometry.Stack.pointTopology B S hS
      (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS U))
    inferInstance
    (StackPoints.instTopologicalSpace (schemeStack U.left.obj))
    (Stacks.AlgebraicGeometry.Stack.pointsHomeomorphScheme B S hS U)
    (IsHomeomorph.homeomorph _
      (isHomeomorph_stackPointsOfScheme_id U.left.obj))
  have hψ : ∀ y, ψ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r) y) =
      dmFiniteTypeProperStacks.pointOfScheme (schemeStack U.left.obj) WB.left.obj
        (HodgeAtoms.schemeStackMap ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r))
        (Stacks.AlgebraicGeometry.Stack.schemePoint B S hS WB y) := by
    intro y
    have hpt : Stacks.AlgebraicGeometry.Stack.pointsHomeomorphScheme B S hS U
          (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r) y) =
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r
          (Stacks.AlgebraicGeometry.Stack.schemePoint B S hS WB y) := by
      rw [Stacks.AlgebraicGeometry.Stack.pointsHomeomorphScheme_eq_schemePoint]
      have hnat := Stacks.AlgebraicGeometry.Stack.schemePoint_naturality B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r).hom y
      rw [Stacks.AlgebraicGeometry.Stack.schemeMapOfFunctor_schemeFibredCategoryMap] at hnat
      exact hnat
    have hψstep : ψ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r) y) =
        StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack U.left.obj).toSchPseudofunctor)
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r
            (Stacks.AlgebraicGeometry.Stack.schemePoint B S hS WB y)) := by
      show (IsHomeomorph.homeomorph _
          (isHomeomorph_stackPointsOfScheme_id U.left.obj))
        ((Stacks.AlgebraicGeometry.Stack.pointsHomeomorphScheme B S hS U)
          (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r) y)) = _
      rw [IsHomeomorph.homeomorph_apply, hpt]
    rw [hψstep, dmFiniteTypeProperStacks_pointOfScheme, HodgeAtoms.schemeStackMap_def]
    exact (StackPoints.ofScheme_precomp
      (Pseudofunctor.StrongTrans.id (schemeStack U.left.obj).toSchPseudofunctor)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r)
      (Stacks.AlgebraicGeometry.Stack.schemePoint B S hS WB y)).symm
  refine ⟨φ, ψ, ?_⟩
  intro m hm
  exact points_intertwine_of_common_atlas B hS r _ _ _ φ ψ aB a haBsurj haBfst
    haSnd.some hψ hcarry m hm

end HodgeAtoms.Stack.StacksBridge
