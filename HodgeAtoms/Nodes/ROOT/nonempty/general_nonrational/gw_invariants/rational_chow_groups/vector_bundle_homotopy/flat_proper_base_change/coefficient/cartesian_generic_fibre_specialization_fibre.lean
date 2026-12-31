module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_map_dim_eq_closure_univ
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.integral_substack_dimension_eq_natCast
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.proper_morphism_dm_stacks_points_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_t0
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Specializations in `|Z|` over the generic point of `W` that remain over the
generic point of the reduced image stay in that fibre: if `z` lies over `ηW`
along `g'`, `z` specializes to `z'`, and `φ z' = t'` with `t'` over `ηV`, then
`z'` also lies over `ηW`. Step of
`cartesian_generic_fibre_lift_specialization`. -/
@[blueprint "cartesian_generic_fibre_specialization_fibre"]
theorem cartesianGenericFibre_specialization_fibre {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (W : IntegralClosedSubstack X)
    (hV : (Classical.choose (reducedImageFactorization hX hY p hp W)).dimension =
      W.dimension)
    {T : IntegralClosedSubstack Y'}
    {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g)}
    (hZ : IsInverseImageComponent g' W Z)
    (ηW : dmFiniteTypeProperStacks.points W.W.toStack)
    (hηW : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      ηW Set.univ)
    (ηV : dmFiniteTypeProperStacks.points
      (Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStack)
    (hηV : @IsGenericPoint _
      (dmFiniteTypeProperStacks.pointsTopology
        (Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStack)
      ηV Set.univ)
    (eWV : stackPointsMap p.left (W.W.pointsMap ηW) =
      (Classical.choose (reducedImageFactorization hX hY p hp W)).W.pointsMap ηV)
    (φ : dmFiniteTypeProperStacks.points Z.W.toStack →
      dmFiniteTypeProperStacks.points T.W.toStack)
    (hφ : ∀ z, T.W.pointsMap (φ z) =
      stackPointsMap (StackOver.twoFibreProductSnd p g).left (Z.W.pointsMap z))
    (z z' : dmFiniteTypeProperStacks.points Z.W.toStack)
    (hz : stackPointsMap g'.left (Z.W.pointsMap z) = W.W.pointsMap ηW)
    (hspec : @Specializes _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      z z')
    (t' : dmFiniteTypeProperStacks.points T.W.toStack)
    (hz'φ : φ z' = t')
    (ht' : stackPointsMap g.left (T.W.pointsMap t') =
      (Classical.choose (reducedImageFactorization hX hY p hp W)).W.pointsMap ηV) :
    stackPointsMap g'.left (Z.W.pointsMap z') = W.W.pointsMap ηW := by
  classical
  obtain ⟨hWprops, hVprops, factor, hfactorProper, ⟨eFac⟩, hfacDense⟩ :=
    Classical.choose_spec (reducedImageFactorization hX hY p hp W)
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  -- The lift `Z -> W` of `g'`, from `Z` being contained in the inverse image of `W`.
  let φZW : StackInGroupoids.Hom Z.W.toStack X.X :=
    (Z.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp g'.left
  have hφmem : ∀ (Tt : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : Z.W.toStack.toSchPseudofunctor.obj Tt),
      W.W.objects.prop Tt ((φZW.app Tt).toFunctor.obj w) :=
    fun Tt w => isContainedInInverseImage_apply hZ.1 Tt w.obj w.property
  let rlift : StackOver.Hom (Z.W.toStackOver (StackOver.twoFibreProduct p g))
      (W.W.toStackOver X) :=
    Z.W.liftOver W.W g' hφmem
  have hfacZW : rlift.left.vcomp (W.W.inclusionOver X).left = φZW :=
    W.W.lift_comp_inclusion φZW hφmem
  set w' : dmFiniteTypeProperStacks.points W.W.toStack :=
    stackPointsMap rlift.left z' with hw'def
  have hA : W.W.pointsMap w' = stackPointsMap g'.left (Z.W.pointsMap z') := by
    have e1 : stackPointsMap (W.W.inclusionOver X).left
        (stackPointsMap rlift.left z') = stackPointsMap φZW z' :=
      congrFun (stackPointsMap_comp_of_iso rlift.left
        (W.W.inclusionOver X).left φZW (eqToIso hfacZW)) z'
    have e2 : stackPointsMap g'.left
        (stackPointsMap (Z.W.inclusionOver (StackOver.twoFibreProduct p g)).left z')
        = stackPointsMap φZW z' :=
      congrFun (stackPointsMap_comp_of_iso
        (Z.W.inclusionOver (StackOver.twoFibreProduct p g)).left g'.left φZW
        (Iso.refl _)) z'
    rw [hw'def, ← ClosedSubstack.stackPointsMap_inclusionOver X W.W,
      ← ClosedSubstack.stackPointsMap_inclusionOver
        (StackOver.twoFibreProduct p g) Z.W]
    exact e1.trans e2.symm
  have eFac' : (Classical.choose (reducedImageFactorization hX hY p hp W)).W.pointsMap
        (stackPointsMap factor.left w')
      = stackPointsMap p.left (W.W.pointsMap w') := by
    have e1 : stackPointsMap
        ((Classical.choose (reducedImageFactorization hX hY p hp W)).W.inclusionOver
          Y).left (stackPointsMap factor.left w')
        = stackPointsMap ((W.W.inclusionOver X).left.vcomp p.left) w' :=
      congrFun (stackPointsMap_comp_of_iso factor.left _ _ eFac) w'
    have e2 : stackPointsMap p.left
        (stackPointsMap (W.W.inclusionOver X).left w')
        = stackPointsMap ((W.W.inclusionOver X).left.vcomp p.left) w' :=
      congrFun (stackPointsMap_comp_of_iso (W.W.inclusionOver X).left p.left _
        (Iso.refl _)) w'
    rw [← ClosedSubstack.stackPointsMap_inclusionOver Y
      (Classical.choose (reducedImageFactorization hX hY p hp W)).W,
      ← ClosedSubstack.stackPointsMap_inclusionOver X W.W]
    exact e1.trans e2.symm
  have eCart : stackPointsMap p.left (stackPointsMap g'.left (Z.W.pointsMap z'))
      = stackPointsMap g.left (T.W.pointsMap t') := by
    let fstHom : StackInGroupoids.Hom (twoFibreProductStack p.left g.left) X.X :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left
    let sndHom : StackInGroupoids.Hom (twoFibreProductStack p.left g.left) Y'.X :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left
    let zz : dmFiniteTypeProperStacks.points (twoFibreProductStack p.left g.left) :=
      Z.W.pointsMap z'
    have c1 := congrFun (stackPointsMap_comp_of_iso fstHom p.left
      (sndHom.vcomp g.left) (TauCeti.Stack.twoFiberProduct.iso p.left g.left)) zz
    have c2 := congrFun (stackPointsMap_comp_of_iso sndHom g.left
      (sndHom.vcomp g.left) (Iso.refl _)) zz
    simp only [Function.comp_apply] at c1 c2
    have e1 : stackPointsMap p.left (stackPointsMap fstHom zz)
        = stackPointsMap g.left (stackPointsMap sndHom zz) := c1.trans c2.symm
    rw [hg'proj]
    refine e1.trans (congrArg (stackPointsMap g.left) ?_)
    have hsnd : stackPointsMap sndHom zz
        = stackPointsMap (StackOver.twoFibreProductSnd p g).left
          (Z.W.pointsMap z') := rfl
    exact hsnd.trans ((hφ z').symm.trans (congrArg T.W.pointsMap hz'φ))
  have hfacw' : stackPointsMap factor.left w' = ηV := by
    apply ClosedSubstack.pointsMap_injective
      (Classical.choose (reducedImageFactorization hX hY p hp W)).W
    exact eFac'.trans ((congrArg (stackPointsMap p.left) hA).trans (eCart.trans ht'))
  have hcontFac : @Continuous _ _
      (dmFiniteTypeProperStacks.pointsTopology _)
      (dmFiniteTypeProperStacks.pointsTopology _) (stackPointsMap factor.left) := by
    have hchoose : Classical.choose (points_map_continuous factor.left)
        = stackPointsMap factor.left := by
      rw [pointsMaps_choose_eq]
      funext x
      induction x using Quot.ind with
      | _ p =>
        rw [stackPointsMap_mk]
        exact (Classical.choose_spec (stackPoints_map_continuous factor.left)).2 p
    have h := (Classical.choose_spec (points_map_continuous factor.left)).1
    rwa [hchoose] at h
  have hclosedFac : @IsClosedMap _ _
      (dmFiniteTypeProperStacks.pointsTopology _)
      (dmFiniteTypeProperStacks.pointsTopology _) (stackPointsMap factor.left) :=
    isClosedMap_stackPointsMap_of_isProper hWprops hVprops factor hfactorProper
  have hQSV : QuasiSober (dmFiniteTypeProperStacks.points
      (Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStack) :=
    stackPoints_quasiSober
      ((Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStackOver Y)
      hVprops
  have hT0V : T0Space (dmFiniteTypeProperStacks.points
      (Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStack) :=
    integralClosedSubstack_points_t0Space hY
      (Classical.choose (reducedImageFactorization hX hY p hp W))
  obtain ⟨d, hdW⟩ := integralClosedSubstack_dimension_eq_natCast W
  have hdimW : topologicalKrullDim
      (dmFiniteTypeProperStacks.points W.W.toStack) = (d : WithBot ℕ∞) := by
    have h := integralClosedSubstack_points_dimension X W
    rwa [hdW] at h
  have hdimV : topologicalKrullDim (dmFiniteTypeProperStacks.points
      (Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStack)
      = (d : WithBot ℕ∞) := by
    have h := integralClosedSubstack_points_dimension Y
      (Classical.choose (reducedImageFactorization hX hY p hp W))
    rwa [hV, hdW] at h
  have hw'gen : closure ({w'} :
      Set (dmFiniteTypeProperStacks.points W.W.toStack)) = Set.univ :=
    closure_eq_univ_of_isClosedMap_of_dim_eq W.irreducible hQSV hT0V hcontFac
      hclosedFac hdimW hdimV hηV hfacw'
  haveI : T0Space (dmFiniteTypeProperStacks.points W.W.toStack) :=
    integralClosedSubstack_points_t0Space hX W
  have hw'eq : w' = ηW :=
    (show IsGenericPoint w' Set.univ from hw'gen).eq hηW
  exact hA.symm.trans (congrArg W.W.pointsMap hw'eq)

end HodgeAtoms.Stack
