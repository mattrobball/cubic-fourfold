module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.components_dominate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import Mathlib.AlgebraicGeometry.Noetherian

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Under the flat morphism `g`, an inverse-image component `T` dominates `V`:
the image in `|V|` of a generic point of the atlas `A0` lying over the generic
point of `T` is a generic point of `|V|`. Step of
`flatProperChartPullbackAtlas`. -/
@[blueprint "stack_flat_proper_chart_pullback_atlas_a0_v_generic"]
theorem flatProperChartPullbackAtlasA0VGeneric {K : Type u} [Field K]
    {Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (V : IntegralClosedSubstack Y) (T : IntegralClosedSubstack Y')
    (hT : IsInverseImageComponent g V T)
    (A0 : Scheme.{u})
    (p0 : (schemeStack A0).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (V.W.inclusionOver Y).left))
    (a0 : A0)
    (ha0T : IsSubstackGenericPointImage Y'.X T.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A0
        (p0.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
          (V.W.inclusionOver Y).left)) a0)) :
    @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack A0
        (p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
          (V.W.inclusionOver Y).left)) a0) Set.univ := by
  obtain ⟨S, t, x, hz, himage⟩ := ha0T
  let : TopologicalSpace (dmFiniteTypeProperStacks.points T.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let φ : StackInGroupoids.Hom T.W.toStack Y.X := (T.W.inclusionOver Y').left.vcomp g.left
  have hmem : ∀ T' (z : T.W.toStack.toSchPseudofunctor.obj T'),
      V.W.objects.prop T' ((φ.app T').toFunctor.obj z) :=
    fun T' z => isContainedInInverseImage_apply hT.1 T' z.obj z.property
  let r := T.W.liftOver V.W g hmem
  have hfac : r.left.vcomp (V.W.inclusionOver Y).left = φ :=
    V.W.lift_comp_inclusion φ hmem
  obtain ⟨gf, hgc, hgf⟩ := exists_continuous_points_map_mk φ
  have hi' : ∀ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
      V.W.pointsMap (show dmFiniteTypeProperStacks.points V.W.toStack from
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
      (show dmFiniteTypeProperStacks.points Y.X from
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) := fun _ => rfl
  let z : dmFiniteTypeProperStacks.points T.W.toStack :=
    dmFiniteTypeProperStacks.pointOfScheme T.W.toStack S t x
  have hz' : IsGenericPoint z Set.univ := hz
  -- The reduced closure of the image of the generic point contains the image of `T`.
  let C := closure ({gf z} : Set (dmFiniteTypeProperStacks.points Y.X))
  have hC : ∀ x', gf x' ∈ C := by
    intro x'
    have h := image_closure_subset_closure_image (s := {z}) hgc
    rw [Set.image_singleton, hz'.def] at h
    exact h (Set.mem_image_of_mem gf (Set.mem_univ x'))
  obtain ⟨W, hW⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible Y hY C
    isClosed_closure isIrreducible_singleton.closure
  have hZW : IsContainedInInverseImage g.left W.W T.W := by
    refine (isContainedInInverseImage_iff _ _ _).mpr fun T' x' hx' =>
      (inverseImage_prop_iff g.left W.W.objects T' x').mpr ?_
    exact IntegralClosedSubstack.map_mem_of_fieldPoints T φ W.W (fun a =>
      (hW ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩).mpr
        (hgf a ▸ hC (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩))) T' ⟨x', hx'⟩
  obtain ⟨⟨L, hL, a⟩, ha⟩ := Quot.exists_rep (show StackPoints T.W.toStack from z)
  let b := (r.left.app ⟨op L⟩).toFunctor.obj a
  have hb : b.obj = (φ.app ⟨op L⟩).toFunctor.obj a :=
    congrArg (fun ψ : StackInGroupoids.Hom T.W.toStack Y.X =>
      (ψ.app ⟨op L⟩).toFunctor.obj a) hfac
  let v : dmFiniteTypeProperStacks.points V.W.toStack := Quot.mk _ ⟨L, hL, b⟩
  have hv : V.W.pointsMap v = gf z := by
    refine (hi' ⟨L, hL, b⟩).trans ?_
    refine Eq.trans ?_ ((hgf ⟨L, hL, a⟩).symm.trans (congrArg gf ha))
    exact congrArg (fun y => (Quot.mk _ ⟨L, hL, y⟩ : StackPoints Y.X)) hb
  -- The closure is inside the closed image of `V`, so dominance gives the opposite inclusion.
  have hCV : C ⊆ Set.range V.W.pointsMap :=
    closure_minimal (Set.singleton_subset_iff.mpr ⟨v, hv⟩) V.W.pointsMap_isClosed_range
  have hWV : W.W ≤ V.W := by
    refine ClosedSubstack.le_iff.mpr fun T' x' hx' =>
      IntegralClosedSubstack.map_mem_of_fieldPoints W (W.W.inclusionOver Y).left V.W (fun c => ?_) T' ⟨x', hx'⟩
    obtain ⟨q, hq⟩ := hCV ((hW ⟨c.S, c.isSpecOfField, c.x.obj⟩).mp c.x.property)
    obtain ⟨⟨S₁, hS₁, d⟩, hd⟩ := Quot.exists_rep (show StackPoints V.W.toStack from q)
    exact V.W.mem_of_points_eq ⟨c.S, c.isSpecOfField, c.x.obj⟩ ⟨S₁, hS₁, d.obj⟩
      (hq.symm.trans ((congrArg V.W.pointsMap hd.symm).trans (hi' ⟨S₁, hS₁, d⟩))) d.property
  have hZdom : ∀ (W' : ClosedSubstack Y.X), W' ≤ V.W →
      V.W ≤ W' ∨ ¬ IsContainedInInverseImage g.left W' T.W :=
    fun W' hW' => flat_components_dominate hY' hY g hg V T hT W' hW'
  have hVW := (hZdom W.W hWV).resolve_right (fun h => h hZW)
  have hvgen : IsGenericPoint v Set.univ := by
    rw [IsGenericPoint, V.W.pointsMap_embedding.closure_eq_preimage_closure_image,
      Set.image_singleton, hv]
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨⟨S₁, hS₁, d⟩, hd⟩ := Quot.exists_rep (show StackPoints V.W.toStack from q)
    have hq : V.W.pointsMap q ∈ C := by
      rw [(congrArg V.W.pointsMap hd.symm).trans (hi' ⟨S₁, hS₁, d⟩)]
      exact (hW ⟨S₁, hS₁, d.obj⟩).mp (ClosedSubstack.le_iff.mp hVW _ _ d.property)
    exact hq
  have hveq : v = dmFiniteTypeProperStacks.pointOfScheme V.W.toStack A0
      (p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
        (V.W.inclusionOver Y).left)) a0 := by
    apply V.W.pointsMap_injective
    rw [hv]
    have hinclV : stackPointsMap (V.W.inclusionOver Y).left = V.W.pointsMap :=
      ClosedSubstack.stackPointsMap_inclusionOver Y V.W
    have hgfz : gf z = stackPointsMap φ z := by
      have h1 : gf z = gf (show StackPoints T.W.toStack from Quot.mk _ ⟨L, hL, a⟩) :=
        congrArg gf ha.symm
      rw [h1, hgf ⟨L, hL, a⟩, ← stackPointsMap_mk φ L hL a, ha]
    have hptPfst : stackPointsMap
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left (V.W.inclusionOver Y).left)
          (StackPoints.ofScheme (X := twoFibreProductStack g.left (V.W.inclusionOver Y).left) p0 a0) =
        dmFiniteTypeProperStacks.pointOfScheme Y'.X A0
          (p0.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
            (V.W.inclusionOver Y).left)) a0 :=
      (@stackPointsMap_ofScheme_comp (twoFibreProductStack g.left (V.W.inclusionOver Y).left)
        Y'.X A0 p0
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left (V.W.inclusionOver Y).left)
        a0).trans (dmFiniteTypeProperStacks_pointOfScheme _ a0).symm
    have hptPsnd : stackPointsMap
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left (V.W.inclusionOver Y).left)
          (StackPoints.ofScheme (X := twoFibreProductStack g.left (V.W.inclusionOver Y).left) p0 a0) =
        dmFiniteTypeProperStacks.pointOfScheme V.W.toStack A0
          (p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
            (V.W.inclusionOver Y).left)) a0 :=
      (@stackPointsMap_ofScheme_comp (twoFibreProductStack g.left (V.W.inclusionOver Y).left)
        V.W.toStack A0 p0
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left (V.W.inclusionOver Y).left)
        a0).trans (dmFiniteTypeProperStacks_pointOfScheme _ a0).symm
    have himage' : StackPoints.ofScheme (t.vcomp (T.W.inclusionOver Y').left) x =
        dmFiniteTypeProperStacks.pointOfScheme Y'.X A0
          (p0.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
            (V.W.inclusionOver Y).left)) a0 := himage
    have hprobe : stackPointsMap g.left ∘ stackPointsMap (T.W.inclusionOver Y').left =
        stackPointsMap ((T.W.inclusionOver Y').left.vcomp g.left) :=
      stackPointsMap_comp_of_iso _ _ _ (Iso.refl _)
    have hstep2 : stackPointsMap φ z =
        stackPointsMap g.left (stackPointsMap (T.W.inclusionOver Y').left z) :=
      (congrFun hprobe z).symm
    have hs3 : stackPointsMap g.left (stackPointsMap (T.W.inclusionOver Y').left z) =
        stackPointsMap g.left (dmFiniteTypeProperStacks.pointOfScheme Y'.X A0
          (p0.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
            (V.W.inclusionOver Y).left)) a0) :=
      congrArg (stackPointsMap g.left)
        ((stackPointsMap_ofScheme_comp t (T.W.inclusionOver Y').left x).trans himage')
    have hs4 : stackPointsMap g.left (dmFiniteTypeProperStacks.pointOfScheme Y'.X A0
          (p0.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
            (V.W.inclusionOver Y).left)) a0) =
        stackPointsMap g.left (stackPointsMap
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left (V.W.inclusionOver Y).left)
          (StackPoints.ofScheme (X := twoFibreProductStack g.left (V.W.inclusionOver Y).left) p0 a0)) := by
      rw [hptPfst]
    let fstHom : StackInGroupoids.Hom
        (twoFibreProductStack g.left (V.W.inclusionOver Y).left) Y'.X :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left (V.W.inclusionOver Y).left
    let sndHom : StackInGroupoids.Hom
        (twoFibreProductStack g.left (V.W.inclusionOver Y).left) V.W.toStack :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left (V.W.inclusionOver Y).left
    have hcompfst : stackPointsMap g.left ∘ stackPointsMap fstHom =
        stackPointsMap (sndHom.vcomp (V.W.inclusionOver Y).left) :=
      @stackPointsMap_comp_of_iso (twoFibreProductStack g.left (V.W.inclusionOver Y).left)
        Y'.X Y.X fstHom g.left (sndHom.vcomp (V.W.inclusionOver Y).left)
        (TauCeti.Stack.twoFiberProduct.iso g.left (V.W.inclusionOver Y).left)
    have hs5 : stackPointsMap g.left (stackPointsMap
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left (V.W.inclusionOver Y).left)
          (StackPoints.ofScheme (X := twoFibreProductStack g.left (V.W.inclusionOver Y).left) p0 a0)) =
        stackPointsMap ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
            (V.W.inclusionOver Y).left).vcomp (V.W.inclusionOver Y).left)
          (StackPoints.ofScheme (X := twoFibreProductStack g.left (V.W.inclusionOver Y).left) p0 a0) :=
      congrFun hcompfst _
    have hcompsnd : stackPointsMap (V.W.inclusionOver Y).left ∘ stackPointsMap sndHom =
        stackPointsMap (sndHom.vcomp (V.W.inclusionOver Y).left) :=
      @stackPointsMap_comp_of_iso (twoFibreProductStack g.left (V.W.inclusionOver Y).left)
        V.W.toStack Y.X sndHom (V.W.inclusionOver Y).left
        (sndHom.vcomp (V.W.inclusionOver Y).left) (Iso.refl _)
    have hs6 : stackPointsMap ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
            (V.W.inclusionOver Y).left).vcomp (V.W.inclusionOver Y).left)
          (StackPoints.ofScheme (X := twoFibreProductStack g.left (V.W.inclusionOver Y).left) p0 a0) =
        stackPointsMap (V.W.inclusionOver Y).left (stackPointsMap
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left (V.W.inclusionOver Y).left)
          (StackPoints.ofScheme (X := twoFibreProductStack g.left (V.W.inclusionOver Y).left) p0 a0)) :=
      (congrFun hcompsnd _).symm
    have hs7 : stackPointsMap (V.W.inclusionOver Y).left (stackPointsMap
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left (V.W.inclusionOver Y).left)
          (StackPoints.ofScheme (X := twoFibreProductStack g.left (V.W.inclusionOver Y).left) p0 a0)) =
        stackPointsMap (V.W.inclusionOver Y).left
          (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack A0
            (p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
              (V.W.inclusionOver Y).left)) a0) := by
      rw [hptPsnd]
    have hs8 : stackPointsMap (V.W.inclusionOver Y).left
          (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack A0
            (p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
              (V.W.inclusionOver Y).left)) a0) =
        V.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack A0
          (p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
            (V.W.inclusionOver Y).left)) a0) :=
      congrFun hinclV _
    exact hgfz.trans (hstep2.trans (hs3.trans (hs4.trans (hs5.trans (hs6.trans (hs7.trans hs8))))))
  rw [← hveq]
  exact hvgen

end HodgeAtoms.Stack
