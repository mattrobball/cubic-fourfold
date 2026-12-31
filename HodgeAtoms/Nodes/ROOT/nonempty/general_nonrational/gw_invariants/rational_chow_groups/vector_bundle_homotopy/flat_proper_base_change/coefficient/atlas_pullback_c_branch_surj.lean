module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_pullback_hit
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.components_dominate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_component_generic_witness
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.common_field_points_iso_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api.finitePointFiberDegree_eq_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import StacksFrontier.AlgebraicGeometry.Groupoids.Slicing.SourceFiberIdentity
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.def.chow.stack_closed_substack_mem_of_reduced_points.point_compatibility
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.def.stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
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
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Every inverse-image component `Z` of `W` along `g'` whose reduced
image under the second projection is `T` occurs as `branch x` for a point
`x` of the fibre `C_a`, in `flatProperAtlasPullbackCChart`: the generic
point of `Z` is hit by `pC` at a point of `C` over `a` (it lies over the
generic point of `T`, and `a` is the unique such point of `A`). Here
`rC` is assumed coherent (`hrCoh`): it is the lift to the 2-fibre
product of `ψ;aW;inclW` and `f;rA` with 2-cell built from the `q/p`
compatibility on `W`, an isomorphism `aW ≅ ρ;aH`, the 2-cell of the
pasted 2-Cartesian square `(ψρ, f)` over `(aH;q, φ;aV)`, and the
inverse of `rA;g ≅ φ;aV;inclV`; the separate projection compatibilities
alone do not tie `rC` to that 2-cell. Step of
`stack_flat_proper_atlas_pullback_c_chart`. -/
@[blueprint "stack_flat_proper_atlas_pullback_c_branch_surj"]
theorem flatProperAtlasPullbackCBranchSurj {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hg' : IsFlatMorphismDMStacks g'.left)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (k l : ℤ)
    (W : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (T : {T : IntegralClosedSubstack Y' //
      T.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l})
    (V : IntegralClosedSubstack Y)
    (hT : IsInverseImageComponent g V T.1)
    (q : StackOver.Hom (W.1.W.toStackOver X) (V.W.toStackOver Y))
    (hqfac : Nonempty (((show W.1.W.toStack.toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor from q.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V.W.inclusionOver Y).left)) ≅
      ((show W.1.W.toStack.toSchPseudofunctor ⟶
        X.X.toSchPseudofunctor from
          (W.1.W.inclusionOver X).left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left))))
    (U_W U_V : Scheme.{u}) (h : U_W ⟶ U_V) (hf : IsFinite h) (hfl : Flat h)
    (e : ℕ)
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.1.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (hred : AlgebraicGeometry.IsReduced U_W) (hint : AlgebraicGeometry.IsIntegral U_V)
    (hgenV : ∀ η : U_V, η ∈ genericPoints U_V →
      IsSubstackGenericPointImage Y.X V.W
        (dmFiniteTypeProperStacks.pointOfScheme Y.X U_V
          (aV.vcomp (V.W.inclusionOver Y).left) η))
    (hgenW : ∀ η : U_W, η ∈ genericPoints U_W → h η ∈ genericPoints U_V →
      IsSubstackGenericPointImage X.X W.1.W
        (dmFiniteTypeProperStacks.pointOfScheme X.X U_W
          (aW.vcomp (W.1.W.inclusionOver X).left) η))
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (haW : IsRepresentableWith (HoldsViaSome @Etale) aW)
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U_W).toSchPseudofunctor)
        (G := V.W.toStack.toSchPseudofunctor))
      (aW.vcomp q.left)
      ((HodgeAtoms.schemeStackMap h).vcomp aV)))
    (hdegW : ∀ (F' : Type u) [Field F']
      (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) W.1.W.toStack),
      closure {StackPoints.ofScheme t (IsLocalRing.closedPoint F')} = Set.univ →
      finitePointFiberDegree aW t = e)
    (h0e : 0 < e)
    (H : Scheme.{u}) (aH : StackInGroupoids.Hom (schemeStack H) W.1.W.toStack)
    (ρ : U_W ⟶ H) (m : ℕ) (hm : 0 < m)
    (haH : IsRepresentableWith (HoldsViaSome @Etale) aH)
    (hdegH : ∀ (F' : Type u) [Field F']
      (uH : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) W.1.W.toStack),
      closure {StackPoints.ofScheme uH (IsLocalRing.closedPoint F')} = Set.univ →
      finitePointFiberDegree aH uH = m)
    (hρ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack U_W).toSchPseudofunctor)
      (G := W.1.W.toStack.toSchPseudofunctor))
      aW ((HodgeAtoms.schemeStackMap ρ).vcomp aH)))
    (hfull : IsTwoCartesian (HodgeAtoms.schemeStackMap ρ) (HodgeAtoms.schemeStackMap h)
      (aH.vcomp q.left) aV) 
    (A : Scheme.{u}) (hAnoeth : IsLocallyNoetherian A) (a : A)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (b : U_V) (φ : A ⟶ U_V) (t : ℕ)
    (pA : (schemeStack A).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (V.W.inclusionOver Y).left))
    (hpt : 0 < t)
    (hpA : IsRepresentableWith (HoldsViaSome @Etale) pA)
    (hrAiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
      rA (pA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
        (V.W.inclusionOver Y).left))))
    (haGen : a ∈ genericPoints A)
    (haUnique : ∀ a' : A, IsSubstackGenericPointImage Y'.X T.1.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a') → a' = a)
    (hbGen : b ∈ genericPoints U_V)
    (hφFlat : Flat φ)
    (hφa : φ a = b)
    (hrAcomp : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor)
        (G := Y.X.toSchPseudofunctor))
      (rA.vcomp g.left)
      ((HodgeAtoms.schemeStackMap φ).vcomp
        (aV.vcomp (V.W.inclusionOver Y).left))))
    (hTgenA : IsSubstackGenericPointImage Y'.X T.1.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a))
    (hVgenb : IsSubstackGenericPointImage Y.X V.W
      (dmFiniteTypeProperStacks.pointOfScheme Y.X U_V
        (aV.vcomp (V.W.inclusionOver Y).left) b))
    (hdegt : finitePointFiberDegree rA
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) = t)    (C : Scheme.{u}) (hCnoeth : IsLocallyNoetherian C) (f : C ⟶ A) (ψ : C ⟶ U_W)
    (hpull : CategoryTheory.IsPullback ψ f h φ)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (pC : (schemeStack C).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g'.left (W.1.W.inclusionOver X).left))
    (hpC : IsRepresentableWith (HoldsViaSome @Etale) pC)
    (hrCfst : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      rC (pC.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g'.left
        (W.1.W.inclusionOver X).left))))
    (hrCg' : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := X.X.toSchPseudofunctor))
      (rC.vcomp g'.left)
      ((HodgeAtoms.schemeStackMap ψ).vcomp
        (aW.vcomp (W.1.W.inclusionOver X).left))))
    (hgenC : ∀ x : f.fiber a, f.fiberι a x ∈ genericPoints C)
    (hgenψ : ∀ x : f.fiber a, ψ (f.fiberι a x) ∈ genericPoints U_W)
    (hrCsnd : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA)))
    (hrCoh : ∃ (hqiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := W.1.W.toStack.toSchPseudofunctor)
          (G := Y.X.toSchPseudofunctor))
        (q.left.vcomp (V.W.inclusionOver Y).left)
        ((W.1.W.inclusionOver X).left.vcomp p.left))
      (hρiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack U_W).toSchPseudofunctor)
          (G := W.1.W.toStack.toSchPseudofunctor))
        aW ((HodgeAtoms.schemeStackMap ρ).vcomp aH))
      (hriso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack A).toSchPseudofunctor)
          (G := Y.X.toSchPseudofunctor))
        (rA.vcomp g.left)
        ((HodgeAtoms.schemeStackMap φ).vcomp
          (aV.vcomp (V.W.inclusionOver Y).left)))
      (sq : TwoCartesianSquareAt (aH.vcomp q.left)
        ((HodgeAtoms.schemeStackMap φ).vcomp aV)
        ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
        (HodgeAtoms.schemeStackMap f)),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack C).toSchPseudofunctor)
          (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
        rC (TauCeti.Stack.twoFiberProduct.lift p.left g.left
          ((HodgeAtoms.schemeStackMap ψ).vcomp
            (aW.vcomp (W.1.W.inclusionOver X).left))
          ((HodgeAtoms.schemeStackMap f).vcomp rA)
          ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
                (W.1.W.inclusionOver X).left).symm p.left) ≪≫
            (Pseudofunctor.StrongTrans.associator
              ((HodgeAtoms.schemeStackMap ψ).vcomp aW)
              (W.1.W.inclusionOver X).left p.left) ≪≫
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
              ((HodgeAtoms.schemeStackMap ψ).vcomp aW) hqiso.symm) ≪≫
            (Pseudofunctor.StrongTrans.associator
              ((HodgeAtoms.schemeStackMap ψ).vcomp aW) q.left
              (V.W.inclusionOver Y).left).symm ≪≫
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap ψ) hρiso) q.left) ≪≫
                (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                    ((HodgeAtoms.schemeStackMap ρ).vcomp aH) q.left ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap ψ)
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
                      aH q.left)) ≪≫
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                    (HodgeAtoms.schemeStackMap ρ) (aH.vcomp q.left)).symm))
              (V.W.inclusionOver Y).left) ≪≫
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq.comm
              (V.W.inclusionOver Y).left) ≪≫
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f)
              ((HodgeAtoms.schemeStackMap φ).vcomp aV) (V.W.inclusionOver Y).left) ≪≫
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
              (HodgeAtoms.schemeStackMap f)
              (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
                (V.W.inclusionOver Y).left)) ≪≫
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
              (HodgeAtoms.schemeStackMap f) hriso.symm) ≪≫
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f) rA
              g.left).symm))))
    (branch : f.fiber a →
      {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        IsInverseImageComponent g' W.1 Z})
    (hbranch : ∀ x : f.fiber a, IsSubstackGenericPointImage
      (StackOver.twoFibreProduct p g).X (branch x).1.W
        (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C rC
          (f.fiberι a x)))
    :
    ∀ Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        IsInverseImageComponent g' W.1 Z},
      Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z.1) = T.1 → ∃ x, branch x = Z := by
  classical
  intro Z hZred
  have hpt_ofScheme : ∀ {G : StackInGroupoids.{u}} {S : Scheme.{u}}
      (m : (schemeStack S).toSchPseudofunctor.StrongTrans G.toSchPseudofunctor) (s : S),
      dmFiniteTypeProperStacks.pointOfScheme G S m s =
      (show dmFiniteTypeProperStacks.points G from
        Quot.mk _ ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (m.app (.mk (op (Spec (S.residueField s))))).toFunctor.obj
            ⟨⟨S.fromSpecResidueField s⟩⟩⟩) := by
    intro G S m s
    refine Quot.sound ⟨Spec (S.residueField s),
      ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (G.toSchPseudofunctor.mapId _)).app _ ≪≫
      (Cat.Hom.toNatIso (m.naturality (S.fromSpecResidueField s).op.toLoc)).symm.app ⟨⟨𝟙 S⟩⟩ ≪≫
      (Cat.Hom.toNatIso (G.toSchPseudofunctor.mapId _)).symm.app _
  have hcoh : ∀ {Q R : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom Q R)
      (U : Scheme.{u}) (g : StackInGroupoids.Hom (schemeStack U) Q) (y : U),
      stackPointsMap φ (dmFiniteTypeProperStacks.pointOfScheme Q U g y) =
        dmFiniteTypeProperStacks.pointOfScheme R U (g.vcomp φ) y := by
    intro Q R φ U g y
    have hstk : stackPointsMap φ (dmFiniteTypeProperStacks.pointOfScheme Q U g y) =
        Quot.mk _ ⟨Spec (U.residueField y),
          ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (φ.app (.mk (op (Spec (U.residueField y))))).toFunctor.obj
            ((Q.toSchPseudofunctor.map (U.fromSpecResidueField y).op.toLoc).toFunctor.obj
              ((g.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩))⟩ :=
      stackPointsMap_mk φ _ _ _
    rw [hstk]
    refine Quot.sound ⟨Spec (U.residueField y),
      ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (R.toSchPseudofunctor.mapId
        (.mk (op (Spec (U.residueField y)))))).app _ ≪≫
      (Cat.Hom.toNatIso (φ.naturality (U.fromSpecResidueField y).op.toLoc)).app _ ≪≫
      (Cat.Hom.toNatIso (R.toSchPseudofunctor.mapId
        (.mk (op (Spec (U.residueField y)))))).symm.app _
  have hpointsMap : ∀ {B : Scheme.{u}} {Y : StackOver B} (W : ClosedSubstack Y.X)
      (U : Scheme.{u}) (g : StackInGroupoids.Hom (schemeStack U) W.toStack) (y : U),
      W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.toStack U g y) =
        dmFiniteTypeProperStacks.pointOfScheme Y.X U (g.vcomp (W.inclusionOver Y).left) y := by
    intro B Y W U g y
    rw [hpt_ofScheme, hpt_ofScheme]
    rfl
  have hpointsMap_eq : ∀ {B : Scheme.{u}} {Y : StackOver B} (W : ClosedSubstack Y.X),
      W.pointsMap = stackPointsMap (W.inclusionOver Y).left := by
    intro B Y W
    funext q
    induction q using Quot.ind with
    | mk a =>
      obtain ⟨S, hS, x⟩ := a
      have h1 : W.pointsMap (Quot.mk _ ⟨S, hS, x⟩) = Quot.mk _ ⟨S, hS, x.obj⟩ := rfl
      exact h1.trans (stackPointsMap_mk (W.inclusionOver Y).left S hS x).symm
  -- Dominance: a flat inverse-image component's generic point maps to the
  -- generic point of the target integral closed substack.
  have hdom : ∀ {X₁ X₂ : StackOver (Spec (CommRingCat.of K))}
      (hX₁ : IsDeligneMumford X₁.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X₁ ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X₁)
      (hX₂ : IsDeligneMumford X₂.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X₂ ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X₂)
      (f : StackOver.Hom X₁ X₂) (hf : IsFlatMorphismDMStacks f.left)
      (V : IntegralClosedSubstack X₂) (Zc : IntegralClosedSubstack X₁)
      (hZc : IsInverseImageComponent f V Zc)
      (ℓ : StackInGroupoids.Hom Zc.W.toStack V.W.toStack)
      (eℓ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := Zc.W.toStack.toSchPseudofunctor) (G := X₂.X.toSchPseudofunctor))
        (ℓ.vcomp (V.W.inclusionOver X₂).left)
        ((Zc.W.inclusionOver X₁).left.vcomp f.left)))
      (η : dmFiniteTypeProperStacks.points Zc.W.toStack)
      (hη : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Zc.W.toStack)
        η Set.univ),
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (stackPointsMap ℓ η) Set.univ := by
    intro X₁ X₂ hX₁ hX₂ f hf V Zc hZc ℓ eℓ η hη
    obtain ⟨eℓ⟩ := eℓ
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Zc.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Zc.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points X₁.X) :=
      dmFiniteTypeProperStacks.pointsTopology X₁.X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points X₂.X) :=
      dmFiniteTypeProperStacks.pointsTopology X₂.X
    set ηV : dmFiniteTypeProperStacks.points V.W.toStack :=
      stackPointsMap ℓ η with hηVdef
    obtain ⟨φpts, hφcont, hφmk⟩ := exists_continuous_points_map_mk ℓ
    have hφeq : φpts = stackPointsMap ℓ := by
      funext q
      induction q using Quot.ind with
      | mk a =>
        obtain ⟨S, hS, y⟩ := a
        exact (hφmk ⟨S, hS, y⟩).trans (stackPointsMap_mk ℓ S hS y).symm
    obtain ⟨W', hW'⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible X₂ hX₂
      (closure {V.W.pointsMap ηV}) isClosed_closure isIrreducible_singleton.closure
    have hW'le : W'.W ≤ V.W := by
      rw [ClosedSubstack.le_iff]
      intro T x hx
      refine IntegralClosedSubstack.map_mem_of_fieldPoints W'
        (W'.W.inclusionOver X₂).left V.W (fun a => ?_) T ⟨x, hx⟩
      have hsub1 : ({V.W.pointsMap ηV} : Set (dmFiniteTypeProperStacks.points X₂.X)) ⊆
          Set.range V.W.pointsMap :=
        Set.singleton_subset_iff.mpr ⟨ηV, rfl⟩
      have hmem : (show dmFiniteTypeProperStacks.points X₂.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈ Set.range V.W.pointsMap :=
        closure_minimal hsub1
          V.W.pointsMap_isClosed_range ((hW' ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp
            a.x.property)
      obtain ⟨qb, hqb⟩ := hmem
      obtain ⟨b, hb⟩ := Quot.exists_rep qb
      have hmk2 : V.W.pointsMap qb =
          (show dmFiniteTypeProperStacks.points X₂.X from
            Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) := by
        rw [← hb]; rfl
      exact ClosedSubstack.mem_of_points_eq V.W ⟨a.S, a.isSpecOfField, a.x.obj⟩
        ⟨b.S, b.isSpecOfField, b.x.obj⟩ (hqb.symm.trans hmk2) b.x.property
    have hcontained : IsContainedInInverseImage f.left W'.W Zc.W := by
      refine (isContainedInInverseImage_iff f.left W'.W Zc.W).mpr ?_
      intro T w hw
      refine (inverseImage_prop_iff f.left W'.W.objects T w).mpr ?_
      refine (W'.W.mem_inverseImage_iff f.left T w).mp ?_
      refine IntegralClosedSubstack.map_mem_of_fieldPoints Zc
        (Zc.W.inclusionOver X₁).left
        (W'.W.inverseImage f.left) (fun a => ?_) T ⟨w, hw⟩
      refine (W'.W.mem_inverseImage_iff f.left ⟨op a.S⟩ _).mpr ?_
      refine (hW' ⟨a.S, a.isSpecOfField,
        (f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩).mpr ?_
      have hpt : (show dmFiniteTypeProperStacks.points X₂.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩) =
          V.W.pointsMap (stackPointsMap ℓ
            (show dmFiniteTypeProperStacks.points Zc.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) := by
        have hcomp := congrFun (stackPointsMap_comp_of_iso ℓ (V.W.inclusionOver X₂).left
          ((Zc.W.inclusionOver X₁).left.vcomp f.left) eℓ)
          (show dmFiniteTypeProperStacks.points Zc.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)
        have hcomp2 := congrFun (stackPointsMap_comp_of_iso
          (Zc.W.inclusionOver X₁).left f.left
          ((Zc.W.inclusionOver X₁).left.vcomp f.left) (Iso.refl _))
          (show dmFiniteTypeProperStacks.points Zc.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)
        have e1 : (show dmFiniteTypeProperStacks.points X₂.X from
              Quot.mk _ ⟨a.S, a.isSpecOfField,
                (f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩) =
            stackPointsMap f.left (show dmFiniteTypeProperStacks.points X₁.X from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) :=
          (stackPointsMap_mk f.left a.S a.isSpecOfField a.x.obj).symm
        have e2 : (show dmFiniteTypeProperStacks.points X₁.X from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) =
            stackPointsMap (Zc.W.inclusionOver X₁).left
              (show dmFiniteTypeProperStacks.points Zc.W.toStack from
                Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) :=
          (stackPointsMap_mk (Zc.W.inclusionOver X₁).left a.S a.isSpecOfField a.x).symm
        have e4 : stackPointsMap f.left (stackPointsMap (Zc.W.inclusionOver X₁).left
              (show dmFiniteTypeProperStacks.points Zc.W.toStack from
                Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) =
            stackPointsMap ((Zc.W.inclusionOver X₁).left.vcomp f.left)
              (show dmFiniteTypeProperStacks.points Zc.W.toStack from
                Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) := hcomp2
        have e6 : V.W.pointsMap (stackPointsMap ℓ
              (show dmFiniteTypeProperStacks.points Zc.W.toStack from
                Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) =
            stackPointsMap (V.W.inclusionOver X₂).left (stackPointsMap ℓ
              (show dmFiniteTypeProperStacks.points Zc.W.toStack from
                Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) :=
          congrFun (hpointsMap_eq V.W) _
        exact e1.trans ((congrArg (stackPointsMap f.left) e2).trans
          (e4.trans (hcomp.symm.trans e6.symm)))
      rw [hpt]
      have hmem1 : (show dmFiniteTypeProperStacks.points Zc.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ closure ({η} :
            Set (dmFiniteTypeProperStacks.points Zc.W.toStack)) := by
        rw [hη.def]; exact Set.mem_univ _
      have hmem2 : stackPointsMap ℓ (show dmFiniteTypeProperStacks.points Zc.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ closure ({ηV} :
            Set (dmFiniteTypeProperStacks.points V.W.toStack)) := by
        have h := image_closure_subset_closure_image hφcont
          (Set.mem_image_of_mem φpts hmem1)
        rw [Set.image_singleton] at h
        have h2 : φpts (show dmFiniteTypeProperStacks.points Zc.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
            stackPointsMap ℓ (show dmFiniteTypeProperStacks.points Zc.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) := by
          rw [hφeq]
        have h3 : φpts η = ηV := by rw [hφeq]
        rwa [h2, h3] at h
      have hmem3 := image_closure_subset_closure_image V.W.pointsMap_embedding.continuous
        (Set.mem_image_of_mem _ hmem2)
      rwa [Set.image_singleton] at hmem3
    have hle2 : V.W ≤ W'.W := by
      rcases flat_components_dominate hX₁ hX₂ f hf V Zc hZc W'.W hW'le with h | h
      · exact h
      · exact absurd hcontained h
    have hWeq : W'.W = V.W := le_antisymm hW'le hle2
    show closure {ηV} = Set.univ
    apply Set.eq_univ_of_forall
    intro y
    have hrange : Set.range V.W.pointsMap = Set.range W'.W.pointsMap := by
      rw [hWeq]
    have hsub : Set.range W'.W.pointsMap ⊆ closure {V.W.pointsMap ηV} := by
      rintro _ ⟨q, rfl⟩
      obtain ⟨b, rfl⟩ := Quot.exists_rep q
      exact (hW' ⟨b.S, b.isSpecOfField, b.x.obj⟩).mp b.x.property
    have hyS : V.W.pointsMap y ∈ closure {V.W.pointsMap ηV} := by
      rw [← hrange] at hsub
      exact hsub ⟨y, rfl⟩
    have hclosed : closure {V.W.pointsMap ηV} ⊆
        V.W.pointsMap '' closure ({ηV} :
          Set (dmFiniteTypeProperStacks.points V.W.toStack)) :=
      closure_minimal (by
        rw [← Set.image_singleton]
        exact Set.image_subset_iff.mpr (fun x hx => Set.mem_image_of_mem _ (subset_closure hx)))
        (V.W.pointsMap_embedding.toIsInducing.isClosedMap
          V.W.pointsMap_isClosed_range _ isClosed_closure)
    obtain ⟨z, hz, hzy⟩ := hclosed hyS
    have hzy' : z = y := V.W.pointsMap_embedding.injective hzy
    rwa [hzy'] at hz
  -- The generic point of `Z`, its scheme witness, and its two images.
  obtain ⟨ηZ0, hηZ0⟩ := integral_points_generic Z.1
  set ξZ : dmFiniteTypeProperStacks.points (StackOver.twoFibreProduct p g).X :=
    Z.1.W.pointsMap ηZ0 with hξZdef
  have transfer : ∀ {B : Scheme.{u}} {S : StackOver B} (Zc : IntegralClosedSubstack S)
      (pt : dmFiniteTypeProperStacks.points Zc.W.toStack),
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Zc.W.toStack) pt Set.univ →
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology S.X)
        (Zc.W.pointsMap pt) (Set.range Zc.W.pointsMap) := by
    intro B S Zc pt hpt
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Zc.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Zc.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points S.X) :=
      dmFiniteTypeProperStacks.pointsTopology S.X
    have hcont : Continuous Zc.W.pointsMap := Zc.W.pointsMap_embedding.continuous
    show closure {Zc.W.pointsMap pt} = Set.range Zc.W.pointsMap
    apply Set.Subset.antisymm
    · exact closure_minimal (Set.singleton_subset_iff.mpr ⟨pt, rfl⟩)
        Zc.W.pointsMap_isClosed_range
    · have himg : Set.range Zc.W.pointsMap =
          Zc.W.pointsMap '' closure ({pt} : Set (dmFiniteTypeProperStacks.points Zc.W.toStack)) := by
        rw [hpt.def, Set.image_univ]
      rw [himg]
      have himgcl := image_closure_subset_closure_image (s := ({pt} :
        Set (dmFiniteTypeProperStacks.points Zc.W.toStack))) hcont
      rwa [Set.image_singleton] at himgcl
  have hξZgen : IsSubstackGenericPointImage (StackOver.twoFibreProduct p g).X Z.1.W ξZ :=
    isSubstackGenericPointImage_of_isGenericPoint_range_pointsMap Z.1 ξZ
      (transfer Z.1 ηZ0 hηZ0)
  obtain ⟨SZ, tZ, sZ, hsZgen, hsZeq⟩ := hξZgen
  have hsZeq' : dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X SZ
        (tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) sZ = ξZ := hsZeq
  -- The lift of `Z` to `W` along `g'`, and the resulting generic point of `W`.
  obtain ⟨ℓZ, ⟨eℓZ⟩⟩ : ∃ (ℓ : StackInGroupoids.Hom Z.1.W.toStack W.1.W.toStack),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := Z.1.W.toStack.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (ℓ.vcomp (W.1.W.inclusionOver X).left)
        ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp g'.left)) := by
    have hcont := Z.2.isContainedInInverseImage g' W.1 Z.1
    have hprop : ∀ (Tloc : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : Z.1.W.toStack.toSchPseudofunctor.obj Tloc),
        W.1.W.objects.prop Tloc
          ((((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
            g'.left).app Tloc).toFunctor.obj w) :=
      fun Tloc w => isContainedInInverseImage_apply hcont Tloc w.1 w.2
    refine ⟨W.1.W.lift ((Z.1.W.inclusionOver
      (StackOver.twoFibreProduct p g)).left.vcomp g'.left) hprop, ⟨?_⟩⟩
    have hEq : (W.1.W.lift ((Z.1.W.inclusionOver
        (StackOver.twoFibreProduct p g)).left.vcomp g'.left) hprop).vcomp
        (W.1.W.inclusionOver X).left =
        (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp g'.left :=
      ClosedSubstack.lift_comp_inclusion W.1.W _ hprop
    letI : Category (Pseudofunctor.StrongTrans Z.1.W.toStack.toSchPseudofunctor
        X.X.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    exact Eq.ndrec (motive := fun z => @Iso _ Pseudofunctor.StrongTrans.homCategory z
      ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp g'.left))
      (Iso.refl _) hEq.symm
  set ηW : dmFiniteTypeProperStacks.points W.1.W.toStack :=
    stackPointsMap ℓZ
      (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack SZ tZ sZ) with hηWdef
  have hηWgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.1.W.toStack)
      ηW Set.univ :=
    hdom hX' hX g' hg' W.1 Z.1 Z.2 ℓZ ⟨eℓZ⟩ _ hsZgen
  have hηW_X : W.1.W.pointsMap ηW =
      stackPointsMap g'.left ξZ := by
    have hcomp : stackPointsMap (W.1.W.inclusionOver X).left ηW =
        stackPointsMap ((Z.1.W.inclusionOver
          (StackOver.twoFibreProduct p g)).left.vcomp g'.left)
          (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack SZ tZ sZ) :=
      congrFun (stackPointsMap_comp_of_iso ℓZ (W.1.W.inclusionOver X).left
        ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp g'.left) eℓZ)
        (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack SZ tZ sZ)
    have hcomp2 : stackPointsMap g'.left (stackPointsMap
          (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
          (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack SZ tZ sZ)) =
        stackPointsMap ((Z.1.W.inclusionOver
          (StackOver.twoFibreProduct p g)).left.vcomp g'.left)
          (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack SZ tZ sZ) :=
      congrFun (stackPointsMap_comp_of_iso
        (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left g'.left
        ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp g'.left) (Iso.refl _))
        (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack SZ tZ sZ)
    have hstep1 : W.1.W.pointsMap ηW =
        stackPointsMap (W.1.W.inclusionOver X).left ηW := by
      rw [hpointsMap_eq]
    have hstep4 : stackPointsMap g'.left (stackPointsMap
          (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
          (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack SZ tZ sZ)) =
        stackPointsMap g'.left ξZ := by
      rw [← hpointsMap_eq Z.1.W, hpointsMap Z.1.W SZ tZ sZ, hsZeq']
    exact hstep1.trans (hcomp.trans (hcomp2.symm.trans hstep4))
  -- The reduced-image factorisation map `Z → T`, and the generic point of `T`.
  set VZ : IntegralClosedSubstack Y' :=
    Classical.choose (reducedImageFactorization hX' hY'
      (StackOver.twoFibreProductSnd p g) hp' Z.1) with hVZdef
  have hVZT : VZ = T.1 := hZred
  obtain ⟨hWZ, hVZp, factor, hfacP, hfacComm, hfacDense⟩ :=
    Classical.choose_spec (reducedImageFactorization hX' hY'
      (StackOver.twoFibreProductSnd p g) hp' Z.1)
  obtain ⟨eFac⟩ := hfacComm
  set ηZ : dmFiniteTypeProperStacks.points Z.1.W.toStack :=
    dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack SZ tZ sZ with hηZdef
  obtain ⟨φpts, hφcont, hφmk⟩ := exists_continuous_points_map_mk factor.left
  have hφeq : φpts = stackPointsMap factor.left := by
    funext q
    induction q using Quot.ind with
    | mk a =>
      obtain ⟨S, hS, y⟩ := a
      exact (hφmk ⟨S, hS, y⟩).trans (stackPointsMap_mk factor.left S hS y).symm
  set ηT : dmFiniteTypeProperStacks.points VZ.W.toStack :=
    φpts ηZ with hηTdef
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.1.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points VZ.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology VZ.W.toStack
  have hgenT : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology VZ.W.toStack)
      ηT Set.univ := by
    have hdensec : @closure _ (dmFiniteTypeProperStacks.pointsTopology
        (VZ.W.toStackOver Y').toOver.left) (φpts '' Set.univ) = Set.univ := by
      have hEq : φpts '' Set.univ =
          {y | ∃ a : StackFieldPoint Z.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points VZ.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (factor.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
        ext y
        constructor
        · rintro ⟨q, -, rfl⟩
          obtain ⟨a, rfl⟩ := Quot.exists_rep q
          exact ⟨a, hφmk a⟩
        · rintro ⟨a, rfl⟩
          exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩, Set.mem_univ _, hφmk a⟩
      rw [hEq]
      exact hfacDense.closure_eq
    exact hdensec ▸ hsZgen.image hφcont
  have himgT : VZ.W.pointsMap ηT =
      stackPointsMap (StackOver.twoFibreProductSnd p g).left ξZ := by
    have hcomp : stackPointsMap (VZ.W.inclusionOver Y').left
          (stackPointsMap factor.left
            (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack SZ tZ sZ)) =
        stackPointsMap ((Z.1.W.inclusionOver
          (StackOver.twoFibreProduct p g)).left.vcomp
          (StackOver.twoFibreProductSnd p g).left)
          (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack SZ tZ sZ) :=
      congrFun (stackPointsMap_comp_of_iso factor.left
        (VZ.W.inclusionOver Y').left
        ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
          (StackOver.twoFibreProductSnd p g).left) eFac)
        (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack SZ tZ sZ)
    have hcomp2 : stackPointsMap (StackOver.twoFibreProductSnd p g).left (stackPointsMap
          (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
          (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack SZ tZ sZ)) =
        stackPointsMap ((Z.1.W.inclusionOver
          (StackOver.twoFibreProduct p g)).left.vcomp
          (StackOver.twoFibreProductSnd p g).left)
          (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack SZ tZ sZ) :=
      congrFun (stackPointsMap_comp_of_iso
        (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
        (StackOver.twoFibreProductSnd p g).left
        ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
          (StackOver.twoFibreProductSnd p g).left) (Iso.refl _))
        (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack SZ tZ sZ)
    have hstep1 : VZ.W.pointsMap ηT =
        stackPointsMap (VZ.W.inclusionOver Y').left ηT := by
      rw [hpointsMap_eq]
    have hstep2 : stackPointsMap (VZ.W.inclusionOver Y').left ηT =
        stackPointsMap (VZ.W.inclusionOver Y').left
          (stackPointsMap factor.left
            (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack SZ tZ sZ)) := by
      rw [hηTdef, hφeq]
    have hstep5 : stackPointsMap (StackOver.twoFibreProductSnd p g).left (stackPointsMap
          (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
          (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack SZ tZ sZ)) =
        stackPointsMap (StackOver.twoFibreProductSnd p g).left ξZ := by
      rw [← hpointsMap_eq Z.1.W, hpointsMap Z.1.W SZ tZ sZ, hsZeq']
    exact hstep1.trans (hstep2.trans (hcomp.trans (hcomp2.symm.trans hstep5)))
  -- Compatibility: `q` sends the generic point of `W` to the generic point of `V`.
  obtain ⟨SV, tV, sV, hsVgen, hsVeq⟩ := hVgenb
  have hVZcomp : IsInverseImageComponent g V VZ := by
    rw [hVZT]; exact hT
  obtain ⟨ℓVZ, ⟨eℓVZ⟩⟩ : ∃ (ℓ : StackInGroupoids.Hom VZ.W.toStack V.W.toStack),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := VZ.W.toStack.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
        (ℓ.vcomp (V.W.inclusionOver Y).left)
        ((VZ.W.inclusionOver Y').left.vcomp g.left)) := by
    have hcont := hVZcomp.isContainedInInverseImage g V VZ
    have hprop : ∀ (Tloc : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : VZ.W.toStack.toSchPseudofunctor.obj Tloc),
        V.W.objects.prop Tloc
          ((((VZ.W.inclusionOver Y').left.vcomp g.left).app Tloc).toFunctor.obj w) :=
      fun Tloc w => isContainedInInverseImage_apply hcont Tloc w.1 w.2
    refine ⟨V.W.lift ((VZ.W.inclusionOver Y').left.vcomp g.left) hprop, ⟨?_⟩⟩
    have hEq : (V.W.lift ((VZ.W.inclusionOver Y').left.vcomp g.left) hprop).vcomp
        (V.W.inclusionOver Y).left =
        (VZ.W.inclusionOver Y').left.vcomp g.left :=
      ClosedSubstack.lift_comp_inclusion V.W _ hprop
    letI : Category (Pseudofunctor.StrongTrans VZ.W.toStack.toSchPseudofunctor
        Y.X.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    exact Eq.ndrec (motive := fun z => @Iso _ Pseudofunctor.StrongTrans.homCategory z
      ((VZ.W.inclusionOver Y').left.vcomp g.left))
      (Iso.refl _) hEq.symm
  have hηVZgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      (stackPointsMap ℓVZ ηT) Set.univ :=
    hdom hY' hY g hg V VZ hVZcomp ℓVZ ⟨eℓVZ⟩ ηT hgenT
  have hηVeq : stackPointsMap ℓVZ ηT =
      dmFiniteTypeProperStacks.pointOfScheme V.W.toStack SV tV sV :=
    stackPoints_generic_eq_qs_base (V.W.toStackOver Y)
      (closedSubstack_inherits_stack_properties Y V) _ _ hηVZgen hsVgen
  have hqη : stackPointsMap q.left ηW =
      dmFiniteTypeProperStacks.pointOfScheme V.W.toStack SV tV sV := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
      dmFiniteTypeProperStacks.pointsTopology Y.X
    apply V.W.pointsMap_embedding.injective
    obtain ⟨ehqfac⟩ := hqfac
    have hcomp1 : stackPointsMap (V.W.inclusionOver Y).left (stackPointsMap q.left ηW) =
        stackPointsMap ((W.1.W.inclusionOver X).left.vcomp p.left) ηW :=
      congrFun (stackPointsMap_comp_of_iso q.left (V.W.inclusionOver Y).left
        ((W.1.W.inclusionOver X).left.vcomp p.left) ehqfac) ηW
    have hcomp2 : stackPointsMap p.left (stackPointsMap
          (W.1.W.inclusionOver X).left ηW) =
        stackPointsMap ((W.1.W.inclusionOver X).left.vcomp p.left) ηW :=
      congrFun (stackPointsMap_comp_of_iso (W.1.W.inclusionOver X).left p.left
        ((W.1.W.inclusionOver X).left.vcomp p.left) (Iso.refl _)) ηW
    have e₃ : @Iso _ Pseudofunctor.StrongTrans.homCategory (g'.left.vcomp p.left)
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left).vcomp g.left) := by
      rw [hg'proj]
      exact TauCeti.Stack.twoFiberProduct.iso p.left g.left
    have hcomp3 : stackPointsMap ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          p.left g.left).vcomp g.left) ξZ =
        stackPointsMap p.left (stackPointsMap g'.left ξZ) :=
      (congrFun (stackPointsMap_comp_of_iso g'.left p.left
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left).vcomp g.left)
        e₃) ξZ).symm
    have hcomp4 : stackPointsMap g.left (stackPointsMap
          (StackOver.twoFibreProductSnd p g).left ξZ) =
        stackPointsMap ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          p.left g.left).vcomp g.left) ξZ :=
      congrFun (stackPointsMap_comp_of_iso (StackOver.twoFibreProductSnd p g).left g.left
        ((StackOver.twoFibreProductSnd p g).left.vcomp g.left) (Iso.refl _)) ξZ
    have hcomp5 : stackPointsMap ((VZ.W.inclusionOver Y').left.vcomp g.left) ηT =
        stackPointsMap (V.W.inclusionOver Y).left (stackPointsMap ℓVZ ηT) :=
      (congrFun (stackPointsMap_comp_of_iso ℓVZ (V.W.inclusionOver Y).left
        ((VZ.W.inclusionOver Y').left.vcomp g.left) eℓVZ) ηT).symm
    have hcomp6 : stackPointsMap g.left (stackPointsMap
          (VZ.W.inclusionOver Y').left ηT) =
        stackPointsMap ((VZ.W.inclusionOver Y').left.vcomp g.left) ηT :=
      congrFun (stackPointsMap_comp_of_iso (VZ.W.inclusionOver Y').left g.left
        ((VZ.W.inclusionOver Y').left.vcomp g.left) (Iso.refl _)) ηT
    have step1 : V.W.pointsMap (stackPointsMap q.left ηW) =
        stackPointsMap p.left (stackPointsMap g'.left ξZ) := by
      rw [hpointsMap_eq]
      exact hcomp1.trans (hcomp2.symm.trans (congrArg (stackPointsMap p.left)
        (by rw [← hpointsMap_eq W.1.W]; exact hηW_X)))
    have step2 : stackPointsMap p.left (stackPointsMap g'.left ξZ) =
        stackPointsMap g.left (stackPointsMap (VZ.W.inclusionOver Y').left ηT) := by
      have hcomp7 : stackPointsMap p.left (stackPointsMap g'.left ξZ) =
          stackPointsMap (g'.left.vcomp p.left) ξZ :=
        congrFun (stackPointsMap_comp_of_iso g'.left p.left
          (g'.left.vcomp p.left) (Iso.refl _)) ξZ
      exact hcomp3.symm.trans (hcomp4.symm.trans
        (congrArg (stackPointsMap g.left) (himgT.symm.trans (by
          rw [hpointsMap_eq]))))
    have step3 : V.W.pointsMap
          (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack SV tV sV) =
        stackPointsMap (V.W.inclusionOver Y).left (stackPointsMap ℓVZ ηT) := by
      rw [hpointsMap_eq]
      exact congrArg (stackPointsMap (V.W.inclusionOver Y).left) hηVeq.symm
    rw [step3]
    exact step1.trans (step2.trans (hcomp6.trans hcomp5))
  -- A point of `H` over the generic point of `W`, from the degree of `aH`.
  obtain ⟨a0W, ha0W⟩ := StackPoints.exists_rep ηW
  obtain ⟨FW, hFWi, ⟨eFW⟩⟩ := a0W.isSpecOfField
  letI : Field FW := hFWi.toField
  set tW0 : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of FW))) W.1.W.toStack :=
    (HodgeAtoms.schemeStackMap eFW.inv).vcomp
      (pointTrans W.1.W.toStack.toSchPseudofunctor a0W.S a0W.x) with htW0def
  have htW0pt : StackPoints.ofScheme tW0 (IsLocalRing.closedPoint FW) = ηW := by
    have h1 : StackPoints.ofScheme tW0 (IsLocalRing.closedPoint FW) =
        StackPoints.ofScheme
          (pointTrans W.1.W.toStack.toSchPseudofunctor a0W.S a0W.x)
          (eFW.inv (IsLocalRing.closedPoint FW)) :=
      StackPoints.ofScheme_precomp _ _ _
    have h2 : StackPoints.ofScheme
          (pointTrans W.1.W.toStack.toSchPseudofunctor a0W.S a0W.x)
          (eFW.inv (IsLocalRing.closedPoint FW)) =
        StackPoints.ofObj a0W.x (eFW.inv (IsLocalRing.closedPoint FW)) := by
      show StackPoints.ofObj
          (((pointTrans W.1.W.toStack.toSchPseudofunctor a0W.S a0W.x).app
            (.mk (op a0W.S))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (a0W.S ⟶ a0W.S)) from ⟨⟨𝟙 a0W.S⟩⟩)) _ = _
      exact stackPoints_ofObj_pointTrans a0W.x ⟨⟨𝟙 a0W.S⟩⟩ _
    have h3 : StackPoints.ofObj a0W.x (eFW.inv (IsLocalRing.closedPoint FW)) =
        StackPoints.mk a0W :=
      StackPoints.mk_eq_of_pullback_iso
        ⟨a0W.S.residueField (eFW.inv (IsLocalRing.closedPoint FW)), Field.toIsField _,
          ⟨Iso.refl _⟩⟩ a0W.isSpecOfField
        ⟨a0W.S.residueField (eFW.inv (IsLocalRing.closedPoint FW)), Field.toIsField _,
          ⟨Iso.refl _⟩⟩ (𝟙 _) (a0W.S.fromSpecResidueField _)
        ((Cat.Hom.toNatIso (W.1.W.toStack.toSchPseudofunctor.mapId _)).app _)
    exact (h1.trans h2).trans (h3.trans ha0W)
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.1.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.1.W.toStack
  have hdeg : finitePointFiberDegree aH tW0 = m :=
    hdegH FW tW0 (by rw [htW0pt]; exact hηWgen.def)
  have hdegne : finitePointFiberDegree aH tW0 ≠ 0 := by
    rw [hdeg]; exact ne_of_gt hm
  obtain ⟨R, Tfibre, eT, hfinT, hTne⟩ := exists_nonempty_finite_fiber_of_ne_zero aH tW0 hdegne
  obtain ⟨t0⟩ := hTne
  set τ : Tfibre ⟶ H := yoneda.preimage (eT.hom ≫ R.toSource) with hτdef
  set gT : Tfibre ⟶ Spec (CommRingCat.of FW) := yoneda.preimage (eT.hom ≫ R.toBase) with hgTdef
  have hgTt0 : gT t0 = IsLocalRing.closedPoint FW := Subsingleton.elim _ _
  obtain ⟨w, hw⟩ : ∃ w : H, StackPoints.ofScheme aH w = ηW := by
    refine ⟨τ t0, ?_⟩
    set L : Scheme.{u} := Spec (Tfibre.residueField t0) with hLdef
    set iT : L ⟶ Tfibre := Tfibre.fromSpecResidueField t0 with hiTdef
    set yR := (eT.hom.app (op L)) iT with hyRdef
    have hfst : (R.objOf yR).fst.down.as = iT ≫ τ := by
      have h := SpaceRep.toSource_app R (op L) yR
      have h2 : R.toSource.app (op L) yR = iT ≫ τ := by
        have hm : CategoryTheory.yoneda.map τ = eT.hom ≫ R.toSource := CategoryTheory.yoneda.map_preimage _
        have happ := congrArg (fun F : (CategoryTheory.yoneda.obj Tfibre ⟶
            CategoryTheory.yoneda.obj H) => (F.app (op L)) iT) hm
        exact happ.symm
      have h3 : (R.objOf yR).fst.down.as = R.toSource.app (op L) yR := h.symm
      rw [h3, h2]
    have hsnd : (R.objOf yR).snd.down.as = iT ≫ gT := by
      have h := SpaceRep.toBase_app R (op L) yR
      have h2 : R.toBase.app (op L) yR = iT ≫ gT := by
        have hm : CategoryTheory.yoneda.map gT = eT.hom ≫ R.toBase := CategoryTheory.yoneda.map_preimage _
        have happ := congrArg (fun F : (CategoryTheory.yoneda.obj Tfibre ⟶
            CategoryTheory.yoneda.obj (Spec (CommRingCat.of FW))) =>
          (F.app (op L)) iT) hm
        exact happ.symm
      have h3 : (R.objOf yR).snd.down.as = R.toBase.app (op L) yR := h.symm
      rw [h3, h2]
    have hfst' : (R.objOf yR).fst =
        (⟨⟨iT ≫ τ⟩⟩ : ULift.{u + 1} (Discrete (L ⟶ H))) :=
      congrArg ULift.up (congrArg Discrete.mk hfst)
    have hsnd' : (R.objOf yR).snd =
        (⟨⟨iT ≫ gT⟩⟩ : ULift.{u + 1} (Discrete (L ⟶ Spec (CommRingCat.of FW)))) :=
      congrArg ULift.up (congrArg Discrete.mk hsnd)
    have hcRiso : ((aH.app ⟨op L⟩).toFunctor.obj ⟨⟨iT ≫ τ⟩⟩) ≅
        ((tW0.app ⟨op L⟩).toFunctor.obj ⟨⟨iT ≫ gT⟩⟩) := by
      rw [← hfst', ← hsnd']
      exact (R.objOf yR).iso
    -- The two reductions of `ofScheme aH (τ t0)` and of `ofScheme tW0 (closedPoint FW)`
    -- to values over residue-field spectra, via `mapObj` isomorphisms.
    have hvalH : StackPoints.ofScheme aH (τ t0) =
        StackPoints.mk ⟨Spec (H.residueField (τ t0)),
          ⟨H.residueField (τ t0), Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (aH.app ⟨op (Spec (H.residueField (τ t0)))⟩).toFunctor.obj
            ⟨⟨H.fromSpecResidueField (τ t0)⟩⟩⟩ := by
      have hobj : StackPoints.ofScheme aH (τ t0) =
          StackPoints.mk ⟨Spec (H.residueField (τ t0)),
            ⟨H.residueField (τ t0), Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (W.1.W.toStack.toSchPseudofunctor.map
              (H.fromSpecResidueField (τ t0)).op.toLoc).toFunctor.obj
              ((aH.app (.mk (op H))).toFunctor.obj ⟨⟨𝟙 H⟩⟩)⟩ := rfl
      rw [hobj]
      refine StackPoints.mk_eq_of_pullback_iso _ _
        ⟨H.residueField (τ t0), Field.toIsField _, ⟨Iso.refl _⟩⟩
        (𝟙 (Spec (H.residueField (τ t0)))) (𝟙 (Spec (H.residueField (τ t0)))) ?_
      exact ((Cat.Hom.toNatIso (W.1.W.toStack.toSchPseudofunctor.mapId _)).app _).trans
        ((((Cat.Hom.toNatIso (aH.naturality (H.fromSpecResidueField (τ t0)).op.toLoc)).app ⟨⟨𝟙 H⟩⟩).symm).trans
          ((eqToIso (congrArg (fun g : Spec (H.residueField (τ t0)) ⟶ H =>
            (aH.app ⟨op (Spec (H.residueField (τ t0)))⟩).toFunctor.obj ⟨⟨g⟩⟩)
            (Category.comp_id _))).trans
            ((Cat.Hom.toNatIso (W.1.W.toStack.toSchPseudofunctor.mapId _)).app _).symm))
    have hvalF : StackPoints.ofScheme tW0 (IsLocalRing.closedPoint FW) =
        StackPoints.mk ⟨Spec (CommRingCat.of FW), ⟨FW, hFWi, ⟨Iso.refl _⟩⟩,
          (tW0.app ⟨op (Spec (CommRingCat.of FW))⟩).toFunctor.obj
            ⟨⟨𝟙 (Spec (CommRingCat.of FW))⟩⟩⟩ := by
      have hobj : StackPoints.ofScheme tW0 (IsLocalRing.closedPoint FW) =
          StackPoints.mk ⟨Spec ((Spec (CommRingCat.of FW)).residueField
              (IsLocalRing.closedPoint FW)),
            ⟨(Spec (CommRingCat.of FW)).residueField (IsLocalRing.closedPoint FW),
              (by
                letI : Field ((Spec (CommRingCat.of FW)).residueField
                    (IsLocalRing.closedPoint FW)) :=
                  AlgebraicGeometry.Scheme.instFieldCarrierResidueField _ _
                exact Field.toIsField _), ⟨Iso.refl _⟩⟩,
            (W.1.W.toStack.toSchPseudofunctor.map
              ((Spec (CommRingCat.of FW)).fromSpecResidueField
                (IsLocalRing.closedPoint FW)).op.toLoc).toFunctor.obj
              ((tW0.app (.mk (op (Spec (CommRingCat.of FW))))).toFunctor.obj
                ⟨⟨𝟙 (Spec (CommRingCat.of FW))⟩⟩)⟩ := rfl
      rw [hobj]
      exact StackPoints.mk_eq_of_pullback_iso _ _
        ⟨(Spec (CommRingCat.of FW)).residueField (IsLocalRing.closedPoint FW),
          (by
            letI : Field ((Spec (CommRingCat.of FW)).residueField
                (IsLocalRing.closedPoint FW)) :=
              AlgebraicGeometry.Scheme.instFieldCarrierResidueField _ _
            exact Field.toIsField _), ⟨Iso.refl _⟩⟩
        (𝟙 (Spec ((Spec (CommRingCat.of FW)).residueField
          (IsLocalRing.closedPoint FW))))
        ((Spec (CommRingCat.of FW)).fromSpecResidueField
          (IsLocalRing.closedPoint FW))
        ((Cat.Hom.toNatIso (W.1.W.toStack.toSchPseudofunctor.mapId _)).app _)
    have hmk : StackPoints.mk ⟨Spec (H.residueField (τ t0)),
          ⟨H.residueField (τ t0), Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (aH.app ⟨op (Spec (H.residueField (τ t0)))⟩).toFunctor.obj
            ⟨⟨H.fromSpecResidueField (τ t0)⟩⟩⟩ =
        StackPoints.mk ⟨Spec (CommRingCat.of FW), ⟨FW, hFWi, ⟨Iso.refl _⟩⟩,
          (tW0.app ⟨op (Spec (CommRingCat.of FW))⟩).toFunctor.obj
            ⟨⟨𝟙 (Spec (CommRingCat.of FW))⟩⟩⟩ := by
      refine StackPoints.mk_eq_of_pullback_iso _ _
        ⟨Tfibre.residueField t0, (inferInstance : Field (Tfibre.residueField t0)).toIsField,
          ⟨Iso.refl _⟩⟩
        (Spec.map (τ.residueFieldMap t0)) (iT ≫ gT) ?_
      exact (((Cat.Hom.toNatIso (aH.naturality (Spec.map (τ.residueFieldMap t0)).op.toLoc)).app ⟨⟨H.fromSpecResidueField (τ t0)⟩⟩).symm).trans
        ((eqToIso (congrArg (fun g : L ⟶ H =>
            (aH.app ⟨op L⟩).toFunctor.obj ⟨⟨g⟩⟩)
          (AlgebraicGeometry.Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField
            τ t0))).trans
          (hcRiso.trans ((eqToIso (congrArg (fun g : L ⟶ Spec (CommRingCat.of FW) =>
              (tW0.app ⟨op L⟩).toFunctor.obj ⟨⟨g⟩⟩)
            (Category.comp_id (iT ≫ gT)).symm)).trans
            ((Cat.Hom.toNatIso (tW0.naturality (iT ≫ gT).op.toLoc)).app ⟨⟨𝟙 (Spec (CommRingCat.of FW))⟩⟩))))
    exact hvalH.trans (hmk.trans (hvalF.symm.trans htW0pt))
  -- A point of `C` over `a` hitting `ξZ`, via the `H`-chart degree and the
  -- 2-Cartesian square in `hrCoh`.
  obtain ⟨c, hc⟩ : ∃ c : C, dmFiniteTypeProperStacks.pointOfScheme
        (StackOver.twoFibreProduct p g).X C rC c = ξZ ∧ f c = a := by
    classical
    obtain ⟨ehqfac⟩ := hqfac
    obtain ⟨hqisoC, hρisoC, hrisoC, sq, ⟨eCoh⟩⟩ := hrCoh
    set liftCoh : (schemeStack C).toSchPseudofunctor.StrongTrans
        (StackOver.twoFibreProduct p g).X.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.lift p.left g.left
        ((HodgeAtoms.schemeStackMap ψ).vcomp
          (aW.vcomp (W.1.W.inclusionOver X).left))
        ((HodgeAtoms.schemeStackMap f).vcomp rA)
        ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
              (W.1.W.inclusionOver X).left).symm p.left) ≪≫
          (Pseudofunctor.StrongTrans.associator
            ((HodgeAtoms.schemeStackMap ψ).vcomp aW)
            (W.1.W.inclusionOver X).left p.left) ≪≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            ((HodgeAtoms.schemeStackMap ψ).vcomp aW) hqisoC.symm) ≪≫
          (Pseudofunctor.StrongTrans.associator
            ((HodgeAtoms.schemeStackMap ψ).vcomp aW) q.left
            (V.W.inclusionOver Y).left).symm ≪≫
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
            ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                  (HodgeAtoms.schemeStackMap ψ) hρisoC) q.left) ≪≫
              (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                  ((HodgeAtoms.schemeStackMap ρ).vcomp aH) q.left ≪≫
                (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                  (HodgeAtoms.schemeStackMap ψ)
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
                    aH q.left)) ≪≫
                (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                  (HodgeAtoms.schemeStackMap ρ) (aH.vcomp q.left)).symm))
            (V.W.inclusionOver Y).left) ≪≫
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq.comm
            (V.W.inclusionOver Y).left) ≪≫
          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f)
            ((HodgeAtoms.schemeStackMap φ).vcomp aV) (V.W.inclusionOver Y).left) ≪≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            (HodgeAtoms.schemeStackMap f)
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
              (V.W.inclusionOver Y).left)) ≪≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            (HodgeAtoms.schemeStackMap f) hrisoC.symm) ≪≫
          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f) rA
            g.left).symm) with hliftCoh
    let isoComp : ∀ {F₁ F₂ : SchPseudofunctor.{u}} {f₁ f₂ : F₁ ⟶ F₂}
        (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := F₁) (G := F₂)) f₁ f₂)
        (X : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : F₁.obj X),
        (f₁.app X).toFunctor.obj k ≅ (f₂.app X).toFunctor.obj k :=
      fun e X k => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e X)).app k
    have hof_vcomp : ∀ {Z : StackInGroupoids.{u}} {S T : Scheme.{u}} (g : S ⟶ T)
        (t : StackInGroupoids.Hom (schemeStack T) Z) (s : S),
        StackPoints.ofScheme ((HodgeAtoms.schemeStackMap g).vcomp t) s =
          StackPoints.ofScheme t (g s) := by
      intro Z S T g t s
      let Ks : Scheme.{u} := Spec (S.residueField s)
      let cs : Ks ⟶ S := S.fromSpecResidueField s
      let r : Ks ⟶ Spec (T.residueField (g.base s)) := Spec.map (g.residueFieldMap s)
      have hr : r ≫ T.fromSpecResidueField (g.base s) = cs ≫ g :=
        g.SpecMap_residueFieldMap_fromSpecResidueField s
      refine Quot.sound ⟨Ks, ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 Ks, r, ⟨?_⟩⟩
      let ZF := Z.toSchPseudofunctor
      have i1 : (ZF.map (𝟙 Ks).op.toLoc).toFunctor.obj
            ((ZF.map cs.op.toLoc).toFunctor.obj
              ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S ≫ g))))) ≅
          (ZF.map cs.op.toLoc).toFunctor.obj
            ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g))) :=
        (Cat.Hom.toNatIso (ZF.mapId ⟨op Ks⟩)).app _ ≪≫
          (ZF.map cs.op.toLoc).toFunctor.mapIso
            (eqToIso (congrArg (fun m => (t.app ⟨op S⟩).toFunctor.obj
              (ULift.up (Discrete.mk m))) (Category.id_comp g)))
      have htNat : (t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g)) ≅
          (ZF.map g.op.toLoc).toFunctor.obj
            ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) := by
        have hcid : ((schemeStack T).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 T))) = ULift.up (Discrete.mk g) := by
          change ULift.up (Discrete.mk (g ≫ 𝟙 T)) = ULift.up (Discrete.mk g)
          rw [Category.comp_id]
        exact eqToIso (congrArg (t.app ⟨op S⟩).toFunctor.obj hcid.symm) ≪≫
          (Cat.Hom.toNatIso (t.naturality g.op.toLoc)).app _
      have i2 : (ZF.map cs.op.toLoc).toFunctor.obj
            ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g))) ≅
          (ZF.map (cs ≫ g).op.toLoc).toFunctor.obj
            ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) :=
        (ZF.map cs.op.toLoc).toFunctor.mapIso htNat ≪≫
          ((Cat.Hom.toNatIso (ZF.mapComp g.op.toLoc cs.op.toLoc)).app _).symm
      have i3 : (ZF.map (cs ≫ g).op.toLoc).toFunctor.obj
            ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) ≅
          (ZF.map r.op.toLoc).toFunctor.obj
            ((ZF.map (T.fromSpecResidueField (g.base s)).op.toLoc).toFunctor.obj
              ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) :=
        eqToIso (congrArg (fun m : Ks ⟶ T =>
          (ZF.map m.op.toLoc).toFunctor.obj
            ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) hr.symm) ≪≫
          (Cat.Hom.toNatIso (ZF.mapComp (T.fromSpecResidueField (g.base s)).op.toLoc
            r.op.toLoc)).app _
      exact i1 ≪≫ i2 ≪≫ i3
    -- The `Y'`-points of `ξZ` (via `snd`) and of `a` (via `rA`) are both the
    -- generic point of `T`.
    obtain ⟨ST, tT, sT, htTgen, htTeq⟩ := hTgenA
    have htTeq' : dmFiniteTypeProperStacks.pointOfScheme Y'.X ST
          (tT.vcomp (T.1.W.inclusionOver Y').left) sT =
        dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a := htTeq
    have hgenVZ : @IsGenericPoint _
        (dmFiniteTypeProperStacks.pointsTopology VZ.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme VZ.W.toStack SZ
          (tZ.vcomp factor.left) sZ) Set.univ := by
      have hpt : dmFiniteTypeProperStacks.pointOfScheme VZ.W.toStack SZ
            (tZ.vcomp factor.left) sZ = ηT := by
        rw [hηTdef, hφeq, hηZdef]
        exact (hcoh factor.left SZ tZ sZ).symm
      rw [hpt]; exact hgenT
    have hsndξ : dmFiniteTypeProperStacks.pointOfScheme Y'.X SZ
          ((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).vcomp
            (StackOver.twoFibreProductSnd p g).left) sZ =
        dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a := by
      have h1 : dmFiniteTypeProperStacks.pointOfScheme Y'.X SZ
            ((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).vcomp
              (StackOver.twoFibreProductSnd p g).left) sZ =
          stackPointsMap (StackOver.twoFibreProductSnd p g).left ξZ :=
        (@hcoh (StackOver.twoFibreProduct p g).X Y'.X
          (StackOver.twoFibreProductSnd p g).left SZ
          (tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left)
          sZ).symm.trans
          (congrArg (stackPointsMap (StackOver.twoFibreProductSnd p g).left) hsZeq')
      have hLHSgen : IsSubstackGenericPointImage Y'.X T.1.W
          (dmFiniteTypeProperStacks.pointOfScheme Y'.X SZ
            ((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).vcomp
              (StackOver.twoFibreProductSnd p g).left) sZ) := by
        have heq : dmFiniteTypeProperStacks.pointOfScheme Y'.X SZ
              ((tZ.vcomp factor.left).vcomp (VZ.W.inclusionOver Y').left) sZ =
            dmFiniteTypeProperStacks.pointOfScheme Y'.X SZ
              ((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).vcomp
                (StackOver.twoFibreProductSnd p g).left) sZ := by
          have hpt : dmFiniteTypeProperStacks.pointOfScheme VZ.W.toStack SZ
                (tZ.vcomp factor.left) sZ = ηT := by
            rw [hηTdef, hφeq, hηZdef]
            exact (hcoh factor.left SZ tZ sZ).symm
          exact ((hpointsMap VZ.W SZ (tZ.vcomp factor.left) sZ).symm.trans
            (congrArg VZ.W.pointsMap hpt)).trans (himgT.trans h1.symm)
        rw [← hVZT]
        exact ⟨SZ, tZ.vcomp factor.left, sZ, hgenVZ, heq⟩
      obtain ⟨S1, t1, s1, hs1gen, hs1eq⟩ := hLHSgen
      have hs1eq' : dmFiniteTypeProperStacks.pointOfScheme Y'.X S1
            (t1.vcomp (T.1.W.inclusionOver Y').left) s1 =
          dmFiniteTypeProperStacks.pointOfScheme Y'.X SZ
            ((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).vcomp
              (StackOver.twoFibreProductSnd p g).left) sZ := hs1eq
      have hTpt : dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack S1 t1 s1 =
          dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack ST tT sT :=
        stackPoints_generic_eq_qs_base (T.1.W.toStackOver Y')
          (closedSubstack_inherits_stack_properties Y' T.1) _ _ hs1gen htTgen
      have hcong := congrArg T.1.W.pointsMap hTpt
      rw [hpointsMap, hpointsMap, hs1eq', htTeq'] at hcong
      exact hcong
    obtain ⟨M2, hM2, iA2, iSZ2, hiA2, hiSZ2, ⟨hisoY'⟩⟩ :=
      pointedEtaleChartRefinementCommonFieldPoint rA
        ((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).vcomp
          (StackOver.twoFibreProductSnd p g).left) a sZ
        ((dmFiniteTypeProperStacks_pointOfScheme rA a).symm.trans
          (hsndξ.symm.trans (dmFiniteTypeProperStacks_pointOfScheme _ sZ)))
    obtain ⟨m2⟩ : Nonempty M2 := by
      obtain ⟨K2, hK2, ⟨e2⟩⟩ := hM2
      letI := hK2.toField
      exact ⟨e2.inv (IsLocalRing.closedPoint K2)⟩
    have hEqW : StackPoints.ofScheme aH w =
        StackPoints.ofScheme ((HodgeAtoms.schemeStackMap iSZ2).vcomp
          (tZ.vcomp ℓZ)) m2 := by
      rw [hof_vcomp iSZ2 (tZ.vcomp ℓZ) m2, hiSZ2 m2, hw, hηWdef, hηZdef,
        ← dmFiniteTypeProperStacks_pointOfScheme (tZ.vcomp ℓZ) sZ]
      exact hcoh ℓZ SZ tZ sZ
    obtain ⟨M3, hM3, iH, iSZ3', hiH, hiSZ3', ⟨hisoW⟩⟩ :=
      pointedEtaleChartRefinementCommonFieldPoint aH
        ((HodgeAtoms.schemeStackMap iSZ2).vcomp (tZ.vcomp ℓZ)) w m2 hEqW
    obtain ⟨m3⟩ : Nonempty M3 := by
      obtain ⟨K3, hK3, ⟨e3⟩⟩ := hM3
      letI := hK3.toField
      exact ⟨e3.inv (IsLocalRing.closedPoint K3)⟩
    have hisoY'3 : ((rA.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iA2⟩⟩) ≅
        (((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).vcomp
          (StackOver.twoFibreProductSnd p g).left).app ⟨op M3⟩).toFunctor.obj
          ⟨⟨iSZ3' ≫ iSZ2⟩⟩ :=
      (rA.naturalityObjIso iSZ3'.op.toLoc ⟨⟨iA2⟩⟩).trans
        (((Y'.X.toSchPseudofunctor.map iSZ3'.op.toLoc).toFunctor.mapIso hisoY').trans
          (((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).vcomp
            (StackOver.twoFibreProductSnd p g).left).naturalityObjIso iSZ3'.op.toLoc
            ⟨⟨iSZ2⟩⟩).symm)
    set eξV : ((q.left.app ⟨op M3⟩).toFunctor.obj
          ((ℓZ.app ⟨op M3⟩).toFunctor.obj
            ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))) ≅
        ((ℓVZ.app ⟨op M3⟩).toFunctor.obj
          ((factor.left.app ⟨op M3⟩).toFunctor.obj
            ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))) :=
      (closedSubstack_inclusionOver_fullyFaithful Y V.W (op M3)).preimageIso
        (isoComp hqisoC ⟨op M3⟩
          ((ℓZ.app ⟨op M3⟩).toFunctor.obj
            ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)) ≪≫
          (p.left.app ⟨op M3⟩).toFunctor.mapIso
            (isoComp eℓZ ⟨op M3⟩ ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)) ≪≫
          eqToIso (congrArg (fun φ :
              (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                X.X.toSchPseudofunctor => (p.left.app ⟨op M3⟩).toFunctor.obj
                ((φ.app ⟨op M3⟩).toFunctor.obj
                  (((tZ.vcomp (Z.1.W.inclusionOver
                    (StackOver.twoFibreProduct p g)).left).app ⟨op M3⟩).toFunctor.obj
                    ⟨⟨iSZ3' ≫ iSZ2⟩⟩))) hg'proj) ≪≫
          isoComp (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p.left g.left) ⟨op M3⟩
            (((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).app
              ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩) ≪≫
          (g.left.app ⟨op M3⟩).toFunctor.mapIso
            (isoComp eFac ⟨op M3⟩
              ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)).symm ≪≫
          (isoComp eℓVZ ⟨op M3⟩
            ((factor.left.app ⟨op M3⟩).toFunctor.obj
              ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))).symm) with heξVdef
    set route3V : ((ℓVZ.app ⟨op M3⟩).toFunctor.obj
          ((factor.left.app ⟨op M3⟩).toFunctor.obj
            ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))) ≅
        (((HodgeAtoms.schemeStackMap φ).vcomp aV).app ⟨op M3⟩).toFunctor.obj
          ⟨⟨iSZ3' ≫ iA2⟩⟩ :=
      (closedSubstack_inclusionOver_fullyFaithful Y V.W (op M3)).preimageIso
        (isoComp eℓVZ ⟨op M3⟩
          ((factor.left.app ⟨op M3⟩).toFunctor.obj
            ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)) ≪≫
          (g.left.app ⟨op M3⟩).toFunctor.mapIso
            (isoComp eFac ⟨op M3⟩
              ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)) ≪≫
          (g.left.app ⟨op M3⟩).toFunctor.mapIso hisoY'3.symm ≪≫
          isoComp hrisoC ⟨op M3⟩ ⟨⟨iSZ3' ≫ iA2⟩⟩) with hroute3Vdef
    set hisoV : (((aH.vcomp q.left).app ⟨op M3⟩).toFunctor.obj ⟨⟨iH⟩⟩) ≅
        ((((HodgeAtoms.schemeStackMap φ).vcomp aV).app ⟨op M3⟩).toFunctor.obj
          ⟨⟨iSZ3' ≫ iA2⟩⟩) :=
      ((q.left.app ⟨op M3⟩).toFunctor.mapIso hisoW) ≪≫ eξV ≪≫ route3V with hhisoVdef
    have hapex := TwoCartesianSquareAt.apex_eq sq
    have hfst_heq := TwoCartesianSquareAt.fst_heq sq
    have hsnd_heq := TwoCartesianSquareAt.snd_heq sq
    generalize hsq_eq : TwoCartesianSquareAt.square sq = hsq
    rw [hsq_eq] at hapex hfst_heq hsnd_heq
    obtain ⟨_hg1, _hg2, _hg3, apex, fst, snd, comm, hequiv⟩ := hsq
    subst hapex
    cases eq_of_heq hfst_heq
    cases eq_of_heq hsnd_heq
    have hcomm_eq : sq.comm = comm := by
      let Q : TwoCartesianSquare (aH.vcomp q.left)
          ((HodgeAtoms.schemeStackMap φ).vcomp aV) :=
        ⟨_hg1, _hg2, _hg3, (schemeStack C).toSchPseudofunctor,
          (HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ),
          HodgeAtoms.schemeStackMap f, comm, hequiv⟩
      exact TwoCartesianSquareAt.comm_eq_of_square_eq (Q := Q) sq hsq_eq
    clear hsq_eq
    obtain ⟨ℓobj, ⟨e⟩⟩ := (hequiv (op M3)).essSurj.mem_essImage
      { fst := ULift.up (Discrete.mk iH)
        snd := ULift.up (Discrete.mk (iSZ3' ≫ iA2))
        iso := hisoV }
    set ℓ : M3 ⟶ C := ℓobj.down.as with hℓdef
    have e_fst_eq : (ℓ ≫ ψ) ≫ ρ = iH := Discrete.eq_of_hom e.hom.fst
    have e_snd_eq : ℓ ≫ f = iSZ3' ≫ iA2 := Discrete.eq_of_hom e.hom.snd
    have hcommℓ : ((aH.vcomp q.left).app ⟨op M3⟩).toFunctor.map e.hom.fst ≫
          hisoV.hom =
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨op M3⟩)).hom.app
          ℓobj ≫
          (((HodgeAtoms.schemeStackMap φ).vcomp aV).app ⟨op M3⟩).toFunctor.map
            e.hom.snd := by
      have h := e.hom.w
      rw [CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_obj_iso_hom] at h
      exact h
    set φ1W : ((aW.app ⟨op M3⟩).toFunctor.obj ⟨⟨ℓ ≫ ψ⟩⟩) ≅
        ((ℓZ.app ⟨op M3⟩).toFunctor.obj
          ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)) :=
      isoComp hρisoC ⟨op M3⟩ ⟨⟨ℓ ≫ ψ⟩⟩ ≪≫
        eqToIso (congrArg (fun g : M3 ⟶ H =>
          (aH.app ⟨op M3⟩).toFunctor.obj ⟨⟨g⟩⟩) e_fst_eq) ≪≫
        hisoW with hφ1Wdef
    set φ1 : (((HodgeAtoms.schemeStackMap ψ).vcomp
          (aW.vcomp (W.1.W.inclusionOver X).left)).app ⟨op M3⟩).toFunctor.obj
          ⟨⟨ℓ⟩⟩ ≅
        (((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).app
            ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩).fst :=
      ((W.1.W.inclusionOver X).left.app ⟨op M3⟩).toFunctor.mapIso φ1W ≪≫
        isoComp eℓZ ⟨op M3⟩ ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩) ≪≫
        eqToIso (congrArg (fun φ :
            (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
              X.X.toSchPseudofunctor => (φ.app ⟨op M3⟩).toFunctor.obj
              (((tZ.vcomp (Z.1.W.inclusionOver
                (StackOver.twoFibreProduct p g)).left).app ⟨op M3⟩).toFunctor.obj
                ⟨⟨iSZ3' ≫ iSZ2⟩⟩)) hg'proj) with hφ1def
    set φ2 : (((HodgeAtoms.schemeStackMap f).vcomp rA).app ⟨op M3⟩).toFunctor.obj
          ⟨⟨ℓ⟩⟩ ≅
        (((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).app
            ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩).snd :=
      eqToIso (congrArg (fun g : M3 ⟶ A =>
          (rA.app ⟨op M3⟩).toFunctor.obj ⟨⟨g⟩⟩) e_snd_eq) ≪≫ hisoY'3 with hφ2def
    have hw1 : (p.left.app ⟨op M3⟩).toFunctor.map φ1.hom ≫
          (((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).app
              ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩).iso.hom =
        ((liftCoh.app ⟨op M3⟩).toFunctor.obj ⟨⟨ℓ⟩⟩).iso.hom ≫
          (g.left.app ⟨op M3⟩).toFunctor.map φ2.hom := by
      have hisoComp_hom : ∀ {F₁ F₂ : SchPseudofunctor.{u}} {f₁ f₂ : F₁ ⟶ F₂}
          (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := F₁) (G := F₂))
            f₁ f₂) (X : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : F₁.obj X),
          (isoComp e X k).hom = (e.hom.as.app X).toNatTrans.app k := by
        intro F₁ F₂ f₁ f₂ e X k
        show ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e X)).app k).hom = _
        rw [CategoryTheory.Iso.app_hom, CategoryTheory.Cat.Hom.toNatIso_hom,
          Pseudofunctor.StrongTrans.isoApp_hom]
      have hisoComp_inv : ∀ {F₁ F₂ : SchPseudofunctor.{u}} {f₁ f₂ : F₁ ⟶ F₂}
          (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := F₁) (G := F₂))
            f₁ f₂) (X : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : F₁.obj X),
          (isoComp e X k).inv = (e.inv.as.app X).toNatTrans.app k := by
        intro F₁ F₂ f₁ f₂ e X k
        show ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e X)).app k).inv = _
        rw [CategoryTheory.Iso.app_inv, CategoryTheory.Cat.Hom.toNatIso_inv,
          Pseudofunctor.StrongTrans.isoApp_inv]
      have hcompApp : ∀ {F₁ F₂ F₃ : SchPseudofunctor.{u}} (φ : F₁ ⟶ F₂)
          (ψ : F₂ ⟶ F₃) (X : LocallyDiscrete Scheme.{u}ᵒᵖ) {a b : F₁.obj X}
          (f : a ⟶ b),
          ((φ.vcomp ψ).app X).toFunctor.map f =
            (ψ.app X).toFunctor.map ((φ.app X).toFunctor.map f) := by
        intros
        rfl
      have hξisoComp_hom : (isoComp (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
              p.left g.left) ⟨op M3⟩
            (((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).app
              ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)).hom =
          (((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).app
            ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩).iso.hom := by
        exact (hisoComp_hom _ _ _).trans
          (TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app _ _ _ _)
      have heqToIsoInv : ∀ {C : Type (u + 1)} [Category C] {a b : C} (h : a = b),
          (eqToIso h).inv = eqToHom h.symm := fun h => rfl
      have heqcancel : ∀ {C : Type (u + 1)} [Category C] {a b : C} (h : a = b),
          eqToHom h ≫ eqToHom h.symm = 𝟙 a := by
        intro C _ a b h
        rw [CategoryTheory.eqToHom_trans, proof_irrel (h.trans h.symm) (Eq.refl a),
          CategoryTheory.eqToHom_refl]
      have heqcancel2 : ∀ {C : Type (u + 1)} [Category C] {a b : C} (h : a = b),
          eqToHom h.symm ≫ eqToHom h = 𝟙 b := by
        intro C _ a b h
        rw [CategoryTheory.eqToHom_trans, proof_irrel (h.symm.trans h) (Eq.refl b),
          CategoryTheory.eqToHom_refl]
      have hcompYhom : ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map eξV.hom =
          (isoComp hqisoC ⟨op M3⟩ ((ℓZ.app ⟨op M3⟩).toFunctor.obj
            ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))).hom ≫
          (p.left.app ⟨op M3⟩).toFunctor.map
            (isoComp eℓZ ⟨op M3⟩
              ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)).hom ≫
          eqToHom (congrArg (fun φ :
              (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                X.X.toSchPseudofunctor => (p.left.app ⟨op M3⟩).toFunctor.obj
                ((φ.app ⟨op M3⟩).toFunctor.obj
                  (((tZ.vcomp (Z.1.W.inclusionOver
                    (StackOver.twoFibreProduct p g)).left).app ⟨op M3⟩).toFunctor.obj
                    ⟨⟨iSZ3' ≫ iSZ2⟩⟩))) hg'proj) ≫
          (((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).app
            ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩).iso.hom ≫
          (g.left.app ⟨op M3⟩).toFunctor.map
            (isoComp eFac ⟨op M3⟩
              ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)).inv ≫
          (isoComp eℓVZ ⟨op M3⟩ ((factor.left.app ⟨op M3⟩).toFunctor.obj
            ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))).inv := by
        have hξisoComp : isoComp (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
              p.left g.left) ⟨op M3⟩
            (((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).app
              ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩) =
          (((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).app
            ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩).iso :=
        Iso.ext hξisoComp_hom
        have h1 : ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.mapIso
              eξV =
            (isoComp hqisoC ⟨op M3⟩ ((ℓZ.app ⟨op M3⟩).toFunctor.obj
                ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)) ≪≫
              (p.left.app ⟨op M3⟩).toFunctor.mapIso
                (isoComp eℓZ ⟨op M3⟩
                  ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)) ≪≫
              eqToIso (congrArg (fun φ :
                  (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                    X.X.toSchPseudofunctor => (p.left.app ⟨op M3⟩).toFunctor.obj
                    ((φ.app ⟨op M3⟩).toFunctor.obj
                      (((tZ.vcomp (Z.1.W.inclusionOver
                        (StackOver.twoFibreProduct p g)).left).app
                        ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))) hg'proj) ≪≫
              isoComp (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
                p.left g.left) ⟨op M3⟩
                (((tZ.vcomp (Z.1.W.inclusionOver
                  (StackOver.twoFibreProduct p g)).left).app
                  ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩) ≪≫
              (g.left.app ⟨op M3⟩).toFunctor.mapIso
                (isoComp eFac ⟨op M3⟩
                  ((tZ.app ⟨op M3⟩).toFunctor.obj
                    ⟨⟨iSZ3' ≫ iSZ2⟩⟩)).symm ≪≫
              (isoComp eℓVZ ⟨op M3⟩
                ((factor.left.app ⟨op M3⟩).toFunctor.obj
                  ((tZ.app ⟨op M3⟩).toFunctor.obj
                    ⟨⟨iSZ3' ≫ iSZ2⟩⟩))).symm) := by
          rw [heξVdef]
          exact Equiv.apply_symm_apply
            (closedSubstack_inclusionOver_fullyFaithful Y V.W (op M3)).isoEquiv _
        rw [hξisoComp] at h1
        have h2 := congrArg Iso.hom h1
        simp only [Iso.trans_hom] at h2
        exact h2
      have hcompY3hom : ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
            route3V.hom =
          (isoComp eℓVZ ⟨op M3⟩ ((factor.left.app ⟨op M3⟩).toFunctor.obj
            ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))).hom ≫
          (g.left.app ⟨op M3⟩).toFunctor.map
            (isoComp eFac ⟨op M3⟩
              ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)).hom ≫
          (g.left.app ⟨op M3⟩).toFunctor.map hisoY'3.inv ≫
          (isoComp hrisoC ⟨op M3⟩ ⟨⟨iSZ3' ≫ iA2⟩⟩).hom := by
        have h1 : ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.mapIso
              route3V =
            (isoComp eℓVZ ⟨op M3⟩ ((factor.left.app ⟨op M3⟩).toFunctor.obj
                ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)) ≪≫
              (g.left.app ⟨op M3⟩).toFunctor.mapIso
                (isoComp eFac ⟨op M3⟩
                  ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)) ≪≫
              (g.left.app ⟨op M3⟩).toFunctor.mapIso hisoY'3.symm ≪≫
              isoComp hrisoC ⟨op M3⟩ ⟨⟨iSZ3' ≫ iA2⟩⟩) := by
          rw [hroute3Vdef]
          exact Equiv.apply_symm_apply
            (closedSubstack_inclusionOver_fullyFaithful Y V.W (op M3)).isoEquiv _
        have h2 := congrArg Iso.hom h1
        simp only [Iso.trans_hom, Functor.mapIso_hom] at h2
        exact h2
      have hnatH : (isoComp hqisoC ⟨op M3⟩
              ((aW.app ⟨op M3⟩).toFunctor.obj ⟨⟨ℓ ≫ ψ⟩⟩)).hom ≫
            (((W.1.W.inclusionOver X).left.vcomp p.left).app
              ⟨op M3⟩).toFunctor.map φ1W.hom =
          ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
            ((q.left.app ⟨op M3⟩).toFunctor.map φ1W.hom) ≫
          (isoComp hqisoC ⟨op M3⟩ ((ℓZ.app ⟨op M3⟩).toFunctor.obj
            ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))).hom := by
        have hnat := (hqisoC.hom.as.app ⟨op M3⟩).toNatTrans.naturality φ1W.hom
        exact (congrArg (· ≫ _) (hisoComp_hom hqisoC ⟨op M3⟩ _)).trans
          (hnat.symm.trans
            (congrArg₂ (· ≫ ·) rfl (hisoComp_hom hqisoC ⟨op M3⟩ _).symm))

      have hfstmap : ((aH.vcomp q.left).app ⟨op M3⟩).toFunctor.map e.hom.fst =
          eqToHom (congrArg (fun u : M3 ⟶ H =>
            ((aH.vcomp q.left).app ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_fst_eq) := by
        have hfsteq : e.hom.fst = eqToHom (congrArg (fun u : M3 ⟶ H =>
            (show ((schemeStack H).toSchPseudofunctor.obj ⟨op M3⟩) from
              ⟨⟨u⟩⟩)) e_fst_eq) :=
          CategoryTheory.Discrete.hom_eq
        rw [hfsteq]
        exact CategoryTheory.eqToHom_map _ _
      have hsndmap : (((HodgeAtoms.schemeStackMap φ).vcomp aV).app
            ⟨op M3⟩).toFunctor.map e.hom.snd =
          eqToHom (congrArg (fun u : M3 ⟶ A =>
            (((HodgeAtoms.schemeStackMap φ).vcomp aV).app ⟨op M3⟩).toFunctor.obj
              ⟨⟨u⟩⟩) e_snd_eq) := by
        have hsndeq : e.hom.snd = eqToHom (congrArg (fun u : M3 ⟶ A =>
            (show ((schemeStack A).toSchPseudofunctor.obj ⟨op M3⟩) from
              ⟨⟨u⟩⟩)) e_snd_eq) :=
          CategoryTheory.Discrete.hom_eq
        rw [hsndeq]
        exact CategoryTheory.eqToHom_map _ _
      have hcommcomp : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm
            ⟨op M3⟩)).hom.app ℓobj =
          (comm.hom.as.app ⟨op M3⟩).toNatTrans.app ℓobj := by
        rw [CategoryTheory.Cat.Hom.toNatIso_hom,
          Pseudofunctor.StrongTrans.isoApp_hom]
      have hsq : (comm.hom.as.app ⟨op M3⟩).toNatTrans.app ℓobj =
          eqToHom (congrArg (fun u : M3 ⟶ H =>
            ((aH.vcomp q.left).app ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_fst_eq) ≫
          hisoV.hom ≫
          eqToHom (congrArg (fun u : M3 ⟶ A =>
            (((HodgeAtoms.schemeStackMap φ).vcomp aV).app ⟨op M3⟩).toFunctor.obj
              ⟨⟨u⟩⟩) e_snd_eq).symm := by
        have h : eqToHom (congrArg (fun u : M3 ⟶ H =>
              ((aH.vcomp q.left).app ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_fst_eq) ≫
            hisoV.hom =
          (comm.hom.as.app ⟨op M3⟩).toNatTrans.app ℓobj ≫
            eqToHom (congrArg (fun u : M3 ⟶ A =>
              (((HodgeAtoms.schemeStackMap φ).vcomp aV).app
                ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq) :=
          (congrArg₂ (· ≫ ·) hfstmap.symm (Eq.refl hisoV.hom)).trans
            (hcommℓ.trans (congrArg₂ (· ≫ ·) hcommcomp hsndmap))
        have step1 : (comm.hom.as.app ⟨op M3⟩).toNatTrans.app ℓobj =
            (comm.hom.as.app ⟨op M3⟩).toNatTrans.app ℓobj ≫
              (eqToHom (congrArg (fun u : M3 ⟶ A =>
                  (((HodgeAtoms.schemeStackMap φ).vcomp aV).app
                    ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq) ≫
              eqToHom (congrArg (fun u : M3 ⟶ A =>
                (((HodgeAtoms.schemeStackMap φ).vcomp aV).app
                  ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq).symm) := by
          exact (CategoryTheory.Category.comp_id _).symm.trans
            (congrArg₂ (· ≫ ·) (Eq.refl _) (heqcancel _)).symm
        have step2 : (comm.hom.as.app ⟨op M3⟩).toNatTrans.app ℓobj ≫
              (eqToHom (congrArg (fun u : M3 ⟶ A =>
                  (((HodgeAtoms.schemeStackMap φ).vcomp aV).app
                    ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq) ≫
              eqToHom (congrArg (fun u : M3 ⟶ A =>
                (((HodgeAtoms.schemeStackMap φ).vcomp aV).app
                  ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq).symm) =
            eqToHom (congrArg (fun u : M3 ⟶ H =>
                ((aH.vcomp q.left).app ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_fst_eq) ≫
              hisoV.hom ≫
              eqToHom (congrArg (fun u : M3 ⟶ A =>
                (((HodgeAtoms.schemeStackMap φ).vcomp aV).app
                  ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq).symm :=
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ eqToHom (congrArg (fun u : M3 ⟶ A =>
                (((HodgeAtoms.schemeStackMap φ).vcomp aV).app
                  ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq).symm) h.symm).trans
              (Category.assoc _ _ _))
        exact step1.trans step2
      have hnatR : (isoComp hrisoC ⟨op M3⟩ ⟨⟨iSZ3' ≫ iA2⟩⟩).hom ≫
            ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
              (eqToHom (congrArg (fun u : M3 ⟶ A =>
                (((HodgeAtoms.schemeStackMap φ).vcomp aV).app
                  ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq).symm) ≫
          (isoComp hrisoC ⟨op M3⟩ ⟨⟨ℓ ≫ f⟩⟩).inv ≫
          (g.left.app ⟨op M3⟩).toFunctor.map
            (eqToHom (congrArg (fun u : M3 ⟶ A =>
              (rA.app ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq)) = 𝟙 _ := by
        have hnat := (hrisoC.hom.as.app ⟨op M3⟩).toNatTrans.naturality
          (eqToHom (congrArg (fun u : M3 ⟶ A =>
            (show ((schemeStack A).toSchPseudofunctor.obj ⟨op M3⟩) from
              ⟨⟨u⟩⟩)) e_snd_eq))
        have hstep1 : (g.left.app ⟨op M3⟩).toFunctor.map
              (eqToHom (congrArg (fun u : M3 ⟶ A =>
                (rA.app ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq)) =
            ((rA.vcomp g.left).app ⟨op M3⟩).toFunctor.map
              (eqToHom (congrArg (fun u : M3 ⟶ A =>
                (show ((schemeStack A).toSchPseudofunctor.obj ⟨op M3⟩) from
                  ⟨⟨u⟩⟩)) e_snd_eq)) := by
          have stepA : (rA.app ⟨op M3⟩).toFunctor.map
                (eqToHom (congrArg (fun u : M3 ⟶ A =>
                  (show ((schemeStack A).toSchPseudofunctor.obj ⟨op M3⟩) from
                    ⟨⟨u⟩⟩)) e_snd_eq)) =
              eqToHom (congrArg (fun u : M3 ⟶ A =>
                (rA.app ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq) :=
            CategoryTheory.eqToHom_map ((rA.app ⟨op M3⟩).toFunctor) _
          exact (congrArg _ stepA).symm.trans (hcompApp rA g.left ⟨op M3⟩ _).symm
        have hstep3 : (((HodgeAtoms.schemeStackMap φ).vcomp
              (aV.vcomp (V.W.inclusionOver Y).left)).app
              ⟨op M3⟩).toFunctor.map
              (eqToHom (congrArg (fun u : M3 ⟶ A =>
                (show ((schemeStack A).toSchPseudofunctor.obj ⟨op M3⟩) from
                  ⟨⟨u⟩⟩)) e_snd_eq)) =
            ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
              (eqToHom (congrArg (fun u : M3 ⟶ A =>
                (((HodgeAtoms.schemeStackMap φ).vcomp aV).app
                  ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq)) := by
          have stepA1 : ((HodgeAtoms.schemeStackMap φ).app
                ⟨op M3⟩).toFunctor.map
                (eqToHom (congrArg (fun u : M3 ⟶ A =>
                  (show ((schemeStack A).toSchPseudofunctor.obj ⟨op M3⟩) from
                    ⟨⟨u⟩⟩)) e_snd_eq)) =
              eqToHom (congrArg (fun u : M3 ⟶ A =>
                ((HodgeAtoms.schemeStackMap φ).app
                  ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq) :=
            CategoryTheory.eqToHom_map
              (((HodgeAtoms.schemeStackMap φ).app ⟨op M3⟩).toFunctor) _
          have stepA2 : (aV.app ⟨op M3⟩).toFunctor.map
                (eqToHom (congrArg (fun u : M3 ⟶ A =>
                  ((HodgeAtoms.schemeStackMap φ).app
                    ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq)) =
              eqToHom (congrArg (fun u : M3 ⟶ A =>
                (aV.app ⟨op M3⟩).toFunctor.obj
                  (((HodgeAtoms.schemeStackMap φ).app
                    ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩)) e_snd_eq) :=
            CategoryTheory.eqToHom_map ((aV.app ⟨op M3⟩).toFunctor) _
          exact (hcompApp _ _ _ _).trans
            ((hcompApp _ _ _ _).trans (congrArg _ ((congrArg _ stepA1).trans stepA2)))
        have h2 : (g.left.app ⟨op M3⟩).toFunctor.map
              (eqToHom (congrArg (fun u : M3 ⟶ A =>
                (rA.app ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq)) ≫
            (isoComp hrisoC ⟨op M3⟩ ⟨⟨iSZ3' ≫ iA2⟩⟩).hom =
          (isoComp hrisoC ⟨op M3⟩ ⟨⟨ℓ ≫ f⟩⟩).hom ≫
            ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
              (eqToHom (congrArg (fun u : M3 ⟶ A =>
                (((HodgeAtoms.schemeStackMap φ).vcomp aV).app
                  ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq)) :=
          (congrArg₂ (· ≫ ·) hstep1 (hisoComp_hom hrisoC ⟨op M3⟩
            ⟨⟨iSZ3' ≫ iA2⟩⟩)).trans
            (hnat.trans (congrArg₂ (· ≫ ·)
              (hisoComp_hom hrisoC ⟨op M3⟩ ⟨⟨ℓ ≫ f⟩⟩).symm hstep3))
        have h2' : (isoComp hrisoC ⟨op M3⟩ ⟨⟨iSZ3' ≫ iA2⟩⟩).hom =
            ((g.left.app ⟨op M3⟩).toFunctor.mapIso
              (eqToIso (congrArg (fun u : M3 ⟶ A =>
                (rA.app ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq))).inv ≫
            ((isoComp hrisoC ⟨op M3⟩ ⟨⟨ℓ ≫ f⟩⟩).hom ≫
            ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
              (eqToHom (congrArg (fun u : M3 ⟶ A =>
                (((HodgeAtoms.schemeStackMap φ).vcomp aV).app
                  ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq))) := by
          have hself : (isoComp hrisoC ⟨op M3⟩ ⟨⟨iSZ3' ≫ iA2⟩⟩).hom =
              ((g.left.app ⟨op M3⟩).toFunctor.mapIso
                (eqToIso (congrArg (fun u : M3 ⟶ A =>
                  (rA.app ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq))).inv ≫
                (((g.left.app ⟨op M3⟩).toFunctor.mapIso
                  (eqToIso (congrArg (fun u : M3 ⟶ A =>
                    (rA.app ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq))).hom ≫
                (isoComp hrisoC ⟨op M3⟩ ⟨⟨iSZ3' ≫ iA2⟩⟩).hom) := by
            exact (CategoryTheory.Category.id_comp _).symm.trans
              ((congrArg₂ (· ≫ ·) (Iso.inv_hom_id _).symm (Eq.refl _)).trans
                (CategoryTheory.Category.assoc _ _ _))
          exact hself.trans (congrArg₂ (· ≫ ·) (Eq.refl _) h2)
        have hmid : ∀ {W' : Y.X.toSchPseudofunctor.obj ⟨op M3⟩}
            (x : ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.obj
                ((((HodgeAtoms.schemeStackMap φ).vcomp aV).app
                  ⟨op M3⟩).toFunctor.obj ⟨⟨ℓ ≫ f⟩⟩) ⟶ W'),
            ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
                (eqToHom (congrArg (fun u : M3 ⟶ A =>
                  (((HodgeAtoms.schemeStackMap φ).vcomp aV).app
                    ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq)) ≫
              ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
                (eqToHom (congrArg (fun u : M3 ⟶ A =>
                  (((HodgeAtoms.schemeStackMap φ).vcomp aV).app
                    ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq).symm) ≫ x = x := by
          intro W' x
          have hc : ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
                (eqToHom (congrArg (fun u : M3 ⟶ A =>
                  (((HodgeAtoms.schemeStackMap φ).vcomp aV).app
                    ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq)) ≫
              ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
                (eqToHom (congrArg (fun u : M3 ⟶ A =>
                  (((HodgeAtoms.schemeStackMap φ).vcomp aV).app
                    ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq).symm) = 𝟙 _ :=
            (CategoryTheory.Functor.map_comp _ _ _).symm.trans
              ((congrArg _ (heqcancel _)).trans (CategoryTheory.Functor.map_id _ _))
          exact (CategoryTheory.Category.assoc _ _ _).symm.trans
            ((congrArg₂ (· ≫ ·) hc (Eq.refl x)).trans
              (CategoryTheory.Category.id_comp x))
        rw [h2']
        exact (CategoryTheory.Category.assoc _ _ _).trans
          ((congrArg₂ (· ≫ ·) (Eq.refl _)
            (CategoryTheory.Category.assoc _ _ _)).trans
            ((congrArg₂ (· ≫ ·) (Eq.refl _)
              (congrArg₂ (· ≫ ·) (Eq.refl _) (hmid _))).trans
              ((congrArg₂ (· ≫ ·) (Eq.refl _) (Iso.hom_inv_id_assoc _ _)).trans
                ((congrArg₂ (· ≫ ·) (CategoryTheory.Functor.mapIso_inv _ _)
                  (Eq.refl _)).trans
                  ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
                    ((congrArg _ ((congrArg₂ (· ≫ ·) (heqToIsoInv _) (Eq.refl _)).trans
                      (heqcancel2 _))).trans
                      (CategoryTheory.Functor.map_id _ _)))))))
      refine (cancel_epi (isoComp hqisoC ⟨op M3⟩
        ((aW.app ⟨op M3⟩).toFunctor.obj ⟨⟨ℓ ≫ ψ⟩⟩)).hom).mp ?_
      haveI : Mono ((g.left.app ⟨op M3⟩).toFunctor.map
          (isoComp eFac ⟨op M3⟩
            ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)).inv ≫
        (isoComp eℓVZ ⟨op M3⟩ ((factor.left.app ⟨op M3⟩).toFunctor.obj
          ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))).inv) := by
        have hmonoInv : ∀ {D : Type (u + 1)} [Category D] {X Y : D} (I : X ≅ Y),
            Mono I.inv := by
          intro D _ X Y I
          refine ⟨fun {Z} f g h => ?_⟩
          have h2 := congrArg (· ≫ I.hom) h
          simp only [CategoryTheory.Category.assoc, Iso.inv_hom_id,
            CategoryTheory.Category.comp_id] at h2
          exact h2
        have hmono1 : Mono ((g.left.app ⟨op M3⟩).toFunctor.map
            (isoComp eFac ⟨op M3⟩
              ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)).inv) :=
          hmonoInv ((g.left.app ⟨op M3⟩).toFunctor.mapIso
            (isoComp eFac ⟨op M3⟩
              ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)))
        have hmono2 : Mono ((isoComp eℓVZ ⟨op M3⟩
            ((factor.left.app ⟨op M3⟩).toFunctor.obj
              ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))).inv) :=
          hmonoInv _
        exact CategoryTheory.mono_comp' hmono1 hmono2
      refine (cancel_mono ((g.left.app ⟨op M3⟩).toFunctor.map
        (isoComp eFac ⟨op M3⟩
          ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)).inv ≫
        (isoComp eℓVZ ⟨op M3⟩ ((factor.left.app ⟨op M3⟩).toFunctor.obj
          ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))).inv)).mp ?_
      have hLHS : ((isoComp hqisoC ⟨op M3⟩
              ((aW.app ⟨op M3⟩).toFunctor.obj ⟨⟨ℓ ≫ ψ⟩⟩)).hom ≫
            ((p.left.app ⟨op M3⟩).toFunctor.map φ1.hom ≫
            (((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).app
              ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩).iso.hom)) ≫
            ((g.left.app ⟨op M3⟩).toFunctor.map
              (isoComp eFac ⟨op M3⟩
                ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)).inv ≫
            (isoComp eℓVZ ⟨op M3⟩ ((factor.left.app ⟨op M3⟩).toFunctor.obj
              ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))).inv) =
          ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
            ((q.left.app ⟨op M3⟩).toFunctor.map φ1W.hom) ≫
          ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map eξV.hom := by
        have hB'' : (p.left.app ⟨op M3⟩).toFunctor.map φ1.hom =
            ((((W.1.W.inclusionOver X).left.vcomp p.left).app
                ⟨op M3⟩).toFunctor.map φ1W.hom ≫
              ((p.left.app ⟨op M3⟩).toFunctor.map
                  (isoComp eℓZ ⟨op M3⟩
                    ((tZ.app ⟨op M3⟩).toFunctor.obj
                      ⟨⟨iSZ3' ≫ iSZ2⟩⟩)).hom ≫
                eqToHom (congrArg (fun φ :
                    (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                      X.X.toSchPseudofunctor => (p.left.app ⟨op M3⟩).toFunctor.obj
                      ((φ.app ⟨op M3⟩).toFunctor.obj
                        (((tZ.vcomp (Z.1.W.inclusionOver
                          (StackOver.twoFibreProduct p g)).left).app
                            ⟨op M3⟩).toFunctor.obj
                          ⟨⟨iSZ3' ≫ iSZ2⟩⟩))) hg'proj))) := by
          show (p.left.app ⟨op M3⟩).toFunctor.map
              (((W.1.W.inclusionOver X).left.app ⟨op M3⟩).toFunctor.map φ1W.hom ≫
                (isoComp eℓZ ⟨op M3⟩
                  ((tZ.app ⟨op M3⟩).toFunctor.obj
                    ⟨⟨iSZ3' ≫ iSZ2⟩⟩)).hom ≫
                eqToHom (congrArg (fun φ :
                    (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                      X.X.toSchPseudofunctor => (φ.app ⟨op M3⟩).toFunctor.obj
                      (((tZ.vcomp (Z.1.W.inclusionOver
                        (StackOver.twoFibreProduct p g)).left).app
                          ⟨op M3⟩).toFunctor.obj
                        ⟨⟨iSZ3' ≫ iSZ2⟩⟩)) hg'proj)) =
            ((((W.1.W.inclusionOver X).left.vcomp p.left).app
                ⟨op M3⟩).toFunctor.map φ1W.hom ≫
              ((p.left.app ⟨op M3⟩).toFunctor.map
                  (isoComp eℓZ ⟨op M3⟩
                    ((tZ.app ⟨op M3⟩).toFunctor.obj
                      ⟨⟨iSZ3' ≫ iSZ2⟩⟩)).hom ≫
                eqToHom (congrArg (fun φ :
                    (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                      X.X.toSchPseudofunctor => (p.left.app ⟨op M3⟩).toFunctor.obj
                      ((φ.app ⟨op M3⟩).toFunctor.obj
                        (((tZ.vcomp (Z.1.W.inclusionOver
                          (StackOver.twoFibreProduct p g)).left).app
                            ⟨op M3⟩).toFunctor.obj
                          ⟨⟨iSZ3' ≫ iSZ2⟩⟩))) hg'proj)))
          exact (CategoryTheory.Functor.map_comp _ _ _).trans
            ((congrArg₂ (· ≫ ·)
              (hcompApp (W.1.W.inclusionOver X).left p.left ⟨op M3⟩ φ1W.hom).symm
              (CategoryTheory.Functor.map_comp _ _ _)).trans
              (congrArg₂ (· ≫ ·) (Eq.refl _)
                (congrArg₂ (· ≫ ·) (Eq.refl _) (CategoryTheory.eqToHom_map _ _))))
        exact (congrArg₂ (· ≫ ·)
            (congrArg₂ (· ≫ ·) (Eq.refl _) (congrArg₂ (· ≫ ·) hB'' (Eq.refl _)))
            (Eq.refl _)).trans
          (((congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) (Eq.refl _)
                (CategoryTheory.Category.assoc _ _ _)) (Eq.refl _)).trans
              ((CategoryTheory.Category.assoc _ _ _).trans
                ((congrArg₂ (· ≫ ·) (Eq.refl _)
                  (CategoryTheory.Category.assoc _ _ _)).trans
                  ((congrArg₂ (· ≫ ·) (Eq.refl _)
                    (congrArg₂ (· ≫ ·) (Eq.refl _)
                      (CategoryTheory.Category.assoc _ _ _))).trans
                    (congrArg₂ (· ≫ ·) (Eq.refl _)
                      (congrArg₂ (· ≫ ·) (Eq.refl _)
                        (CategoryTheory.Category.assoc _ _ _))))))).trans
            (((CategoryTheory.Category.assoc _ _ _).symm.trans
              ((congrArg₂ (· ≫ ·) hnatH (Eq.refl _)).trans
                (CategoryTheory.Category.assoc _ _ _))).trans
              (congrArg₂ (· ≫ ·) (Eq.refl _) hcompYhom.symm)))
      have hRHS : ((isoComp hqisoC ⟨op M3⟩
              ((aW.app ⟨op M3⟩).toFunctor.obj ⟨⟨ℓ ≫ ψ⟩⟩)).hom ≫
            (((liftCoh.app ⟨op M3⟩).toFunctor.obj ⟨⟨ℓ⟩⟩).iso.hom ≫
            (g.left.app ⟨op M3⟩).toFunctor.map φ2.hom)) ≫
            ((g.left.app ⟨op M3⟩).toFunctor.map
              (isoComp eFac ⟨op M3⟩
                ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)).inv ≫
            (isoComp eℓVZ ⟨op M3⟩ ((factor.left.app ⟨op M3⟩).toFunctor.obj
              ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))).inv) =
          ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
            ((q.left.app ⟨op M3⟩).toFunctor.map φ1W.hom) ≫
          ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map eξV.hom := by
        have hliftHom : (((show (schemeStack C).toSchPseudofunctor.StrongTrans
              (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
            TauCeti.Stack.twoFiberProduct.lift p.left g.left
                ((HodgeAtoms.schemeStackMap ψ).vcomp
                  (aW.vcomp (W.1.W.inclusionOver X).left))
                ((HodgeAtoms.schemeStackMap f).vcomp rA)
                ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
                      (W.1.W.inclusionOver X).left).symm p.left) ≪≫
                  (Pseudofunctor.StrongTrans.associator
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW)
                    (W.1.W.inclusionOver X).left p.left) ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW) hqisoC.symm) ≪≫
                  (Pseudofunctor.StrongTrans.associator
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW) q.left
                    (V.W.inclusionOver Y).left).symm ≪≫
                  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                    ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                          (HodgeAtoms.schemeStackMap ψ) hρisoC) q.left) ≪≫
                      (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                          ((HodgeAtoms.schemeStackMap ρ).vcomp aH) q.left ≪≫
                        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                          (HodgeAtoms.schemeStackMap ψ)
                          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
                            aH q.left)) ≪≫
                        (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                          (HodgeAtoms.schemeStackMap ρ) (aH.vcomp q.left)).symm))
                    (V.W.inclusionOver Y).left) ≪≫
                  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq.comm
                    (V.W.inclusionOver Y).left) ≪≫
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f)
                    ((HodgeAtoms.schemeStackMap φ).vcomp aV) (V.W.inclusionOver Y).left) ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap f)
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
                      (V.W.inclusionOver Y).left)) ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap f) hrisoC.symm) ≪≫
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f) rA
                    g.left).symm)).app ⟨op M3⟩).toFunctor.obj ⟨⟨ℓ⟩⟩).iso.hom =
            (((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
                      (W.1.W.inclusionOver X).left).symm p.left) ≪≫
                  (Pseudofunctor.StrongTrans.associator
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW)
                    (W.1.W.inclusionOver X).left p.left) ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW) hqisoC.symm) ≪≫
                  (Pseudofunctor.StrongTrans.associator
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW) q.left
                    (V.W.inclusionOver Y).left).symm ≪≫
                  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                    ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                          (HodgeAtoms.schemeStackMap ψ) hρisoC) q.left) ≪≫
                      (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                          ((HodgeAtoms.schemeStackMap ρ).vcomp aH) q.left ≪≫
                        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                          (HodgeAtoms.schemeStackMap ψ)
                          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
                            aH q.left)) ≪≫
                        (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                          (HodgeAtoms.schemeStackMap ρ) (aH.vcomp q.left)).symm))
                    (V.W.inclusionOver Y).left) ≪≫
                  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq.comm
                    (V.W.inclusionOver Y).left) ≪≫
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f)
                    ((HodgeAtoms.schemeStackMap φ).vcomp aV) (V.W.inclusionOver Y).left) ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap f)
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
                      (V.W.inclusionOver Y).left)) ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap f) hrisoC.symm) ≪≫
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f) rA
                    g.left).symm).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ :=
          TauCeti.Stack.twoFiberProduct.liftIso_hom p.left g.left ((HodgeAtoms.schemeStackMap ψ).vcomp
                  (aW.vcomp (W.1.W.inclusionOver X).left)) ((HodgeAtoms.schemeStackMap f).vcomp rA) ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
                      (W.1.W.inclusionOver X).left).symm p.left) ≪≫
                  (Pseudofunctor.StrongTrans.associator
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW)
                    (W.1.W.inclusionOver X).left p.left) ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW) hqisoC.symm) ≪≫
                  (Pseudofunctor.StrongTrans.associator
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW) q.left
                    (V.W.inclusionOver Y).left).symm ≪≫
                  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                    ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                          (HodgeAtoms.schemeStackMap ψ) hρisoC) q.left) ≪≫
                      (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                          ((HodgeAtoms.schemeStackMap ρ).vcomp aH) q.left ≪≫
                        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                          (HodgeAtoms.schemeStackMap ψ)
                          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
                            aH q.left)) ≪≫
                        (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                          (HodgeAtoms.schemeStackMap ρ) (aH.vcomp q.left)).symm))
                    (V.W.inclusionOver Y).left) ≪≫
                  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq.comm
                    (V.W.inclusionOver Y).left) ≪≫
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f)
                    ((HodgeAtoms.schemeStackMap φ).vcomp aV) (V.W.inclusionOver Y).left) ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap f)
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
                      (V.W.inclusionOver Y).left)) ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap f) hrisoC.symm) ≪≫
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f) rA
                    g.left).symm) ⟨op M3⟩ ⟨⟨ℓ⟩⟩
        have hsq' : (comm.hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ =
            eqToHom (congrArg (fun u : M3 ⟶ H => ((aH.vcomp q.left).app ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_fst_eq) ≫ hisoV.hom ≫ eqToHom (congrArg (fun u : M3 ⟶ A => (((HodgeAtoms.schemeStackMap φ).vcomp aV).app ⟨op M3⟩).toFunctor.obj               ⟨⟨u⟩⟩) e_snd_eq).symm := hsq
        have step1 : (((isoComp hqisoC ⟨op M3⟩ ((aW.app ⟨op M3⟩).toFunctor.obj ⟨⟨ℓ ≫ ψ⟩⟩)).hom ≫ (((liftCoh.app ⟨op M3⟩).toFunctor.obj ⟨⟨ℓ⟩⟩).iso.hom ≫ (g.left.app ⟨op M3⟩).toFunctor.map φ2.hom)) ≫ ((g.left.app ⟨op M3⟩).toFunctor.map (isoComp eFac ⟨op M3⟩ ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)).inv ≫ (isoComp eℓVZ ⟨op M3⟩ ((factor.left.app ⟨op M3⟩).toFunctor.obj ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))).inv)) =
            (((isoComp hqisoC ⟨op M3⟩ ((aW.app ⟨op M3⟩).toFunctor.obj ⟨⟨ℓ ≫ ψ⟩⟩)).hom ≫ ((((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
                      (W.1.W.inclusionOver X).left).symm p.left) ≪≫
                  (Pseudofunctor.StrongTrans.associator
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW)
                    (W.1.W.inclusionOver X).left p.left) ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW) hqisoC.symm) ≪≫
                  (Pseudofunctor.StrongTrans.associator
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW) q.left
                    (V.W.inclusionOver Y).left).symm ≪≫
                  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                    ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                          (HodgeAtoms.schemeStackMap ψ) hρisoC) q.left) ≪≫
                      (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                          ((HodgeAtoms.schemeStackMap ρ).vcomp aH) q.left ≪≫
                        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                          (HodgeAtoms.schemeStackMap ψ)
                          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
                            aH q.left)) ≪≫
                        (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                          (HodgeAtoms.schemeStackMap ρ) (aH.vcomp q.left)).symm))
                    (V.W.inclusionOver Y).left) ≪≫
                  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq.comm
                    (V.W.inclusionOver Y).left) ≪≫
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f)
                    ((HodgeAtoms.schemeStackMap φ).vcomp aV) (V.W.inclusionOver Y).left) ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap f)
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
                      (V.W.inclusionOver Y).left)) ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap f) hrisoC.symm) ≪≫
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f) rA
                    g.left).symm).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ ≫ (g.left.app ⟨op M3⟩).toFunctor.map φ2.hom)) ≫ ((g.left.app ⟨op M3⟩).toFunctor.map (isoComp eFac ⟨op M3⟩ ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)).inv ≫ (isoComp eℓVZ ⟨op M3⟩ ((factor.left.app ⟨op M3⟩).toFunctor.obj ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))).inv)) :=
          congrArg₂ (· ≫ ·)
            (congrArg₂ (· ≫ ·) (Eq.refl _) (congrArg₂ (· ≫ ·) hliftHom (Eq.refl _)))
            (Eq.refl _)
        have step2 : (((isoComp hqisoC ⟨op M3⟩ ((aW.app ⟨op M3⟩).toFunctor.obj ⟨⟨ℓ ≫ ψ⟩⟩)).hom ≫ ((((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
                      (W.1.W.inclusionOver X).left).symm p.left) ≪≫
                  (Pseudofunctor.StrongTrans.associator
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW)
                    (W.1.W.inclusionOver X).left p.left) ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW) hqisoC.symm) ≪≫
                  (Pseudofunctor.StrongTrans.associator
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW) q.left
                    (V.W.inclusionOver Y).left).symm ≪≫
                  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                    ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                          (HodgeAtoms.schemeStackMap ψ) hρisoC) q.left) ≪≫
                      (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                          ((HodgeAtoms.schemeStackMap ρ).vcomp aH) q.left ≪≫
                        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                          (HodgeAtoms.schemeStackMap ψ)
                          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
                            aH q.left)) ≪≫
                        (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                          (HodgeAtoms.schemeStackMap ρ) (aH.vcomp q.left)).symm))
                    (V.W.inclusionOver Y).left) ≪≫
                  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq.comm
                    (V.W.inclusionOver Y).left) ≪≫
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f)
                    ((HodgeAtoms.schemeStackMap φ).vcomp aV) (V.W.inclusionOver Y).left) ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap f)
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
                      (V.W.inclusionOver Y).left)) ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap f) hrisoC.symm) ≪≫
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f) rA
                    g.left).symm).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ ≫ (g.left.app ⟨op M3⟩).toFunctor.map φ2.hom)) ≫ ((g.left.app ⟨op M3⟩).toFunctor.map (isoComp eFac ⟨op M3⟩ ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)).inv ≫ (isoComp eℓVZ ⟨op M3⟩ ((factor.left.app ⟨op M3⟩).toFunctor.obj ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))).inv)) =
            (((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map ((q.left.app ⟨op M3⟩).toFunctor.map φ1W.hom) ≫ ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map eξV.hom) := by
          show (((isoComp hqisoC ⟨op M3⟩ ((aW.app ⟨op M3⟩).toFunctor.obj ⟨⟨ℓ ≫ ψ⟩⟩)).hom ≫ (((((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
                      (W.1.W.inclusionOver X).left).symm p.left)).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ ≫ (((Pseudofunctor.StrongTrans.associator
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW)
                    (W.1.W.inclusionOver X).left p.left)).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ ≫ (((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW) hqisoC.symm)).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ ≫ (((Pseudofunctor.StrongTrans.associator
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW) q.left
                    (V.W.inclusionOver Y).left).symm).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ ≫ (((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                    ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                          (HodgeAtoms.schemeStackMap ψ) hρisoC) q.left) ≪≫
                      (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                          ((HodgeAtoms.schemeStackMap ρ).vcomp aH) q.left ≪≫
                        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                          (HodgeAtoms.schemeStackMap ψ)
                          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
                            aH q.left)) ≪≫
                        (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                          (HodgeAtoms.schemeStackMap ρ) (aH.vcomp q.left)).symm))
                    (V.W.inclusionOver Y).left)).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ ≫ (((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq.comm
                    (V.W.inclusionOver Y).left)).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ ≫ (((Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f)
                    ((HodgeAtoms.schemeStackMap φ).vcomp aV) (V.W.inclusionOver Y).left)).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ ≫ (((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap f)
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
                      (V.W.inclusionOver Y).left))).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ ≫ (((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap f) hrisoC.symm)).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ ≫ (((Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f) rA
                    g.left).symm).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩) ≫ (g.left.app ⟨op M3⟩).toFunctor.map φ2.hom)) ≫ ((g.left.app ⟨op M3⟩).toFunctor.map (isoComp eFac ⟨op M3⟩ ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩)).inv ≫ (isoComp eℓVZ ⟨op M3⟩ ((factor.left.app ⟨op M3⟩).toFunctor.obj ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))).inv)) =
              (((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map ((q.left.app ⟨op M3⟩).toFunctor.map φ1W.hom) ≫ ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map eξV.hom)
          have hc1 : (((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
                      (W.1.W.inclusionOver X).left).symm p.left)).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ = ((p.left.app ⟨op M3⟩).toFunctor.map (𝟙 _)) := rfl
          have hc2 : (((Pseudofunctor.StrongTrans.associator
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW)
                    (W.1.W.inclusionOver X).left p.left)).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ = 𝟙 _ := rfl
          have hc3 : (((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW) hqisoC.symm)).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ = ((isoComp hqisoC ⟨op M3⟩ ((aW.app ⟨op M3⟩).toFunctor.obj ⟨⟨ℓ ≫ ψ⟩⟩)).inv) := by
            rw [hisoComp_inv hqisoC ⟨op M3⟩
              ((aW.app ⟨op M3⟩).toFunctor.obj ⟨⟨ℓ ≫ ψ⟩⟩)]
            rfl
          have hc4 : (((Pseudofunctor.StrongTrans.associator
                    ((HodgeAtoms.schemeStackMap ψ).vcomp aW) q.left
                    (V.W.inclusionOver Y).left).symm).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ = 𝟙 _ := rfl
          have hc5 : (((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                    ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                          (HodgeAtoms.schemeStackMap ψ) hρisoC) q.left) ≪≫
                      (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                          ((HodgeAtoms.schemeStackMap ρ).vcomp aH) q.left ≪≫
                        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                          (HodgeAtoms.schemeStackMap ψ)
                          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
                            aH q.left)) ≪≫
                        (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                          (HodgeAtoms.schemeStackMap ρ) (aH.vcomp q.left)).symm))
                    (V.W.inclusionOver Y).left)).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ = ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map (((q.left.app ⟨op M3⟩).toFunctor.map (isoComp hρisoC ⟨op M3⟩ ⟨⟨ℓ ≫ ψ⟩⟩).hom) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) := by
            rw [hisoComp_hom hρisoC ⟨op M3⟩ ⟨⟨ℓ ≫ ψ⟩⟩]
            rfl
          have hc6 : (((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq.comm
                    (V.W.inclusionOver Y).left)).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ = ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map ((comm.hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩) := by
            rw [hcomm_eq]
            rfl
          have hc7 : (((Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f)
                    ((HodgeAtoms.schemeStackMap φ).vcomp aV) (V.W.inclusionOver Y).left)).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ = 𝟙 _ := rfl
          have hc8 : (((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap f)
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
                      (V.W.inclusionOver Y).left))).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ = 𝟙 _ := rfl
          have hc9 : (((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap f) hrisoC.symm)).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ = ((isoComp hrisoC ⟨op M3⟩ ⟨⟨ℓ ≫ f⟩⟩).inv) := by
            rw [hisoComp_inv hrisoC ⟨op M3⟩ ⟨⟨ℓ ≫ f⟩⟩]
            rfl
          have hc10 : (((Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f) rA
                    g.left).symm).hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩ = 𝟙 _ := rfl
          have hkey : ∀ {D : Type (u + 1)} [Category D]
              {S T U U1 U2 U3 U4 U5 U6 U7 V4 Wt : D}
              {a : S ⟶ T} {x1 x2 : T ⟶ T} {c3 : T ⟶ S} {x4 : S ⟶ S} {c5 : S ⟶ U}
              {c6 : U ⟶ V4} {x7 x8 : V4 ⟶ V4} {c9 : V4 ⟶ Wt} {x10 : Wt ⟶ Wt}
              {m2 : Wt ⟶ U5} {n : U5 ⟶ U3} {rhs1 : S ⟶ U2}
              (a' : T ⟶ S) (c5' : S ⟶ U) (cc : U ⟶ V4) (e1 : U ⟶ U1) (v : U1 ⟶ U7)
              (e2 : U7 ⟶ V4) (qw : U1 ⟶ U2) (ξ : U2 ⟶ U3) (r3 : U3 ⟶ U7)
              (l : U3 ⟶ U4) (gf : U4 ⟶ U5) (gy : U5 ⟶ U6) (hr : U6 ⟶ U7)
              (c9' : V4 ⟶ Wt) (ge : Wt ⟶ U6) (gy' : U6 ⟶ U5) (gf' : U5 ⟶ U4)
              (l' : U4 ⟶ U3),
              x1 = 𝟙 T → x2 = 𝟙 T → c3 = a' → a ≫ a' = 𝟙 S → x4 = 𝟙 S → c5 = c5' →
              c6 = cc → cc = e1 ≫ v ≫ e2 → v = qw ≫ ξ ≫ r3 → r3 = l ≫ gf ≫ gy ≫ hr →
              x7 = 𝟙 V4 → x8 = 𝟙 V4 → c9 = c9' → hr ≫ e2 ≫ c9' ≫ ge = 𝟙 U6 →
              x10 = 𝟙 Wt → m2 = ge ≫ gy' → gy ≫ gy' = 𝟙 U5 → n = gf' ≫ l' →
              gf ≫ gf' = 𝟙 U4 → l ≫ l' = 𝟙 U3 → rhs1 = c5' ≫ e1 ≫ qw →
              (a ≫ ((x1 ≫ x2 ≫ c3 ≫ x4 ≫ c5 ≫ c6 ≫ x7 ≫ x8 ≫ c9 ≫ x10) ≫ m2)) ≫ n =
                rhs1 ≫ ξ := by
            intro D _ S T U U1 U2 U3 U4 U5 U6 U7 V4 Wt a x1 x2 c3 x4 c5 c6 x7 x8 c9 x10 m2 n
              rhs1 a' c5' cc e1 v e2 qw ξ r3 l gf gy hr c9' ge gy' gf' l'
              h1 h2 h3 ha h4 h5 h6 hcc hv hr3 h7 h8 h9 hR h10 hm2 hgy hn hgf hl hrhs
            subst h1 h2 h3 h4 h5 h6 hcc hv hr3 h7 h8 h9 h10 hm2 hn hrhs
            simp only [Category.id_comp, Category.assoc, reassoc_of% ha, reassoc_of% hR,
              reassoc_of% hgy, reassoc_of% hgf, hl, Category.comp_id]
          have hcc : ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
                ((comm.hom.as.app ⟨op M3⟩).toNatTrans.app ⟨⟨ℓ⟩⟩) =
              ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
                  (eqToHom (congrArg (fun u : M3 ⟶ H =>
                    ((aH.vcomp q.left).app ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_fst_eq)) ≫
                ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map hisoV.hom ≫
                ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
                  (eqToHom (congrArg (fun u : M3 ⟶ A =>
                    (((HodgeAtoms.schemeStackMap φ).vcomp aV).app ⟨op M3⟩).toFunctor.obj
                      ⟨⟨u⟩⟩) e_snd_eq).symm) := by
            rw [hsq']
            exact (CategoryTheory.Functor.map_comp _ _ _).trans
              (congrArg₂ (· ≫ ·) rfl (CategoryTheory.Functor.map_comp _ _ _))
          have hv : ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map hisoV.hom =
              ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
                  ((q.left.app ⟨op M3⟩).toFunctor.map hisoW.hom) ≫
                ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map eξV.hom ≫
                ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map route3V.hom := by
            rw [hhisoVdef]
            exact (CategoryTheory.Functor.map_comp _ _ _).trans
              (congrArg₂ (· ≫ ·) rfl (CategoryTheory.Functor.map_comp _ _ _))
          have hm2 : (g.left.app ⟨op M3⟩).toFunctor.map φ2.hom =
              (g.left.app ⟨op M3⟩).toFunctor.map
                  (eqToHom (congrArg (fun u : M3 ⟶ A =>
                    (rA.app ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_snd_eq)) ≫
                (g.left.app ⟨op M3⟩).toFunctor.map hisoY'3.hom := by
            rw [hφ2def]
            exact CategoryTheory.Functor.map_comp _ _ _
          have hrhs : ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
                ((q.left.app ⟨op M3⟩).toFunctor.map φ1W.hom) =
              ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
                  ((q.left.app ⟨op M3⟩).toFunctor.map
                    (isoComp hρisoC ⟨op M3⟩ ⟨⟨ℓ ≫ ψ⟩⟩).hom ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
                ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
                  (eqToHom (congrArg (fun u : M3 ⟶ H =>
                    ((aH.vcomp q.left).app ⟨op M3⟩).toFunctor.obj ⟨⟨u⟩⟩) e_fst_eq)) ≫
                ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map
                  ((q.left.app ⟨op M3⟩).toFunctor.map hisoW.hom) := by
            simp only [Category.comp_id]
            have e1' : (q.left.app ⟨op M3⟩).toFunctor.map φ1W.hom =
                (q.left.app ⟨op M3⟩).toFunctor.map (isoComp hρisoC ⟨op M3⟩ ⟨⟨ℓ ≫ ψ⟩⟩).hom ≫
                (q.left.app ⟨op M3⟩).toFunctor.map (eqToHom (congrArg (fun g : M3 ⟶ H =>
                    (aH.app ⟨op M3⟩).toFunctor.obj ⟨⟨g⟩⟩) e_fst_eq)) ≫
                (q.left.app ⟨op M3⟩).toFunctor.map hisoW.hom := by
              rw [hφ1Wdef]
              exact (CategoryTheory.Functor.map_comp _ _ _).trans
                (congrArg₂ (· ≫ ·) rfl (CategoryTheory.Functor.map_comp _ _ _))
            exact (congrArg (fun t => ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map t)
                e1').trans
              ((CategoryTheory.Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) rfl
                ((CategoryTheory.Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
                  (congrArg (fun t => ((V.W.inclusionOver Y).left.app ⟨op M3⟩).toFunctor.map t)
                    (CategoryTheory.eqToHom_map _ _)) rfl))))
          exact hkey _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (hc1.trans (CategoryTheory.Functor.map_id _ _)) hc2 hc3 (Iso.hom_inv_id _) hc4 hc5 hc6 hcc hv
            hcompY3hom hc7 hc8 hc9 hnatR hc10 hm2
            ((g.left.app ⟨op M3⟩).toFunctor.mapIso hisoY'3).inv_hom_id rfl
            ((g.left.app ⟨op M3⟩).toFunctor.mapIso (isoComp eFac ⟨op M3⟩
              ((tZ.app ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩))).hom_inv_id
            (Iso.hom_inv_id _) hrhs
        exact step1.trans step2
      exact hLHS.trans hRHS.symm
    have tupleIso : ((liftCoh.app ⟨op M3⟩).toFunctor.obj ⟨⟨ℓ⟩⟩) ≅
        (((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).app
          ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩) :=
      CategoryTheory.Limits.CategoricalPullback.mkIso φ1 φ2 hw1
    refine ⟨ℓ m3, ?_, ?_⟩
    · have hmkStep : ∀ fM : StackInGroupoids.Hom (schemeStack M3)
            (StackOver.twoFibreProduct p g).X,
          StackPoints.mk ⟨Spec (M3.residueField m3),
              ⟨M3.residueField m3, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              (fM.app ⟨op (Spec (M3.residueField m3))⟩).toFunctor.obj
                ⟨⟨M3.fromSpecResidueField m3⟩⟩⟩ =
            StackPoints.mk ⟨M3, hM3,
              (fM.app (.mk (op M3))).toFunctor.obj ⟨⟨𝟙 M3⟩⟩⟩ := by
        intro fM
        refine StackPoints.mk_eq_of_pullback_iso _ _
          ⟨M3.residueField m3, Field.toIsField _, ⟨Iso.refl _⟩⟩ (𝟙 _)
          (M3.fromSpecResidueField m3) ?_
        exact ((Cat.Hom.toNatIso
            ((StackOver.twoFibreProduct p g).X.toSchPseudofunctor.mapId _)).app _).trans
          (((eqToIso (congrArg (fun g : Spec (M3.residueField m3) ⟶ M3 =>
              (fM.app ⟨op (Spec (M3.residueField m3))⟩).toFunctor.obj ⟨⟨g⟩⟩)
              (Category.comp_id _))).symm).trans
            ((Cat.Hom.toNatIso (fM.naturality
              (M3.fromSpecResidueField m3).op.toLoc)).app ⟨⟨𝟙 M3⟩⟩))
      have hrCeq : dmFiniteTypeProperStacks.pointOfScheme
            (StackOver.twoFibreProduct p g).X C rC (ℓ m3) =
          dmFiniteTypeProperStacks.pointOfScheme
            (StackOver.twoFibreProduct p g).X M3
            ((HodgeAtoms.schemeStackMap ℓ).vcomp liftCoh) m3 := by
        rw [dmFiniteTypeProperStacks_pointOfScheme,
          dmFiniteTypeProperStacks_pointOfScheme, hof_vcomp ℓ liftCoh m3,
          StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj,
          StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
        refine Quot.sound ⟨Spec (C.residueField (ℓ m3)),
          ⟨C.residueField (ℓ m3), Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso
            ((StackOver.twoFibreProduct p g).X.toSchPseudofunctor.mapId _)).app _ ≪≫
          ((StackOver.twoFibreProduct p g).X.toSchPseudofunctor.map
            (C.fromSpecResidueField (ℓ m3)).op.toLoc).toFunctor.mapIso
            (asIso ((eCoh.hom.as.app (.mk (op C))).toNatTrans.app ⟨⟨𝟙 C⟩⟩)) ≪≫
          (Cat.Hom.toNatIso
            ((StackOver.twoFibreProduct p g).X.toSchPseudofunctor.mapId _)).symm.app _
      have hξeq : ξZ = dmFiniteTypeProperStacks.pointOfScheme
            (StackOver.twoFibreProduct p g).X M3
            ((HodgeAtoms.schemeStackMap (iSZ3' ≫ iSZ2)).vcomp
              (tZ.vcomp (Z.1.W.inclusionOver
                (StackOver.twoFibreProduct p g)).left)) m3 :=
        hsZeq'.symm.trans
          ((dmFiniteTypeProperStacks_pointOfScheme
            (tZ.vcomp (Z.1.W.inclusionOver
              (StackOver.twoFibreProduct p g)).left) sZ).trans
            ((congrArg (StackPoints.ofScheme
              (tZ.vcomp (Z.1.W.inclusionOver
                (StackOver.twoFibreProduct p g)).left))
              (hiSZ2 (iSZ3' m3)).symm).trans
              ((hof_vcomp (iSZ3' ≫ iSZ2)
                (tZ.vcomp (Z.1.W.inclusionOver
                  (StackOver.twoFibreProduct p g)).left) m3).symm.trans
                (dmFiniteTypeProperStacks_pointOfScheme _ m3).symm)))
      rw [hrCeq, hξeq, hpt_ofScheme, hpt_ofScheme]
      have e1eq : (((HodgeAtoms.schemeStackMap ℓ).vcomp liftCoh).app
            ⟨op M3⟩).toFunctor.obj ⟨⟨𝟙 M3⟩⟩ =
          ((liftCoh.app ⟨op M3⟩).toFunctor.obj ⟨⟨ℓ⟩⟩) :=
        congrArg (fun g : M3 ⟶ C => (liftCoh.app ⟨op M3⟩).toFunctor.obj ⟨⟨g⟩⟩)
          (Category.comp_id ℓ)
      have e2eq : (((HodgeAtoms.schemeStackMap (iSZ3' ≫ iSZ2)).vcomp
              (tZ.vcomp (Z.1.W.inclusionOver
                (StackOver.twoFibreProduct p g)).left)).app
            ⟨op M3⟩).toFunctor.obj ⟨⟨𝟙 M3⟩⟩ =
          (((tZ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left).app
            ⟨op M3⟩).toFunctor.obj ⟨⟨iSZ3' ≫ iSZ2⟩⟩) :=
        congrArg (fun u : M3 ⟶ SZ =>
          (((tZ.vcomp (Z.1.W.inclusionOver
            (StackOver.twoFibreProduct p g)).left).app ⟨op M3⟩).toFunctor.obj
            ⟨⟨u⟩⟩)) (Category.comp_id (iSZ3' ≫ iSZ2))
      have tupleIso' : (((HodgeAtoms.schemeStackMap ℓ).vcomp liftCoh).app
            ⟨op M3⟩).toFunctor.obj ⟨⟨𝟙 M3⟩⟩ ≅
          (((HodgeAtoms.schemeStackMap (iSZ3' ≫ iSZ2)).vcomp
            (tZ.vcomp (Z.1.W.inclusionOver
              (StackOver.twoFibreProduct p g)).left)).app
            ⟨op M3⟩).toFunctor.obj ⟨⟨𝟙 M3⟩⟩ :=
        (eqToIso e1eq).trans (tupleIso.trans (eqToIso e2eq.symm))
      have stepB : StackPoints.mk ⟨M3, hM3,
            (((HodgeAtoms.schemeStackMap ℓ).vcomp liftCoh).app
              (.mk (op M3))).toFunctor.obj ⟨⟨𝟙 M3⟩⟩⟩ =
          StackPoints.mk ⟨M3, hM3,
            (((HodgeAtoms.schemeStackMap (iSZ3' ≫ iSZ2)).vcomp
              (tZ.vcomp (Z.1.W.inclusionOver
                (StackOver.twoFibreProduct p g)).left)).app
              (.mk (op M3))).toFunctor.obj ⟨⟨𝟙 M3⟩⟩⟩ :=
        StackPoints.mk_eq_of_pullback_iso _ _ hM3 (𝟙 _) (𝟙 _)
          (((Cat.Hom.toNatIso
              ((StackOver.twoFibreProduct p g).X.toSchPseudofunctor.mapId _)).app _).trans
            (tupleIso'.trans
              ((Cat.Hom.toNatIso
                ((StackOver.twoFibreProduct p g).X.toSchPseudofunctor.mapId _)).app _).symm))
      exact (hmkStep _).trans (stepB.trans (hmkStep _).symm)
    · have hfc : f (ℓ m3) = (ℓ ≫ f) m3 := rfl
      rw [hfc, e_snd_eq]
      exact hiA2 (iSZ3' m3)
  obtain ⟨hcpt, hcf⟩ := hc
  set x : f.fiber a := hcf ▸ f.asFiber c with hxdef
  have hxc : f.fiberι a x = c :=
    Stacks.AlgebraicGeometry.fiberι_cast_asFiber f c hcf
  have hb := hbranch x
  rw [hxc, hcpt] at hb
  obtain ⟨S1, t1, s1, hs1gen, hs1eq⟩ := hb
  have hs1eq' : dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X S1
        (t1.vcomp ((branch x).1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) s1 =
      ξZ := hs1eq
  -- Two integral closed substacks with the same generic point image are equal.
  have hle : ∀ {V1 V2 : IntegralClosedSubstack (StackOver.twoFibreProduct p g)}
      {η1 : dmFiniteTypeProperStacks.points V1.W.toStack}
      {η2 : dmFiniteTypeProperStacks.points V2.W.toStack},
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V1.W.toStack) η1 Set.univ →
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V2.W.toStack) η2 Set.univ →
      V1.W.pointsMap η1 = V2.W.pointsMap η2 → V1.W ≤ V2.W := by
    intro V1 V2 η1 η2 hgen1 hgen2 heq
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V1.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V1.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (StackOver.twoFibreProduct p g).X) :=
      dmFiniteTypeProperStacks.pointsTopology (StackOver.twoFibreProduct p g).X
    rw [ClosedSubstack.le_iff]
    intro Tloc y hy
    refine IntegralClosedSubstack.map_mem_of_fieldPoints V1 (V1.W.inclusionOver
      (StackOver.twoFibreProduct p g)).left V2.W (fun a => ?_) Tloc ⟨y, hy⟩
    have hcont : Continuous V1.W.pointsMap := V1.W.pointsMap_embedding.continuous
    have hqa : (show dmFiniteTypeProperStacks.points V1.W.toStack from
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ closure ({η1} : Set _) := by
      rw [hgen1]; exact Set.mem_univ _
    have hmem1 : V1.W.pointsMap (show dmFiniteTypeProperStacks.points V1.W.toStack from
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ closure ({V1.W.pointsMap η1} : Set _) := by
      have h := image_closure_subset_closure_image hcont (Set.mem_image_of_mem _ hqa)
      rwa [Set.image_singleton] at h
    rw [heq] at hmem1
    have hsub : closure ({V2.W.pointsMap η2} :
        Set (dmFiniteTypeProperStacks.points (StackOver.twoFibreProduct p g).X)) ⊆
        Set.range V2.W.pointsMap :=
      closure_minimal (Set.singleton_subset_iff.mpr ⟨η2, rfl⟩)
        V2.W.pointsMap_isClosed_range
    obtain ⟨qb, hqb⟩ := hsub hmem1
    obtain ⟨b, hb⟩ := Quot.exists_rep qb
    have hmk1 : V1.W.pointsMap (show dmFiniteTypeProperStacks.points V1.W.toStack from
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
        (show dmFiniteTypeProperStacks.points (StackOver.twoFibreProduct p g).X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) := rfl
    have hmk2 : V2.W.pointsMap qb =
        (show dmFiniteTypeProperStacks.points (StackOver.twoFibreProduct p g).X from
          Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) := by
      rw [← hb]; rfl
    exact ClosedSubstack.mem_of_points_eq V2.W ⟨a.S, a.isSpecOfField, a.x.obj⟩
      ⟨b.S, b.isSpecOfField, b.x.obj⟩ (hmk1.symm.trans (hqb.symm.trans hmk2)) b.x.property
  have hpt1 : (branch x).1.W.pointsMap
        (dmFiniteTypeProperStacks.pointOfScheme (branch x).1.W.toStack S1 t1 s1) =
      Z.1.W.pointsMap ηZ :=
    calc (branch x).1.W.pointsMap
          (dmFiniteTypeProperStacks.pointOfScheme (branch x).1.W.toStack S1 t1 s1)
        = ξZ := (hpointsMap (branch x).1.W S1 t1 s1).trans hs1eq'
      _ = Z.1.W.pointsMap ηZ :=
          hsZeq'.symm.trans (hpointsMap Z.1.W SZ tZ sZ).symm
  have hsub_eq : (branch x).1 = Z.1 :=
    integralClosedSubstack_eq_of_W_eq (le_antisymm
      (hle hs1gen hsZgen hpt1) (hle hsZgen hs1gen hpt1.symm))
  exact ⟨x, Subtype.ext hsub_eq⟩

end HodgeAtoms.Stack
