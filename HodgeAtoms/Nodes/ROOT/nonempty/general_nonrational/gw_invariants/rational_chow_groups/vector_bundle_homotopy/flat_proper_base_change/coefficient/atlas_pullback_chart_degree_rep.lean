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
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_pullback_chart_degree_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_pullback_chart_degree_r_at_y
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api
import HodgeAtoms.Nodes.Stack.transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_fibre_product_atlas_comparison_map_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_fibre_product_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupoidSchemeDerealization.SpaceRestriction
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift_comm_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.comparison_cell_app
import HodgeAtoms.Nodes.Stack.transport.equiv_obj_iso_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u


/-- The fibre of the coherent `C`-chart `rC` over the residue-field
point at a fibre point `x` of `f` over `a` is represented by the
scheme pullback over `Spec κ(x)` of finite scheme representations of
the fibres of `aH` over the generic point of `W` and of `rA` over the
point of `Y'`, with finranks `m` and `t` respectively, compatibly with
the structure map to `Spec κ(x)`. Coherence (`hrCcoh`, as exported by
`flatProperAtlasPullbackCMaps`) identifies `rC` with the lift to `X'`
of its two legs with the 2-cell built from the `q/p` compatibility,
`aW ≅ ρ;aH`, the 2-cell of the square exhibiting `C` as `H ×_V A`,
and the inverse of `rA;g ≅ φ;aV;inclV`; the two projection
comparisons alone do not. Step of
`flatProperAtlasPullbackChartDegree`. -/
@[blueprint "stack_flat_proper_atlas_pullback_chart_degree_rep"]
theorem flatProperAtlasPullbackChartDegreeRep     {K : Type u} [Field K]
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
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) = t)
    (C : Scheme.{u}) (hCnoeth : IsLocallyNoetherian C) (f : C ⟶ A)
    (hfFin : IsFinite f) (hfFlat : Flat f)
    (branch : f.fiber a →
      {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        IsInverseImageComponent g' W.1 Z})
    (hF : Finite (f.fiber a))
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (ψ : C ⟶ U_W)
    (pC : (schemeStack C).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g'.left (W.1.W.inclusionOver X).left))
    (hpC : IsRepresentableWith (HoldsViaSome @Etale) pC)
    (hrCiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      rC (pC.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g'.left
        (W.1.W.inclusionOver X).left))))
    (hcartC : IsTwoCartesian (HodgeAtoms.schemeStackMap (ψ ≫ ρ)) (HodgeAtoms.schemeStackMap f)
      (aH.vcomp q.left) ((HodgeAtoms.schemeStackMap φ).vcomp aV))
    (hpullC : CategoryTheory.IsPullback ψ f h φ)
    (hfibGenC : ∀ x : f.fiber a, f.fiberι a x ∈ genericPoints C)
    (hψGen : ∀ x : f.fiber a, ψ (f.fiberι a x) ∈ genericPoints U_W)
    (hψWgen : ∀ x : f.fiber a, IsSubstackGenericPointImage X.X W.1.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X U_W
        (aW.vcomp (W.1.W.inclusionOver X).left) (ψ (f.fiberι a x))))
    (hrCcomp : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := X.X.toSchPseudofunctor))
      (rC.vcomp g'.left)
      ((HodgeAtoms.schemeStackMap ψ).vcomp
        (aW.vcomp (W.1.W.inclusionOver X).left))))
    (hbranchGen : ∀ x : f.fiber a, IsSubstackGenericPointImage
      (StackOver.twoFibreProduct p g).X (branch x).1.W
        (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C rC
          (f.fiberι a x)))
    (hrCsnd : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA)))
    (hrCcoh : ∃ (hqiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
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
    (hcover : ∀ Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        IsInverseImageComponent g' W.1 Z},
      Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z.1) = T.1 → ∃ x, branch x = Z)
    :
    ∀ x : f.fiber a,
      ∃ (T_H T_A : Scheme.{u})
        (R_H : SpaceRep aH ((((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x)))).vcomp (HodgeAtoms.schemeStackMap (ψ ≫ ρ))).vcomp aH)) (e_H : yoneda.obj T_H ≅ R_H.space)
        (hfin_H : IsFinite (yoneda.preimage (e_H.hom ≫ R_H.toBase)))
        (R_A : SpaceRep rA ((((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x)))).vcomp (HodgeAtoms.schemeStackMap f)).vcomp rA)) (e_A : yoneda.obj T_A ≅ R_A.space)
        (hfin_A : IsFinite (yoneda.preimage (e_A.hom ≫ R_A.toBase)))
        (R_C : SpaceRep rC (((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x)))).vcomp rC))
        (e_C : yoneda.obj (Limits.pullback (yoneda.preimage (e_H.hom ≫ R_H.toBase)) (yoneda.preimage (e_A.hom ≫ R_A.toBase))) ≅ R_C.space),
        IsFinite (yoneda.preimage (e_C.hom ≫ R_C.toBase)) ∧
        yoneda.preimage (e_C.hom ≫ R_C.toBase) =
          Limits.pullback.snd (yoneda.preimage (e_H.hom ≫ R_H.toBase)) (yoneda.preimage (e_A.hom ≫ R_A.toBase)) ≫ (yoneda.preimage (e_A.hom ≫ R_A.toBase)) := by
  intro x
  have hclosure := flatProperAtlasPullbackChartDegreeClosure hX hY hY' p hp g hg g' hg'proj hg'
    hX' hp' k l W T V hT q hqfac U_W U_V h hf hfl e aW aV hred hint hgenV hgenW haV haW hcomm
    hdegW h0e H aH ρ m hm haH hdegH hρ hfull A hAnoeth a rA b φ t pA hpt hpA hrAiso haGen
    haUnique hbGen hφFlat hφa hrAcomp hTgenA hVgenb hdegt C hCnoeth f hfFin hfFlat branch hF
    rC ψ pC hpC hrCiso hcartC hpullC hfibGenC hψGen hψWgen hrCcomp hbranchGen hrCsnd hcover x
  have hdegAtW : finitePointFiberDegree aH
      (((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))).vcomp
        (HodgeAtoms.schemeStackMap (ψ ≫ ρ))).vcomp aH) = m :=
    hdegH (C.residueField (f.fiberι a x)) _ hclosure
  have hdegAtY : finitePointFiberDegree rA
      (((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))).vcomp
        (HodgeAtoms.schemeStackMap f)).vcomp rA) = t :=
    flatProperAtlasPullbackChartDegreeRAtY hX hY hY' p hp g hg g' hg'proj hg'
      hX' hp' k l W T V hT q hqfac U_W U_V h hf hfl e aW aV hred hint hgenV hgenW haV haW hcomm
      hdegW h0e H aH ρ m hm haH hdegH hρ hfull A hAnoeth a rA b φ t pA hpt hpA hrAiso haGen
      haUnique hbGen hφFlat hφa hrAcomp hTgenA hVgenb hdegt C hCnoeth f hfFin hfFlat branch hF
      rC ψ pC hpC hrCiso hcartC hpullC hfibGenC hψGen hψWgen hrCcomp hbranchGen hrCsnd hcover x
  obtain ⟨R_H, T_H, e_H, hfin_H, -⟩ := exists_nonempty_finite_fiber_of_ne_zero aH
    (((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))).vcomp
      (HodgeAtoms.schemeStackMap (ψ ≫ ρ))).vcomp aH)
    (by rw [hdegAtW]; exact hm.ne')
  obtain ⟨R_A, T_A, e_A, hfin_A, -⟩ := exists_nonempty_finite_fiber_of_ne_zero rA
    (((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))).vcomp
      (HodgeAtoms.schemeStackMap f)).vcomp rA)
    (by rw [hdegAtY]; exact hpt.ne')
  obtain ⟨hqiso, hρiso, hriso, sq, ⟨hrCiso⟩⟩ := hrCcoh
  set L0 := twoFibreProductLift.{u, u + 1, u, u + 1} (aH.vcomp q.left) ((HodgeAtoms.schemeStackMap φ).vcomp aV)
    ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
    (HodgeAtoms.schemeStackMap f) (HodgeAtoms.cartesianSquareCell sq) with hL0def
  have hL0 : ∀ b : Scheme.{u}ᵒᵖ, ((L0.app ⟨b⟩).toFunctor).IsEquivalence := by
    intro b
    show ((twoFibreProductLift.{u, u + 1, u, u + 1} (aH.vcomp q.left)
      ((HodgeAtoms.schemeStackMap φ).vcomp aV)
      ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
      (HodgeAtoms.schemeStackMap f) (HodgeAtoms.cartesianSquareCell sq)).app
        ⟨b⟩).toFunctor.IsEquivalence
    rw [← HodgeAtoms.cartesianSquareCell_eq]
    exact twoCartesianSquareAt_lift_app_isEquivalence sq.square _ _ sq.apex_eq
      sq.fst_heq sq.snd_heq ⟨b⟩
  set R0 : SpaceRep (aH.vcomp q.left) ((HodgeAtoms.schemeStackMap φ).vcomp aV) := {
    space := yoneda.obj C
    isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj C
    equiv := fun b => (L0.app ⟨b⟩).toFunctor
    isEquivalence := hL0
    naturality := fun u => Cat.Hom.toNatIso (L0.naturality u.toLoc) } with hR0def
  have hkV : ∀ b : Scheme.{u}ᵒᵖ,
      (((V.W.inclusionOver Y).left).app ⟨b⟩).toFunctor.FullyFaithful :=
    closedSubstack_inclusionOver_fullyFaithful Y V.W
  let ρR : @CategoryTheory.Iso _ Pseudofunctor.StrongTrans.homCategory
      ((aH.vcomp q.left).vcomp (V.W.inclusionOver Y).left)
      ((aH.vcomp (W.1.W.inclusionOver X).left).vcomp p.left) :=
    (Pseudofunctor.StrongTrans.associator aH q.left (V.W.inclusionOver Y).left) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) aH hqiso ≪≫
        (Pseudofunctor.StrongTrans.associator aH (W.1.W.inclusionOver X).left
          p.left).symm
  let σR : @CategoryTheory.Iso _ Pseudofunctor.StrongTrans.homCategory
      (((HodgeAtoms.schemeStackMap φ).vcomp aV).vcomp (V.W.inclusionOver Y).left)
      (rA.vcomp g.left) :=
    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
      (V.W.inclusionOver Y).left) ≪≫ hriso.symm
  set R : SpaceRep ((aH.vcomp (W.1.W.inclusionOver X).left).vcomp p.left) (rA.vcomp g.left) :=
    spaceRep_transport ρR σR hkV R0 with hRdef
  have thinH (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x y : (schemeStack H).toSchPseudofunctor.obj b) (k l : x ⟶ y) : k = l := by
    let x' : ULift.{u + 1} (Discrete ((yoneda.obj H).obj b.as)) := x
    let y' : ULift.{u + 1} (Discrete ((yoneda.obj H).obj b.as)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
  have thinA (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x y : (schemeStack A).toSchPseudofunctor.obj b) (k l : x ⟶ y) : k = l := by
    let x' : ULift.{u + 1} (Discrete ((yoneda.obj A).obj b.as)) := x
    let y' : ULift.{u + 1} (Discrete ((yoneda.obj A).obj b.as)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
  -- The first projection of the representation `R` is `ψ ; ρ`, with identity components.
  let J1 : R.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        ((aH.vcomp (W.1.W.inclusionOver X).left).vcomp p.left) (rA.vcomp g.left) ≅
      (HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun x => Iso.refl _)
        (by intros; exact thinH b _ _ _ _)))
      (by intros; ext x; exact thinH _ _ _ _ _)
  -- The second projection of the representation `R` is `f`, with identity components.
  let J2 : R.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        ((aH.vcomp (W.1.W.inclusionOver X).left).vcomp p.left) (rA.vcomp g.left) ≅
      HodgeAtoms.schemeStackMap f :=
    Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun x => Iso.refl _)
        (by intros; exact thinA b _ _ _ _)))
      (by intros; ext x; exact thinA _ _ _ _ _)
  let ξ1 : (R.bicategoricalEquivalence.hom ≫
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        ((aH.vcomp (W.1.W.inclusionOver X).left).vcomp p.left) (rA.vcomp g.left) ≫
          (aH.vcomp (W.1.W.inclusionOver X).left))) ≅
      ((HodgeAtoms.schemeStackMap ψ).vcomp (aW.vcomp (W.1.W.inclusionOver X).left)) :=
    (Pseudofunctor.StrongTrans.associator R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        ((aH.vcomp (W.1.W.inclusionOver X).left).vcomp p.left) (rA.vcomp g.left))
      (aH.vcomp (W.1.W.inclusionOver X).left)).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) J1 (aH.vcomp (W.1.W.inclusionOver X).left) ≪≫
      Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) (HodgeAtoms.schemeStackMap ρ)
        (aH.vcomp (W.1.W.inclusionOver X).left) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (HodgeAtoms.schemeStackMap ψ)
        ((Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ) aH (W.1.W.inclusionOver X).left).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hρiso.symm (W.1.W.inclusionOver X).left)
  let ξ2 : (R.bicategoricalEquivalence.hom ≫
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        ((aH.vcomp (W.1.W.inclusionOver X).left).vcomp p.left) (rA.vcomp g.left) ≫ rA)) ≅
      ((HodgeAtoms.schemeStackMap f).vcomp rA) :=
    (Pseudofunctor.StrongTrans.associator R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        ((aH.vcomp (W.1.W.inclusionOver X).left).vcomp p.left) (rA.vcomp g.left))
      rA).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) J2 rA
  -- The comparison 2-cell of `R` appearing in the coherence condition.
  let θR := (α_ R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        ((aH.vcomp (W.1.W.inclusionOver X).left).vcomp p.left) (rA.vcomp g.left) ≫
          (aH.vcomp (W.1.W.inclusionOver X).left)) p.left) ≪≫
    Bicategory.whiskerLeftIso R.bicategoricalEquivalence.hom
      ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((aH.vcomp (W.1.W.inclusionOver X).left).vcomp p.left) (rA.vcomp g.left))
          (aH.vcomp (W.1.W.inclusionOver X).left) p.left) ≪≫
        twoFibreProductComm.{u, u + 1}
          ((aH.vcomp (W.1.W.inclusionOver X).left).vcomp p.left) (rA.vcomp g.left) ≪≫
          (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            ((aH.vcomp (W.1.W.inclusionOver X).left).vcomp p.left) (rA.vcomp g.left))
            rA g.left).symm) ≪≫
    (α_ R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        ((aH.vcomp (W.1.W.inclusionOver X).left).vcomp p.left) (rA.vcomp g.left) ≫ rA)
        g.left).symm
  set cellBig : @CategoryTheory.Iso _ Pseudofunctor.StrongTrans.homCategory
      (((HodgeAtoms.schemeStackMap ψ).vcomp
        (aW.vcomp (W.1.W.inclusionOver X).left)).vcomp p.left)
      (((HodgeAtoms.schemeStackMap f).vcomp rA).vcomp g.left) :=
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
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
        g.left).symm with hcellBigdef
  set Lr : (schemeStack C).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left g.left :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left _ _ cellBig with hLrdef
  have hrCiso' : @CategoryTheory.Iso _ Pseudofunctor.StrongTrans.homCategory rC Lr := hrCiso
  set e1L : Lr ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left ≅
      R.bicategoricalEquivalence.hom ≫
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((aH.vcomp (W.1.W.inclusionOver X).left).vcomp p.left) (rA.vcomp g.left) ≫
          (aH.vcomp (W.1.W.inclusionOver X).left)) :=
    twoFibreProductLift_fstIso.{u, u + 1, u, u + 1} p.left g.left _ _ cellBig ≪≫ ξ1.symm with he1Ldef
  set e2L : Lr ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left ≅
      R.bicategoricalEquivalence.hom ≫
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          ((aH.vcomp (W.1.W.inclusionOver X).left).vcomp p.left) (rA.vcomp g.left) ≫ rA) :=
    twoFibreProductLift_sndIso.{u, u + 1, u, u + 1} p.left g.left _ _ cellBig ≪≫ ξ2.symm with he2Ldef
  have hrC1 : @CategoryTheory.Iso _ Pseudofunctor.StrongTrans.homCategory
      (rC.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left))
      ((HodgeAtoms.schemeStackMap ψ).vcomp (aW.vcomp (W.1.W.inclusionOver X).left)) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hrCiso' _ ≪≫ twoFibreProductLift_fstIso.{u, u + 1, u, u + 1} p.left g.left _ _ cellBig
  have hrC2 : @CategoryTheory.Iso _ Pseudofunctor.StrongTrans.homCategory
      (rC.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left))
      ((HodgeAtoms.schemeStackMap f).vcomp rA) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hrCiso' _ ≪≫
      twoFibreProductLift_sndIso.{u, u + 1, u, u + 1} p.left g.left _ _ cellBig
  have hkW : ∀ b : Scheme.{u}ᵒᵖ,
      (((W.1.W.inclusionOver X).left).app ⟨b⟩).toFunctor.FullyFaithful :=
    closedSubstack_inclusionOver_fullyFaithful X W.1.W
  have hkId : ∀ (F : SchPseudofunctor.{u}) (b : Scheme.{u}ᵒᵖ),
      ((Pseudofunctor.StrongTrans.id F).app ⟨b⟩).toFunctor.FullyFaithful := by
    intro F b
    exact Functor.FullyFaithful.id _
  have hξW : @CategoryTheory.Iso _ Pseudofunctor.StrongTrans.homCategory
      (((HodgeAtoms.schemeStackMap ψ).vcomp
        (HodgeAtoms.schemeStackMap ρ)).vcomp aH)
      ((HodgeAtoms.schemeStackMap ψ).vcomp aW) :=
    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
      (HodgeAtoms.schemeStackMap ρ) aH) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (HodgeAtoms.schemeStackMap ψ) hρiso.symm
  let σpt1 : @CategoryTheory.Iso _ Pseudofunctor.StrongTrans.homCategory
      ((((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))).vcomp
        (HodgeAtoms.schemeStackMap (ψ ≫ ρ))).vcomp aH).vcomp
        (W.1.W.inclusionOver X).left)
      (((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))).vcomp rC).vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)) :=
    (Pseudofunctor.StrongTrans.associator
      ((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))).vcomp
        (HodgeAtoms.schemeStackMap (ψ ≫ ρ))) aH (W.1.W.inclusionOver X).left) ≪≫
      (Pseudofunctor.StrongTrans.associator
        (HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x)))
        (HodgeAtoms.schemeStackMap (ψ ≫ ρ))
        (aH.vcomp (W.1.W.inclusionOver X).left)) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x)))
        (Pseudofunctor.StrongTrans.associator
          ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ)) aH
          (W.1.W.inclusionOver X).left).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x)))
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hξW
          (W.1.W.inclusionOver X).left) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x)))
        (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
          (W.1.W.inclusionOver X).left) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x)))
        hrC1).symm ≪≫
      (Pseudofunctor.StrongTrans.associator
        (HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))) rC
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)).symm
  let R1 : SpaceRep (aH.vcomp (W.1.W.inclusionOver X).left)
      (((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))).vcomp rC) ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) :=
    spaceRep_transport (Iso.refl _) σpt1 hkW R_H
  let σpt2 : @CategoryTheory.Iso _ Pseudofunctor.StrongTrans.homCategory
      ((((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))).vcomp
        (HodgeAtoms.schemeStackMap f)).vcomp rA).vcomp
        (Pseudofunctor.StrongTrans.id _))
      (((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))).vcomp rC).vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left)) :=
    (Pseudofunctor.StrongTrans.rightUnitor
        (((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))).vcomp
          (HodgeAtoms.schemeStackMap f)).vcomp rA)) ≪≫
      (Pseudofunctor.StrongTrans.associator
        (HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x)))
        (HodgeAtoms.schemeStackMap f) rA) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x)))
        hrC2).symm ≪≫
      (Pseudofunctor.StrongTrans.associator
        (HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))) rC
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left)).symm
  let R2 : SpaceRep rA
      (((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))).vcomp rC) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left) :=
    spaceRep_transport (Pseudofunctor.StrongTrans.rightUnitor rA) σpt2 (hkId _) R_A
  have hcell : cellBig.hom =
      ξ1.inv ▷ p.left ≫ θR.hom ≫ ξ2.hom ▷ g.left := by
    ext b x
    have hθ : (θR.hom.as.app b).toNatTrans.app x = ((R.equiv b.as).obj x).iso.hom :=
      SpaceRep.comparisonCell_app (aH.vcomp (W.1.W.inclusionOver X).left) p.left rA g.left R
        b.as x
    have hT : ((R.equiv b.as).obj x).iso.hom =
        (ρR.inv.as.app b).toNatTrans.app ((R0.equiv b.as).obj x).fst ≫
          ((V.W.inclusionOver Y).left.app b).toFunctor.map ((R0.equiv b.as).obj x).iso.hom ≫
          (σR.hom.as.app b).toNatTrans.app ((R0.equiv b.as).obj x).snd :=
      spaceRep_transport_equiv_obj_iso_hom ρR σR hkV R0 b.as x
    -- Identity-component facts: associators/unitors cancel.
    have hρR : ∀ y, (ρR.inv.as.app b).toNatTrans.app y =
        (hqiso.inv.as.app b).toNatTrans.app ((aH.app b).toFunctor.obj y) := by
      intro y
      -- ρR.inv = α ≫ (aH ◁ hqiso.inv) ≫ α⁻¹; Cat.whiskerLeft_app gives the middle.
      change (𝟙 _ ≫ (hqiso.inv.as.app b).toNatTrans.app
          ((aH.app b).toFunctor.obj y)) ≫ 𝟙 _ = _
      simp only [Category.id_comp, Category.comp_id]
    have hσR : ∀ z, (σR.hom.as.app b).toNatTrans.app z =
        (hriso.inv.as.app b).toNatTrans.app z := by
      intro z
      change 𝟙 _ ≫ (hriso.inv.as.app b).toNatTrans.app z = _
      simp only [Category.id_comp]
    -- iso.hom of the lift is definitionally the cell (see twoFibreProductLift_app_obj_iso_hom).
    have hR0 : ((R0.equiv b.as).obj x).iso.hom =
        ((HodgeAtoms.cartesianSquareCell sq).hom.as.app b).toNatTrans.app x :=
      rfl
    have hsq : sq.comm = HodgeAtoms.cartesianSquareCell sq :=
      (HodgeAtoms.cartesianSquareCell_eq_comm sq).symm
    -- ξ1: open (associator/whisker identity component; assessment fallback helper).
    have hξ1 : (ξ1.inv.as.app b).toNatTrans.app x =
        ((W.1.W.inclusionOver X).left.app b).toFunctor.map
          ((hρiso.hom.as.app b).toNatTrans.app
            (((HodgeAtoms.schemeStackMap ψ).app b).toFunctor.obj x)) := by
      change (((((W.1.W.inclusionOver X).left.app b).toFunctor.map
          ((hρiso.hom.as.app b).toNatTrans.app _) ≫ 𝟙 _) ≫ 𝟙 _) ≫
          ((aH.vcomp (W.1.W.inclusionOver X).left).app b).toFunctor.map (𝟙 _)) ≫ 𝟙 _ = _
      simp only [CategoryTheory.Functor.map_id, Category.comp_id]
      exact Category.comp_id _
    have hξ2 : (ξ2.hom.as.app b).toNatTrans.app x = 𝟙 _ := by
      change 𝟙 _ ≫ (rA.app b).toFunctor.map (𝟙 _) = 𝟙 _
      simp only [CategoryTheory.Functor.map_id, Category.comp_id]
    have hg2 : (g.left.app b).toFunctor.map ((ξ2.hom.as.app b).toNatTrans.app x) = 𝟙 _ := by
      rw [hξ2]
      exact CategoryTheory.Functor.map_id _ _
    -- hL: open (cellBig component expansion; assessment fallback helper).
    have hL : (cellBig.hom.as.app b).toNatTrans.app x =
        (hqiso.inv.as.app b).toNatTrans.app
            ((((HodgeAtoms.schemeStackMap ψ).vcomp aW).app b).toFunctor.obj x) ≫
          ((V.W.inclusionOver Y).left.app b).toFunctor.map ((q.left.app b).toFunctor.map
            ((hρiso.hom.as.app b).toNatTrans.app
              (((HodgeAtoms.schemeStackMap ψ).app b).toFunctor.obj x))) ≫
          ((V.W.inclusionOver Y).left.app b).toFunctor.map
            ((sq.comm.hom.as.app b).toNatTrans.app x) ≫
          (hriso.inv.as.app b).toNatTrans.app
            (((HodgeAtoms.schemeStackMap f).app b).toFunctor.obj x) := by
      change (p.left.app b).toFunctor.map (𝟙 _) ≫ (𝟙 _ ≫
        ((hqiso.inv.as.app b).toNatTrans.app _ ≫ (𝟙 _ ≫
        (((V.W.inclusionOver Y).left.app b).toFunctor.map ((q.left.app b).toFunctor.map
            ((hρiso.hom.as.app b).toNatTrans.app _) ≫ (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _))) ≫
        (((V.W.inclusionOver Y).left.app b).toFunctor.map
            ((sq.comm.hom.as.app b).toNatTrans.app x) ≫
        (𝟙 _ ≫ (𝟙 _ ≫ ((hriso.inv.as.app b).toNatTrans.app _ ≫ 𝟙 _)))))))) = _
      simp only [CategoryTheory.Functor.map_id, Category.comp_id]
      refine Eq.trans (Category.id_comp _) ?_
      refine Eq.trans (Category.id_comp _) ?_
      refine Eq.trans (congrArg (fun t => _ ≫ t) (Category.id_comp _)) ?_
      refine Eq.trans (congrArg (fun t => _ ≫ (t ≫ _))
        (congrArg ((V.W.inclusionOver Y).left.app b).toFunctor.map
          (Category.comp_id _))) ?_
      refine Eq.trans (congrArg (fun t => _ ≫ (_ ≫ (_ ≫ t))) (Category.id_comp _)) ?_
      refine Eq.trans (congrArg (fun t => _ ≫ (_ ≫ (_ ≫ t))) (Category.id_comp _)) ?_
      refine Eq.trans (congrArg (fun t => _ ≫ (_ ≫ (_ ≫ t))) (Category.comp_id _)) ?_
      rfl
    have hnat : (p.left.app b).toFunctor.map (((W.1.W.inclusionOver X).left.app b).toFunctor.map
          ((hρiso.hom.as.app b).toNatTrans.app
            (((HodgeAtoms.schemeStackMap ψ).app b).toFunctor.obj x))) ≫
          (hqiso.inv.as.app b).toNatTrans.app
            ((aH.app b).toFunctor.obj ((R0.equiv b.as).obj x).fst) =
        (hqiso.inv.as.app b).toNatTrans.app
            ((((HodgeAtoms.schemeStackMap ψ).vcomp aW).app b).toFunctor.obj x) ≫
          ((V.W.inclusionOver Y).left.app b).toFunctor.map ((q.left.app b).toFunctor.map
            ((hρiso.hom.as.app b).toNatTrans.app
              (((HodgeAtoms.schemeStackMap ψ).app b).toFunctor.obj x))) :=
      (hqiso.inv.as.app b).toNatTrans.naturality _
    have hfst : ((R0.equiv b.as).obj x).fst =
        (((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ)).app b).toFunctor.obj
          x :=
      twoFibreProductLift_app_obj_fst.{u, u + 1, u, u + 1} (aH.vcomp q.left)
        ((HodgeAtoms.schemeStackMap φ).vcomp aV)
        ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
        (HodgeAtoms.schemeStackMap f) (HodgeAtoms.cartesianSquareCell sq) b x
    have hsnd : ((R0.equiv b.as).obj x).snd =
        ((HodgeAtoms.schemeStackMap f).app b).toFunctor.obj x :=
      twoFibreProductLift_app_obj_snd.{u, u + 1, u, u + 1} (aH.vcomp q.left)
        ((HodgeAtoms.schemeStackMap φ).vcomp aV)
        ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
        (HodgeAtoms.schemeStackMap f) (HodgeAtoms.cartesianSquareCell sq) b x
    have hcompP : (p.left.app b).toFunctor.map
          (((W.1.W.inclusionOver X).left.app b).toFunctor.map
            ((hρiso.hom.as.app b).toNatTrans.app
              (((HodgeAtoms.schemeStackMap ψ).app b).toFunctor.obj x))) ≫
        (((hqiso.inv.as.app b).toNatTrans.app
          ((aH.app b).toFunctor.obj ((R0.equiv b.as).obj x).fst) ≫
        (((V.W.inclusionOver Y).left.app b).toFunctor.map
          ((sq.comm.hom.as.app b).toNatTrans.app x) ≫
        (hriso.inv.as.app b).toNatTrans.app ((R0.equiv b.as).obj x).snd)) ≫ 𝟙 _) =
      (p.left.app b).toFunctor.map
          (((W.1.W.inclusionOver X).left.app b).toFunctor.map
            ((hρiso.hom.as.app b).toNatTrans.app
              (((HodgeAtoms.schemeStackMap ψ).app b).toFunctor.obj x))) ≫
        ((hqiso.inv.as.app b).toNatTrans.app
          ((aH.app b).toFunctor.obj ((R0.equiv b.as).obj x).fst) ≫
        (((V.W.inclusionOver Y).left.app b).toFunctor.map
          ((sq.comm.hom.as.app b).toNatTrans.app x) ≫
        (hriso.inv.as.app b).toNatTrans.app ((R0.equiv b.as).obj x).snd)) :=
      congrArg _ (Category.comp_id _)
    -- Assembly: rewrite, then naturality of hqiso.inv (open: map_id / reassoc coercion).
    refine hL.trans ?_
    change _ = (p.left.app b).toFunctor.map ((ξ1.inv.as.app b).toNatTrans.app x) ≫
      (θR.hom.as.app b).toNatTrans.app x ≫
        (g.left.app b).toFunctor.map ((ξ2.hom.as.app b).toNatTrans.app x)
    rw [hξ1, hθ, hT, hρR, hσR, hR0, ← hsq]
    erw [hg2]
    refine Eq.trans ?_ hcompP.symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ ((reassoc_of% hnat)
      (((V.W.inclusionOver Y).left.app b).toFunctor.map
        ((sq.comm.hom.as.app b).toNatTrans.app x) ≫
      (hriso.inv.as.app b).toNatTrans.app ((R0.equiv b.as).obj x).snd)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rfl
  have hCoh := twoFibreProductLift_comm_of_iso.{u, u + 1, u, u + 1} p.left g.left
    ((HodgeAtoms.schemeStackMap ψ).vcomp (aW.vcomp (W.1.W.inclusionOver X).left))
    ((HodgeAtoms.schemeStackMap f).vcomp rA) cellBig θR ξ1 ξ2 hcell
  obtain ⟨S, p1, p2, hS_pull, hS_base⟩ :=
    twoFibreProduct_atlasComparison_fibreProductRepresentation p.left g.left
      (aH.vcomp (W.1.W.inclusionOver X).left) rA R Lr e1L e2L hCoh _ R1 R2
  let RC : SpaceRep rC
      (((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x)))).vcomp rC) :=
    spaceRep_transport ((Pseudofunctor.StrongTrans.rightUnitor Lr) ≪≫ hrCiso'.symm)
      (Pseudofunctor.StrongTrans.rightUnitor _) (hkId _) S
  have hRCbase : RC.toBase = S.toBase := spaceRep_transport_toBase _ _ (hkId _) S
  have hR1base : R1.toBase = R_H.toBase := spaceRep_transport_toBase _ _ hkW R_H
  have hR2base : R2.toBase = R_A.toBase := spaceRep_transport_toBase _ _ (hkId _) R_A
  have hpb1 : IsPullback
      (yoneda.map (Limits.pullback.fst (yoneda.preimage (e_H.hom ≫ R_H.toBase))
        (yoneda.preimage (e_A.hom ≫ R_A.toBase))))
      (yoneda.map (Limits.pullback.snd (yoneda.preimage (e_H.hom ≫ R_H.toBase))
        (yoneda.preimage (e_A.hom ≫ R_A.toBase))))
      (yoneda.map (yoneda.preimage (e_H.hom ≫ R_H.toBase)))
      (yoneda.map (yoneda.preimage (e_A.hom ≫ R_A.toBase))) :=
    (IsPullback.of_hasPullback _ _).map yoneda
  have hpb2 : IsPullback (p1 ≫ e_H.inv) (p2 ≫ e_A.inv)
      (yoneda.map (yoneda.preimage (e_H.hom ≫ R_H.toBase)))
      (yoneda.map (yoneda.preimage (e_A.hom ≫ R_A.toBase))) := by
    rw [yoneda.map_preimage, yoneda.map_preimage, ← hR1base, ← hR2base]
    exact Stacks.AlgebraicGeometry.Space.isPullback_comp_iso hS_pull e_H e_A
  let eC : yoneda.obj (Limits.pullback (yoneda.preimage (e_H.hom ≫ R_H.toBase))
      (yoneda.preimage (e_A.hom ≫ R_A.toBase))) ≅ RC.space :=
    hpb1.isoIsPullback _ _ hpb2
  have hpreFst : yoneda.preimage (eC.hom ≫ RC.toBase) =
      Limits.pullback.fst _ _ ≫ yoneda.preimage (e_H.hom ≫ R_H.toBase) := by
    have h1 : eC.hom ≫ RC.toBase =
        yoneda.map (Limits.pullback.fst _ _) ≫ (e_H.hom ≫ R_H.toBase) := by
      have step_a : eC.hom ≫ RC.toBase = eC.hom ≫ (p1 ≫ R_H.toBase) := by
        simp only [hRCbase, hS_base, hR1base, Category.assoc]
        rfl
      have hcancel : e_H.inv ≫ (e_H.hom ≫ R_H.toBase) = R_H.toBase :=
        Iso.inv_hom_id_assoc e_H R_H.toBase
      have step_b : eC.hom ≫ (p1 ≫ R_H.toBase) =
          (eC.hom ≫ (p1 ≫ e_H.inv)) ≫ (e_H.hom ≫ R_H.toBase) := by
        have h2 : eC.hom ≫ (p1 ≫ (e_H.inv ≫ (e_H.hom ≫ R_H.toBase))) =
            (eC.hom ≫ (p1 ≫ e_H.inv)) ≫ (e_H.hom ≫ R_H.toBase) := by
          erw [Category.assoc eC.hom (p1 ≫ e_H.inv) (e_H.hom ≫ R_H.toBase),
            Category.assoc p1 e_H.inv (e_H.hom ≫ R_H.toBase)] <;> rfl
        erw [hcancel] at h2
        exact h2
      have hfst : eC.hom ≫ (p1 ≫ e_H.inv) =
          yoneda.map (Limits.pullback.fst _ _) :=
        hpb1.isoIsPullback_hom_fst _ _ hpb2
      have step_c : (eC.hom ≫ (p1 ≫ e_H.inv)) ≫ (e_H.hom ≫ R_H.toBase) =
          yoneda.map (Limits.pullback.fst _ _) ≫ (e_H.hom ≫ R_H.toBase) := by
        rw [hfst]
      exact step_a.trans (step_b.trans step_c)
    apply yoneda.map_injective
    rw [yoneda.map_preimage, h1]
    have hmapcomp : yoneda.map (Limits.pullback.fst
          (yoneda.preimage (e_H.hom ≫ R_H.toBase))
          (yoneda.preimage (e_A.hom ≫ R_A.toBase)) ≫
          yoneda.preimage (e_H.hom ≫ R_H.toBase)) =
        yoneda.map (Limits.pullback.fst
          (yoneda.preimage (e_H.hom ≫ R_H.toBase))
          (yoneda.preimage (e_A.hom ≫ R_A.toBase))) ≫
          yoneda.map (yoneda.preimage (e_H.hom ≫ R_H.toBase)) := by
      ext X u
      rfl
    exact (congrArg (fun ψ => yoneda.map (Limits.pullback.fst
        (yoneda.preimage (e_H.hom ≫ R_H.toBase))
        (yoneda.preimage (e_A.hom ≫ R_A.toBase))) ≫ ψ)
      (yoneda.map_preimage (e_H.hom ≫ R_H.toBase))).symm.trans hmapcomp.symm
  refine ⟨T_H, T_A, R_H, e_H, hfin_H, R_A, e_A, hfin_A, RC, eC, ?_, ?_⟩
  · exact hpreFst.symm ▸
      inferInstanceAs (IsFinite (Limits.pullback.fst
        (yoneda.preimage (e_H.hom ≫ R_H.toBase))
        (yoneda.preimage (e_A.hom ≫ R_A.toBase)) ≫
        yoneda.preimage (e_H.hom ≫ R_H.toBase)))
  · exact hpreFst.trans CategoryTheory.Limits.pullback.condition

end HodgeAtoms.Stack
