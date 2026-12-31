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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.has_flat_pullback_length_ne_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient_eq_coarse_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fiber_degree_stabilizer_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_chart_fibre_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_residue_degree_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_stalk_length_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_pullback_weighted_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_branch_reduced_image

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- For a full scheme chart of the cover of `W`, the common factor in
the rank and componentwise residue sums is the degree `m` of that cover.
The target has chart degree `t` at the chosen generic lift, and each
component above it has chart degree `m * t`. -/
@[blueprint "stack_flat_proper_atlas_pullback_chart_degree_identities"]
theorem flatProperAtlasPullbackChartDegreeIdentities {K : Type u} [Field K]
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
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞))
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
    (hred : IsReduced U_W) (hint : IsIntegral U_V)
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
    (eV : ℕ) (h0eV : 0 < eV) (he : e = m * eV)
    (hdegV : ∀ (F' : Type u) [Field F']
      (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) V.W.toStack),
      closure {StackPoints.ofScheme t (IsLocalRing.closedPoint F')} = Set.univ →
      finitePointFiberDegree aV t = eV)
    (d : ℕ)
    (hfinrankgen : ∀ η : U_V, η ∈ genericPoints U_V →
      (h.finrank η : ℚ) = (e : ℚ) * (d : ℚ) * (genericStabilizerOrder Y V : ℚ) /
        ((eV : ℚ) * (genericStabilizerOrder X W.1 : ℚ)))
    (hcoeff : chartPushCoefficient hX hY p hp k W.1 V =
      (d : ℚ) * (genericStabilizerOrder Y V : ℚ) /
        (genericStabilizerOrder X W.1 : ℚ))
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A) (hfA : IsFinite f) (hflA : Flat f)
    (branch : f.fiber a →
      {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        IsInverseImageComponent g' W.1 Z})
    (hF : Finite (f.fiber a))
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (b : U_V) (φ : A ⟶ U_V) (ψ : C ⟶ U_W)
    (t : ℕ)
    (pA : (schemeStack A).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (V.W.inclusionOver Y).left))
    (pC : (schemeStack C).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g'.left (W.1.W.inclusionOver X).left))
    (ht : 0 < t)
    (hpA : IsRepresentableWith (HoldsViaSome @Etale) pA)
    (hpC : IsRepresentableWith (HoldsViaSome @Etale) pC)
    (hrA : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
      rA (pA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
        (V.W.inclusionOver Y).left))))
    (hrC : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      rC (pC.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g'.left
        (W.1.W.inclusionOver X).left))))
    (hagen : a ∈ genericPoints A)
    (haonly : ∀ a' : A, IsSubstackGenericPointImage Y'.X T.1.W
        (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a') → a' = a)
    (hUgen : b ∈ genericPoints U_V)
    (hφ : Flat φ)
    (hfullA : IsTwoCartesian (HodgeAtoms.schemeStackMap (ψ ≫ ρ)) (HodgeAtoms.schemeStackMap f)
      (aH.vcomp q.left) ((HodgeAtoms.schemeStackMap φ).vcomp aV))
    (hφa : φ a = b)
    (hpull : CategoryTheory.IsPullback ψ f h φ)
    (hbgen : IsSubstackGenericPointImage Y.X V.W
      (dmFiniteTypeProperStacks.pointOfScheme Y.X U_V
        (aV.vcomp (V.W.inclusionOver Y).left) b))
    (hψgen : ∀ x : f.fiber a, ψ (f.fiberι a x) ∈ genericPoints U_W)
    (hψW : ∀ x : f.fiber a, IsSubstackGenericPointImage X.X W.1.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X U_W
        (aW.vcomp (W.1.W.inclusionOver X).left) (ψ (f.fiberι a x))))
    (hrCiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := X.X.toSchPseudofunctor))
      (rC.vcomp g'.left)
      ((HodgeAtoms.schemeStackMap ψ).vcomp
        (aW.vcomp (W.1.W.inclusionOver X).left))))
    (hrAiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack A).toSchPseudofunctor)
      (G := Y.X.toSchPseudofunctor))
      (rA.vcomp g.left)
      ((HodgeAtoms.schemeStackMap φ).vcomp
        (aV.vcomp (V.W.inclusionOver Y).left))))
    (ha : IsSubstackGenericPointImage Y'.X T.1.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a))
    (hbranch : ∀ x : f.fiber a, IsSubstackGenericPointImage
      (StackOver.twoFibreProduct p g).X (branch x).1.W
        (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C rC
          (f.fiberι a x)))
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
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
    (hdegree : ∀ x : f.fiber a,
      finitePointFiberDegree rC
        ((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))).vcomp rC) = m * t)
    (hlenA : HasFlatPullbackLength g V T.1
      ((Module.length (A.presheaf.stalk a) (A.presheaf.stalk a)).toNat : ℚ))
    (hlenC : ∀ x : f.fiber a, HasFlatPullbackLength g' W.1 (branch x).1
      ((Module.length (C.presheaf.stalk (f.fiberι a x))
        (C.presheaf.stalk (f.fiberι a x))).toNat : ℚ))
    (hAdeg : finitePointFiberDegree rA
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) =
        t)
    (hcover : ∀ Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        IsInverseImageComponent g' W.1 Z},
      Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z.1) = T.1 → ∃ x, branch x = Z) :
    (f.finrank a : ℚ) = (m : ℚ) *
        chartPushCoefficient hX hY p hp k W.1 V ∧
      ∀ Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
          IsInverseImageComponent g' W.1 Z},
        let _ := @Fintype.ofFinite (f.fiber a) hF
        (∑ x : f.fiber a, if branch x = Z then
          ((f.fiberToSpecResidueField a).residueDegree x : ℚ) else 0) =
        (m : ℚ) * chartPushCoefficient hX' hY' (StackOver.twoFibreProductSnd p g) hp' l
          Z.1 T.1 := by
  rename_i hcommW
  letI := @Fintype.ofFinite (f.fiber a) hF
  have hfr : f.finrank a = h.finrank b := by
    haveI : Flat h := hfl
    haveI : IsFinite h := hf
    have hcomp : hpull.isoPullback.hom ≫ CategoryTheory.Limits.pullback.snd h φ = f := by
      simp
    calc f.finrank a
        = (hpull.isoPullback.hom ≫ CategoryTheory.Limits.pullback.snd h φ).finrank a := by
          rw [hcomp]
      _ = (CategoryTheory.Limits.pullback.snd h φ).finrank a :=
          congrFun (Scheme.Hom.finrank_comp_left_of_isIso _ _) a
      _ = h.finrank (φ a) := Scheme.Hom.finrank_pullback_snd h φ a
      _ = h.finrank b := by rw [hφa]
  have hstabW : (genericStabilizerOrder X W.1 : ℚ) ≠ 0 := by
    exact_mod_cast (genericStabilizerOrder_pos X W.1).ne'
  have heV : (eV : ℚ) ≠ 0 := by exact_mod_cast h0eV.ne'
  have hfirst : (f.finrank a : ℚ) = (m : ℚ) *
      chartPushCoefficient hX hY p hp k W.1 V := by
    rw [hfr, hfinrankgen b hUgen, hcoeff]
    have heQ : (e : ℚ) = (m : ℚ) * (eV : ℚ) := by exact_mod_cast he
    rw [heQ]
    field_simp
  refine ⟨hfirst, ?_⟩
  intro Z
  show (∑ x : f.fiber a, if branch x = Z then
      ((f.fiberToSpecResidueField a).residueDegree x : ℚ) else 0) =
    (m : ℚ) * chartPushCoefficient hX' hY' (StackOver.twoFibreProductSnd p g) hp' l Z.1 T.1
  obtain ⟨_dZ, _hcoarseZ, hgood, hbad⟩ :=
    chartPushCoefficient_eq_coarseDegree hX' hY' (StackOver.twoFibreProductSnd p g) hp' l Z.1 T
  by_cases hcond : Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z.1) = T.1 ∧
      Z.1.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l
  · obtain ⟨qT, _hcoarseT, hproperT, hdenseT, _hcommT, _hcoeffZ⟩ := hgood hcond
    obtain ⟨x0, hx0⟩ := hcover Z hcond.1
    obtain ⟨rT, _hrTiso, hrTgen, hweighted, _hdegne⟩ :=
      flatProperAtlasPullbackWeightedIdentity hX hY hY' p hp g hg g' hg'proj hg' hX' hp'
        k l W T V hV hT q hqfac U_W U_V h hf hfl e aW aV hred hint hgenV hgenW haV haW
        hcommW hdegW h0e H aH ρ m hm haH hdegH hρ hfull eV h0eV he hdegV
        A C a f hfA hflA branch hF rA rC b φ ψ t pA pC ht hpA hpC hrA hrC hagen haonly
        hUgen hφ hfullA hφa hpull hbgen hψgen hψW hrCiso hrAiso ha hbranch hcomm hrCcoh hdegree
        hlenA hlenC hAdeg Z x0 hx0 qT hproperT hdenseT _hcommT
    set mT : ℚ := ((Module.length (A.presheaf.stalk a) (A.presheaf.stalk a)).toNat : ℚ) with hmTdef
    set mZ : ℚ := ((Module.length (C.presheaf.stalk (f.fiberι a x0))
      (C.presheaf.stalk (f.fiberι a x0))).toNat : ℚ) with hmZdef
    have hmZlen : HasFlatPullbackLength g' W.1 Z.1 mZ := by
      rw [hmZdef, ← hx0]; exact hlenC x0
    have hmZ0 : mZ ≠ 0 := hasFlatPullbackLength_ne_zero g' W.1 Z.1 hmZlen
    have hlenA0 : mT ≠ 0 := hasFlatPullbackLength_ne_zero g V T.1 hlenA
    haveI : Flat f := hflA
    have hflat : ∀ x : f.fiber a,
        ((Module.length (C.presheaf.stalk (f.fiberι a x))
          (C.presheaf.stalk (f.fiberι a x))).toNat : ℚ) =
        mT * ((Module.length ((f.fiber a).presheaf.stalk x)
          ((f.fiber a).presheaf.stalk x)).toNat : ℚ) := by
      intro x
      rw [hmTdef, flatSchemeStalkLengthFibre f a x, ENat.toNat_mul, Nat.cast_mul]
    have huniq : ∀ x y : f.fiber a, branch x = branch y →
        ((Module.length (C.presheaf.stalk (f.fiberι a x))
          (C.presheaf.stalk (f.fiberι a x))).toNat : ℚ) =
        ((Module.length (C.presheaf.stalk (f.fiberι a y))
          (C.presheaf.stalk (f.fiberι a y))).toNat : ℚ) := by
      intro x y hxy
      have hy : HasFlatPullbackLength g' W.1 (branch x).1
          ((Module.length (C.presheaf.stalk (f.fiberι a y))
            (C.presheaf.stalk (f.fiberι a y))).toNat : ℚ) := by
        rw [hxy]; exact hlenC y
      exact inverse_image_length_unique g' W.1 (branch x).1 (hlenC x) hy
    have hterm : ∀ y : f.fiber a, branch y = Z →
        ((Module.length ((f.fiber a).presheaf.stalk y)
          ((f.fiber a).presheaf.stalk y)).toNat : ℚ) = mZ / mT := by
      intro y hy
      rw [eq_div_iff hlenA0, mul_comm, ← hflat y, hmZdef]
      exact huniq y x0 (hy.trans hx0.symm)
    have hsum : (∑ y : f.fiber a, if branch y = Z then
          ((Module.length ((f.fiber a).presheaf.stalk y)
            ((f.fiber a).presheaf.stalk y)).toNat : ℚ) *
          ((f.fiberToSpecResidueField a).residueDegree y : ℚ) else 0) =
        (mZ / mT) * (∑ y : f.fiber a, if branch y = Z then
          ((f.fiberToSpecResidueField a).residueDegree y : ℚ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : branch y = Z
      · rw [if_pos hy, if_pos hy, hterm y hy]
      · rw [if_neg hy, if_neg hy, mul_zero]
    have hw : ((mZ / mT) * (∑ y : f.fiber a, if branch y = Z then
          ((f.fiberToSpecResidueField a).residueDegree y : ℚ) else 0)) * mT =
        (m : ℚ) * chartPushCoefficient hX' hY'
          (StackOver.twoFibreProductSnd p g) hp' l Z.1 T.1 * mZ := by
      have hw0 := hweighted
      rw [hsum] at hw0
      exact hw0
    have hkey : (∑ y : f.fiber a, if branch y = Z then
          ((f.fiberToSpecResidueField a).residueDegree y : ℚ) else 0) * mZ =
        ((m : ℚ) * chartPushCoefficient hX' hY'
          (StackOver.twoFibreProductSnd p g) hp' l Z.1 T.1) * mZ := by
      have hcan : ((mZ / mT) * (∑ y : f.fiber a, if branch y = Z then
            ((f.fiberToSpecResidueField a).residueDegree y : ℚ) else 0)) * mT =
          (∑ y : f.fiber a, if branch y = Z then
            ((f.fiberToSpecResidueField a).residueDegree y : ℚ) else 0) * mZ := by
        field_simp
      rw [hcan] at hw
      linear_combination hw
    have hsum_eq : (∑ y : f.fiber a, if branch y = Z then
          ((f.fiberToSpecResidueField a).residueDegree y : ℚ) else 0) =
        (m : ℚ) * chartPushCoefficient hX' hY'
          (StackOver.twoFibreProductSnd p g) hp' l Z.1 T.1 :=
      mul_right_cancel₀ hmZ0 hkey
    rw [hsum_eq]
  · rw [hbad hcond]
    simp only [mul_zero]
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (fun hx => ?_)]
    obtain ⟨himg, hdimZ⟩ := flatProperAtlasBranchReducedImage hX hY hY' p hp g hg g'
      hg'proj hg' hX' hp' k l W T V hV hT A C a f branch rA rC ha hbranch hcomm Z x hx
    exact hcond ⟨himg, hdimZ, T.2.2⟩

end HodgeAtoms.Stack
