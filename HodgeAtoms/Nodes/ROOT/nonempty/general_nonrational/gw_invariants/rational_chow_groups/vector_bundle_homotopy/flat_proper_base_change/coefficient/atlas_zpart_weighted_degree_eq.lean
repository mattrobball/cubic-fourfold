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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_zpart_hchart_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_zpart_hchart_degree_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_zpart_closed_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_stalk_length_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.has_flat_pullback_length_ne_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api


public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- The length-weighted residue sum over the points of `C_a` assigned to
`Z`, times the local length of `A` at `a`, equals `m` times the chart
pushforward coefficient of `(Z, T)` for the second projection at degree
`l`, times the local length of `C` at `x0`, and that coefficient is
nonzero: with all the atlas chart data of
`stack_flat_proper_atlas_residue_degree_eq`, the chart realises the
generic flat-pullback lengths along `T` and along each assigned
component (`hlenA`, `hlenC`), the chart degrees at the fibre points are
`m * t` and at `a` are `t` (`hdegree`, `hAdeg`), and the scheme pullback
square over `V` is 2-Cartesian (`hfullA`, `hpull`). The coefficient is
the rational generic degree of a compatible proper dense-image
factorisation `qT : Z ⟶ T` (its coarse degree times the generic
stabilizer order of `T` divided by that of `Z`); it is used on the
right-hand side in place of `finitePointFiberDegree qT.left rT` at the
generic residue-field lift `rT`, which is `0` when the generic fibre of
`qT` has no finite scheme representation (for example `BG ⟶ Spec k`
for constant `G = C₂`, whose rational degree is `1 / 2`). The `Z`-part
of the scheme-theoretic chart fibre is a reduced component; it
represents the generic fibre of `qT` at `rT` only after that fibre is
pulled back along the degree-`m` cover `H → W`, and the left-hand side
is the length-weighted fibre, not the finrank of that reduced part.
Step of `stack_flat_proper_atlas_zpart_finrank_eq`. -/
@[blueprint "stack_flat_proper_atlas_zpart_weighted_degree_eq"]
theorem atlasZPartWeightedDegreeEq {K : Type u} [Field K]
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
    [Fintype (f.fiber a)]
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W.1 Z})
    (x0 : f.fiber a) (hx0 : branch x0 = Z)
    (qT : StackOver.Hom (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
        (T.1.W.toStackOver Y'))
    (hqTproper : IsProperMorphismDMStacks
        (closedSubstack_inherits_stack_properties (StackOver.twoFibreProduct p g) Z.1)
        (closedSubstack_inherits_stack_properties Y' T.1) qT)
    (hqTdense : @Dense (dmFiniteTypeProperStacks.points T.1.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
        {y | ∃ a' : StackFieldPoint Z.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points T.1.W.toStack from
            Quot.mk _ ⟨a'.S, a'.isSpecOfField, (qT.left.app ⟨op a'.S⟩).toFunctor.obj a'.x⟩)})
    (hqTcomm : Nonempty (((show Z.1.W.toStack.toSchPseudofunctor ⟶
              T.1.W.toStack.toSchPseudofunctor from qT.left) ≫
            (show T.1.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (T.1.W.inclusionOver Y').left)) ≅
          ((show Z.1.W.toStack.toSchPseudofunctor ⟶
                (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
              (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) ≫
            (show (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                Y'.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd p g).left))))
    (rT : StackInGroupoids.Hom
        (schemeStack (Spec (CommRingCat.of (A.residueField a)))) T.1.W.toStack)
    (hrTiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
        (rT.vcomp (T.1.W.inclusionOver Y').left)
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)))
    (hrTgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack
          (Spec (CommRingCat.of (A.residueField a))) rT (IsLocalRing.closedPoint _))
        Set.univ)
    :
    (((∑ x : f.fiber a, if branch x = Z then
          ((Module.length ((f.fiber a).presheaf.stalk x)
            ((f.fiber a).presheaf.stalk x)).toNat : ℚ) *
          ((f.fiberToSpecResidueField a).residueDegree x : ℚ) else 0) *
        ((Module.length (A.presheaf.stalk a) (A.presheaf.stalk a)).toNat : ℚ)) =
      (m : ℚ) * chartPushCoefficient hX' hY'
          (StackOver.twoFibreProductSnd p g) hp' l Z.1 T.1 *
        ((Module.length (C.presheaf.stalk (f.fiberι a x0))
          (C.presheaf.stalk (f.fiberι a x0))).toNat : ℚ)) ∧
      chartPushCoefficient hX' hY' (StackOver.twoFibreProductSnd p g) hp' l Z.1 T.1 ≠ 0 := by
  classical
  set φZ : StackInGroupoids.Hom Z.1.W.toStack X.X :=
    (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp g'.left with hφZdef
  have hmem : ∀ (Tloc : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : Z.1.W.toStack.toSchPseudofunctor.obj Tloc),
      W.1.W.objects.prop Tloc ((φZ.app Tloc).toFunctor.obj w) := by
    intro Tloc w
    have hx : Z.1.W.objects.prop Tloc
        (((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.app
          Tloc).toFunctor.obj w) := w.2
    exact isContainedInInverseImage_apply Z.2.1 Tloc _ hx
  set fZ : StackInGroupoids.Hom Z.1.W.toStack W.1.W.toStack :=
    ClosedSubstack.lift W.1.W φZ hmem with hfZdef
  have hfZ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.1.W.toStack.toSchPseudofunctor)
        (G := X.X.toSchPseudofunctor))
      (fZ.vcomp (W.1.W.inclusionOver X).left)
      ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
        g'.left)) := by
    have hEq : fZ.vcomp (W.1.W.inclusionOver X).left = φZ :=
      ClosedSubstack.lift_comp_inclusion W.1.W φZ hmem
    letI : Category (Pseudofunctor.StrongTrans
        Z.1.W.toStack.toSchPseudofunctor X.X.toSchPseudofunctor) :=
      Pseudofunctor.StrongTrans.homCategory
    exact ⟨Eq.ndrec (motive := fun z => @Iso _ Pseudofunctor.StrongTrans.homCategory
        z φZ) (Iso.refl φZ) hEq.symm⟩
  obtain ⟨RZ, j, πZ, hj, hπZeq, hπZfin, hpts, hsurj, hresdeg, hlen1⟩ :=
    atlasChartZPartClosedRep a f hfA branch Z
  obtain ⟨hK1eq, _hK1ne⟩ := atlasZPartHChartRep hX hY hY' p hp g hg g' hg'proj hg'
    hX' hp' k l W T V hV hT q hqfac U_W U_V h hf hfl e aW aV hred hint hgenV hgenW haV haW
    (by assumption) hdegW h0e H aH ρ m hm haH hdegH hρ hfull eV h0eV he hdegV A C a f hfA hflA
    branch hF rA rC b φ ψ t pA pC ht hpA hpC hrA hrC hagen haonly hUgen hφ hfullA hφa
    hpull hbgen hψgen hψW hrCiso hrAiso ha hbranch hcomm hrCcoh hdegree hAdeg
    Z fZ hfZ x0 hx0 qT hqTproper hqTdense hqTcomm rT hrTiso hrTgen
    RZ j πZ hj hπZeq hπZfin hpts hsurj hresdeg hlen1
  obtain ⟨hK2eq, hcoeffne, _hK2ne⟩ := atlasZPartHChartDegreeEq hX hY hY' p hp g hg g'
    hg'proj hg' hX' hp' k l W T V hV hT q hqfac U_W U_V h hf hfl e aW aV hred hint hgenV
    hgenW haV haW (by assumption) hdegW h0e H aH ρ m hm haH hdegH hρ hfull eV h0eV he
    hdegV A C a f hfA hflA branch hF rA rC b φ ψ t pA pC ht hpA hpC hrA hrC hagen haonly
    hUgen hφ hfullA hφa hpull hbgen hψgen hψW hrCiso hrAiso ha hbranch hcomm hrCcoh hdegree hAdeg
    Z fZ hfZ x0 hx0 qT hqTproper hqTdense hqTcomm rT hrTiso hrTgen
  haveI : IsFinite πZ := hπZfin
  have hinjZ : Function.Injective j.base := by
    haveI := hj
    exact (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding j).injective
  haveI : Fintype RZ := Fintype.ofInjective j.base hinjZ
  have hfinrankZ : (πZ.finrank (IsLocalRing.closedPoint _) : ℚ) =
      ∑ x : f.fiber a, if branch x = Z then
        ((f.fiberToSpecResidueField a).residueDegree x : ℚ) else 0 := by
    have hfin2 : (πZ.finrank (IsLocalRing.closedPoint (A.residueField a)) : ℚ) =
        ∑ y : RZ, (πZ.residueDegree y : ℚ) *
          ((Module.length (RZ.presheaf.stalk y) (RZ.presheaf.stalk y)).toNat : ℚ) := by
      have h := @Scheme.Hom.finrank_eq_finsum_residueDegree_mul_length _ _ _ πZ hπZfin
        (IsLocalRing.closedPoint (A.residueField a))
      rw [finsum_eq_sum_of_fintype] at h
      have hcast : (πZ.finrank (IsLocalRing.closedPoint (A.residueField a)) : ℚ) =
          ((∑ y : RZ, πZ.residueDegree y *
            (Module.length (RZ.presheaf.stalk y) (RZ.presheaf.stalk y)).toNat : ℕ) : ℚ) := by
        exact_mod_cast h
      rw [hcast, Nat.cast_sum]
      simp only [Nat.cast_mul]
    rw [hfin2]
    have hterm : ∀ y : RZ, (πZ.residueDegree y : ℚ) *
          ((Module.length (RZ.presheaf.stalk y) (RZ.presheaf.stalk y)).toNat : ℚ) =
        ((f.fiberToSpecResidueField a).residueDegree (j.base y) : ℚ) := by
      intro y
      rw [hlen1 y, hresdeg y, mul_one]
    rw [Finset.sum_congr rfl (fun y _ => hterm y)]
    let e : RZ ≃ {x : f.fiber a // branch x = Z} :=
      Equiv.ofBijective (fun y => ⟨j.base y, hpts y⟩)
        ⟨fun {y₁ y₂} h => hinjZ (congrArg Subtype.val h),
          fun ⟨x, hx⟩ => by
            obtain ⟨y, hy⟩ := hsurj x hx
            exact ⟨y, Subtype.ext hy⟩⟩
    rw [Fintype.sum_equiv e
      (fun y => ((f.fiberToSpecResidueField a).residueDegree (j.base y) : ℚ))
      (fun x => ((f.fiberToSpecResidueField a).residueDegree x.val : ℚ)) (fun y => rfl)]
    rw [← Finset.sum_filter]
    exact (Finset.sum_congr (s₁ := (Finset.univ : Finset {x : f.fiber a // branch x = Z}))
      (s₂ := Finset.subtype (fun x : f.fiber a => branch x = Z) Finset.univ)
      (by ext ⟨x, hx⟩; simp) (fun x _ => rfl)).trans
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
        (p := fun x : f.fiber a => branch x = Z)
        (fun x => ((f.fiberToSpecResidueField a).residueDegree x : ℚ)))
  have hunweighted : (∑ x : f.fiber a, if branch x = Z then
        ((f.fiberToSpecResidueField a).residueDegree x : ℚ) else 0) =
      (m : ℚ) * chartPushCoefficient hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' l Z.1 T.1 := by
    rw [← hfinrankZ, ← hK2eq]
    exact_mod_cast hK1eq.symm
  refine ⟨?_, hcoeffne⟩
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
  have hcan : ((mZ / mT) * (∑ y : f.fiber a, if branch y = Z then
        ((f.fiberToSpecResidueField a).residueDegree y : ℚ) else 0)) * mT =
      (∑ y : f.fiber a, if branch y = Z then
        ((f.fiberToSpecResidueField a).residueDegree y : ℚ) else 0) * mZ := by
    field_simp
  rw [hsum, hcan, hunweighted]

end HodgeAtoms.Stack
