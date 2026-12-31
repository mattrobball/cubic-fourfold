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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_pullback_a_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_pullback_c_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_pullback_chart_degree

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Pull the full chart of the scheme cover `H → W` back at a generic lift
of `T`. Retain étale charts of both inverse images, with a single point
over the generic point of `T`. If that chart has degree `t`, the chart over
each component of the source above `T` has degree `m * t`, where `m` is
the generic degree of `H → W`. -/
@[blueprint "stack_flat_proper_atlas_generic_pullback_chart_data"]
theorem flatProperAtlasGenericPullbackChartData {K : Type u} [Field K]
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
      (aH.vcomp q.left) aV) :
    ∃ (A C : Scheme.{u}) (a : A) (f : C ⟶ A) (_ : IsFinite f) (_ : Flat f)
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
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} g'.left (W.1.W.inclusionOver X).left)),
      0 < t ∧
      IsRepresentableWith (HoldsViaSome @Etale) pA ∧
      IsRepresentableWith (HoldsViaSome @Etale) pC ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack A).toSchPseudofunctor)
          (G := Y'.X.toSchPseudofunctor))
        rA (pA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
          (V.W.inclusionOver Y).left))) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack C).toSchPseudofunctor)
          (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
        rC (pC.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g'.left
          (W.1.W.inclusionOver X).left))) ∧
      a ∈ genericPoints A ∧
      (∀ a' : A, IsSubstackGenericPointImage Y'.X T.1.W
        (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a') → a' = a) ∧
      b ∈ genericPoints U_V ∧
      Flat φ ∧
      IsTwoCartesian (HodgeAtoms.schemeStackMap (ψ ≫ ρ)) (HodgeAtoms.schemeStackMap f)
        (aH.vcomp q.left) ((HodgeAtoms.schemeStackMap φ).vcomp aV) ∧
      φ a = b ∧
      CategoryTheory.IsPullback ψ f h φ ∧
      IsSubstackGenericPointImage Y.X V.W
        (dmFiniteTypeProperStacks.pointOfScheme Y.X U_V
          (aV.vcomp (V.W.inclusionOver Y).left) b) ∧
      (∀ x : f.fiber a, ψ (f.fiberι a x) ∈ genericPoints U_W) ∧
      (∀ x : f.fiber a, IsSubstackGenericPointImage X.X W.1.W
        (dmFiniteTypeProperStacks.pointOfScheme X.X U_W
          (aW.vcomp (W.1.W.inclusionOver X).left) (ψ (f.fiberι a x)))) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := X.X.toSchPseudofunctor))
        (rC.vcomp g'.left)
        ((HodgeAtoms.schemeStackMap ψ).vcomp
          (aW.vcomp (W.1.W.inclusionOver X).left))) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor)
        (G := Y.X.toSchPseudofunctor))
        (rA.vcomp g.left)
        ((HodgeAtoms.schemeStackMap φ).vcomp
          (aV.vcomp (V.W.inclusionOver Y).left))) ∧
      IsSubstackGenericPointImage Y'.X T.1.W
        (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a) ∧
      (∀ x : f.fiber a, IsSubstackGenericPointImage
        (StackOver.twoFibreProduct p g).X (branch x).1.W
          (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C rC
            (f.fiberι a x))) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
        (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
        ((HodgeAtoms.schemeStackMap f).vcomp rA)) ∧
      (∀ x : f.fiber a,
        finitePointFiberDegree rC
          ((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))).vcomp rC) = m * t) ∧
      HasFlatPullbackLength g V T.1
        ((Module.length (A.presheaf.stalk a) (A.presheaf.stalk a)).toNat : ℚ) ∧
      (∀ x : f.fiber a, HasFlatPullbackLength g' W.1 (branch x).1
        ((Module.length (C.presheaf.stalk (f.fiberι a x))
          (C.presheaf.stalk (f.fiberι a x))).toNat : ℚ)) ∧
      finitePointFiberDegree rA
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) =
          t ∧
      (∀ Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
          IsInverseImageComponent g' W.1 Z},
        Classical.choose (reducedImageFactorization hX' hY'
          (StackOver.twoFibreProductSnd p g) hp' Z.1) = T.1 → ∃ x, branch x = Z) ∧
      ∃ (hqiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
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
              g.left).symm))) := by
  obtain ⟨A, hAnoeth, a, rA, b, φ, t, pA, hpt, hpA, hrAiso, haGen, haUnique,
    hbGen, hφFlat, hφa, hrAcomp, hTgenA, hVgenb, hdegt⟩ :=
    flatProperAtlasPullbackAChart hY hY' g hg V T.1 hT U_V hint aV haV hgenV
  obtain ⟨C, hCnoeth, f, hfFin, hfFlat, branch, hF, rC, ψ, pC, hpC, hrCiso,
    hcartC, hpullC, hfibGenC, hψGen, hψWgen, hrCcomp, hbranchGen, hrCsnd, hrCcoh,
    hcover⟩ :=
    flatProperAtlasPullbackCChart hX hY hY' p hp g hg g' hg'proj hg' hX' hp' k l W T V hT q
      hqfac U_W U_V h hf hfl e aW aV hred hint hgenV hgenW haV haW hcomm hdegW h0e H aH ρ m hm
      haH hdegH hρ hfull
      A hAnoeth a rA b φ t pA hpt hpA hrAiso haGen haUnique hbGen hφFlat hφa hrAcomp hTgenA
      hVgenb hdegt
  refine ⟨A, C, a, f, hfFin, hfFlat, branch, hF, rA, rC, b, φ, ψ, t, pA, pC,
    hpt, hpA, hpC, hrAiso, hrCiso, haGen, haUnique, hbGen, hφFlat, hcartC, hφa,
    hpullC, hVgenb, hψGen, hψWgen, hrCcomp, hrAcomp, hTgenA, hbranchGen, hrCsnd,
    ?_, ?_, ?_, hdegt, hcover, hrCcoh⟩
  · intro x
    exact flatProperAtlasPullbackChartDegree hX hY hY' p hp g hg g' hg'proj hg' hX' hp' k l W T V
      hT q hqfac U_W U_V h hf hfl e aW aV hred hint hgenV hgenW haV haW hcomm hdegW h0e H aH ρ m
      hm haH hdegH hρ hfull
      A hAnoeth a rA b φ t pA hpt hpA hrAiso haGen haUnique hbGen hφFlat hφa hrAcomp hTgenA
      hVgenb hdegt
      C hCnoeth f hfFin hfFlat branch hF rC ψ pC hpC hrCiso hcartC hpullC hfibGenC hψGen hψWgen
      hrCcomp hbranchGen hrCsnd hrCcoh hcover x
  · exact hasFlatPullbackLength_of_etale_chart g V T.1 hT hY' hY A hAnoeth pA hpA rA hrAiso a
      haGen hTgenA
  · intro x
    exact hasFlatPullbackLength_of_etale_chart g' W.1 (branch x).1 (branch x).2 hX' hX C hCnoeth
      pC hpC rC hrCiso (f.fiberι a x) (hfibGenC x) (hbranchGen x)

end HodgeAtoms.Stack
