module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_exists_unique
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import Mathlib.RingTheory.OrderOfVanishing.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_chart_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.divisor_chart_generic_point_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

universe u

/-- At a point of a dense open scheme chart generic in a divisor, the intrinsic
monoid-with-zero valuation `v_D : substackFunctionField X W →*₀ ℤᵐ⁰` on the whole
function field, provided by `intrinsicValuation_existsUnique` (not the additive
divisorial order on units), is computed by an étale surjective chart at a point over
it whose stalk is a discrete valuation ring: `v_D` is the composite of the
normalization field isomorphism, the chart pullback to the fraction field of the
stalk, and `Ring.ordFrac` there. -/
@[blueprint "birational_alg_space.open_order.scheme_order.open_ordhom_compatibility.chart_data"]
theorem intrinsicValuation_chartFormula_at_openPoint {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (k : ℤ)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W)
    (D : IntegralClosedSubstack N.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (U : Scheme.{u}) [IsIntegral U] [IsLocallyNoetherian U]
    (i : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hi : representableOpenImmersion _ _ i)
    (hi_dense : DenseRange (StackPoints.ofScheme i))
    (z : U)
    (hz : IsGenericPoint (StackPoints.ofScheme i z) (Set.range D.W.pointsMap)) :
    ∃ (T : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack T) N.source.X)
      (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
      (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
      (y : T),
      StackPoints.ofScheme p y = StackPoints.ofScheme i z ∧
      IsLocallyNoetherian T ∧
      Order.coheight y = 1 ∧
      ∃ (hDom : IsDomain (T.presheaf.stalk y))
        (hDVR : IsDiscreteValuationRing (T.presheaf.stalk y))
        (hNoeth : IsNoetherianRing (T.presheaf.stalk y))
        (hDim : Ring.KrullDimLE 1 (T.presheaf.stalk y)),
        letI : IsDomain (T.presheaf.stalk y) := hDom
        letI : IsDiscreteValuationRing (T.presheaf.stalk y) := hDVR
        letI : IsNoetherianRing (T.presheaf.stalk y) := hNoeth
        letI : Ring.KrullDimLE 1 (T.presheaf.stalk y) := hDim
        (intrinsicValuation_existsUnique K X W k hW N D hD).choose =
          MonoidWithZeroHom.comp (Ring.ordFrac (T.presheaf.stalk y))
            (RingHom.toMonoidWithZeroHom
              ((chartRationalPullback X W N T p hpEt hpSurj y).comp
                N.fieldIso.toRingHom) :
                substackFunctionField X W →*₀ FractionRing (T.presheaf.stalk y)) := by
  classical
  -- One étale surjective chart instance from `intrinsicValuation_chart_exists`.
  obtain ⟨_v, T, p, hpEt, hpSurj, Z, j, hClosed, e, hCompat, w, hGenericW, _hv⟩ :=
    intrinsicValuation_chart_exists K X W k hW N D hD
  -- The chart scheme is locally of finite type over `Spec K`, hence locally Noetherian.
  let f : T ⟶ Spec (CommRingCat.of K) := N.source.str
    ((p.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
  have hf : LocallyOfFiniteType f :=
    chart_locallyOfFiniteType N.source N.sourceWhole.isFiniteType T p hpEt
  have hLocT : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : IsLocallyNoetherian T := hLocT
  -- Both points are generic in `D`, hence equal (generic points are unique in a T₀ space).
  have hgenLeft : IsGenericPoint (StackPoints.ofScheme p (j w))
      (Set.range D.W.pointsMap) :=
    divisorChartGenericPoint_isGenericPoint N.source D T p hpEt hpSurj Z j
      hClosed e hCompat w hGenericW
  have hy : StackPoints.ofScheme p (j w) = StackPoints.ofScheme i z := by
    have hgenRight : IsGenericPoint (StackPoints.ofScheme i z)
        (Set.range D.W.pointsMap) := hz
    have hcl : closure ({StackPoints.ofScheme p (j w)} :
        Set (StackPoints N.source.X)) =
        closure ({StackPoints.ofScheme i z} : Set (StackPoints N.source.X)) :=
      inseparable_iff_closure_eq.mp (hgenLeft.inseparable hgenRight)
    exact rationalCycleBasisT0 N.source
      ⟨N.sourceWhole.isDeligneMumford, N.sourceWhole.isSeparated,
        N.sourceWhole.isFiniteType⟩ _ _ hcl
  -- The stalk at `j w` is a discrete valuation ring by `chart_local_dvr`.
  have hIndex := integerDimensionIndex X N.source W D k hW hD
  have hLocal := chart_local_dvr K X k.toNat W hIndex.2.1 N D hIndex.2.2
    T p hpEt hpSurj Z j hClosed e hCompat w hGenericW
  obtain ⟨hDom, hDVR⟩ := hLocal
  haveI : IsDomain (T.presheaf.stalk (j w)) := hDom
  haveI : IsDiscreteValuationRing (T.presheaf.stalk (j w)) := hDVR
  have hcohy : Order.coheight (j w) = 1 := by
    have h1 : ringKrullDim (T.presheaf.stalk (j w)) = 1 :=
      IsDiscreteValuationRing.ringKrullDim_eq_one _
    have h2 : ringKrullDim (T.presheaf.stalk (j w)) =
        ((Order.coheight (j w) : ℕ∞) : WithBot ℕ∞) :=
      AlgebraicGeometry.ringKrullDim_stalk_eq_coheight (X := T) (j w)
    rw [h1] at h2
    have h3 : ((Order.coheight (j w) : ℕ∞) : WithBot ℕ∞) = (((1 : ℕ∞)) : WithBot ℕ∞) := by
      rw [← h2]
      rfl
    exact WithBot.coe_eq_coe.mp h3
  have hNoeth : IsNoetherianRing (T.presheaf.stalk (j w)) := by
    infer_instance
  have hDim : Ring.KrullDimLE 1 (T.presheaf.stalk (j w)) :=
    ⟨le_of_eq (IsDiscreteValuationRing.ringKrullDim_eq_one _)⟩
  refine ⟨T, p, hpEt, hpSurj, j w, hy, hLocT, hcohy, hDom, hDVR, hNoeth, hDim, ?_⟩
  -- The characterizing property of the intrinsic valuation gives the formula at this chart.
  have hformula := (intrinsicValuation_existsUnique K X W k hW N D hD).choose_spec.1
    T p hpEt hpSurj Z j hClosed e hCompat w hGenericW
  exact hformula

end HodgeAtoms.Stack
