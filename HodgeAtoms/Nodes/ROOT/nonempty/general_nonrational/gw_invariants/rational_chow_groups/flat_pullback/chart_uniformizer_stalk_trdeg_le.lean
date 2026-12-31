module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_chart_exists
public import Mathlib.FieldTheory.FinTrdeg
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.source_dimension_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.whole_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.atlas_pure_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_pullback_chart_uniformizer_stalk_trdeg_pure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_pullback_chart_uniformizer_k_compat

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For an étale chart `p : h_U ⟶ S` of the normalization source at a point `u` whose
stalk is a domain, the canonical `K`-action on `κ(W)` transported along the composite of
the field isomorphism of the normalization datum and the chart pullback gives a
`K`-action on `FractionRing (O_{U,u})` of transcendence degree at most `k + 1` over `K`,
when `W` has dimension `k + 1`. -/
@[blueprint "flat_pullback_chart_uniformizer_stalk_trdeg_le"]
theorem chartFractionRing_trdeg_le_and_compat (K : Type u) [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (W : IntegralClosedSubstack X)
    (k : ℤ) (hk : 0 ≤ k)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W) (U : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) (u : U)
    [IsDomain (U.presheaf.stalk u)]
    (ιF : K →+* substackFunctionField X W)
    [IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1]
    (hιF : ∀ c : K, ιF c =
      ((selectedCoarseDenseAffineOpen X W).2.2.1.germToFunctionField ⊤)
        ((yoneda.preimage ((selectedCoarseDenseAffineOpen X W).2.2.2.1 ≫
            (selectedCoarseDenseAffineOpen X W).1.hom.hom)).appTop.hom
          (((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) c))) :
    ∃ ιL : K →+* FractionRing (U.presheaf.stalk u),
      ιL = ((chartRationalPullback X W N U p hEt hSurj u).comp
          N.fieldIso.toRingHom).comp ιF ∧
      @Algebra.trdeg K (FractionRing (U.presheaf.stalk u)) _ _ ιL.toAlgebra ≤
        ((k + 1).toNat : Cardinal) := by
  classical
  let fU : U ⟶ Spec (CommRingCat.of K) :=
    N.source.str ((p.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
  have hfU : LocallyOfFiniteType fU :=
    chart_locallyOfFiniteType N.source N.sourceWhole.isFiniteType U p hEt
  obtain ⟨p', hp'Et, hp'Surj⟩ :=
    whole_atlas N.source N.sourceWhole N.source_is_whole U p hEt hSurj
  have hdimSource : N.sourceWhole.dimension = ((k + 1).toNat : WithBot ℕ∞) := by
    rw [source_dimension_eq X W N, hW, if_pos (show (0 : ℤ) ≤ k + 1 by omega)]
  have hpure := atlas_isPureDimensional K N.source N.sourceWhole _ hdimSource U p' hp'Et hp'Surj
  haveI : IsNormalScheme U := N.normal U p hEt hSurj
  have hred : IsReduced U := IsNormalScheme.isReduced U
  have hA := stalkFractionRing_trdeg_le_of_isPureDimensional K U fU hfU hred hpure u
  have hB := chartComposite_eq_canonicalStalkFraction K W N U p hEt hSurj u ιF hιF fU rfl
  refine ⟨((chartRationalPullback X W N U p hEt hSurj u).comp
    N.fieldIso.toRingHom).comp ιF, rfl, ?_⟩
  rw [hB]
  exact hA

end HodgeAtoms.Stack.IntegralSubstack
