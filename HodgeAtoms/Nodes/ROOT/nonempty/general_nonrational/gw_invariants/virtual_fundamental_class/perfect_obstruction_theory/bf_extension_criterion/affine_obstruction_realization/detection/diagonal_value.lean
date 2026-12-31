module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_map_cycle_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.coefficient_map_sections_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentConormalCycleValue.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {A B : Sheaf J CommRingCat.{u + 1}} {A' B' : Sheaf K CommRingCat.{u + 1}}
  {P : Sheaf J CommRingCat.{u + 1}}

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the diagonal comparison on a differential generator.
The ideal inclusion sends its value to the pulled-back second section
minus the pulled-back first section. -/
theorem affineObstruction_diagonal_value
    (φ : A ⟶ B) (l r : B ⟶ P) (μ : P ⟶ B)
    (hl : l ≫ μ = 𝟙 B) (hr : r ≫ μ = 𝟙 B)
    (i : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj P ⟶ A')
    (comm : (ringedInverseImage g.geometric).map μ ≫ g.structureMap = a ≫ i)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]
    (e : (cotangentCochainComplexOfSheafMap φ).homology 0 ≅
      (cotangentCochainComplexOfSheafMap μ).homology (-1))
    (he : IsCotangentDiagonalHomologyComparison φ l r μ e)
    (hμ : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} μ)).IsLE (-1))
    (hs : Sheaf.IsLocallySurjective i) (hq : cotangentStructureKernelSquareZero i)
    (hi : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} i)).IsLE (-1))
    {V : C} {U : D} (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (b : B.obj.obj (op V)) :
    let L := cotangentCochainComplexOfSheafMap.{u + 1} φ
    let N := cotangentCochainComplexOfSheafMap.{u + 1} μ
    let T := cotangentCochainComplexOfSheafMap.{u + 1} i
    let Q := cotangentKernelInQuotientRing.{u + 1} i
    let m := (cotangentSquareZeroKernel_existsUnique i hs hq).exists.choose
    let θ := homologyToSingleAddEquiv (DerivedCategory.Q.obj T) (-1) hi Q
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app (DerivedCategory.Q.obj T) ≫
        (cotangentSquareZeroQuotientTruncation i hs hq).hom ≫
        ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).hom.app Q)
    let F := (DerivedCategory.homologyFunctorFactors _ (-1)).app N
    let H := (DerivedCategory.homologyFunctorFactors _ (-1)).app T
    let c := (derivedPullbackTopHomologyIso g (DerivedCategory.Q.obj N) (-1) hμ).inv ≫
      (DerivedCategory.homologyFunctor _ (-1)).map (ringedToposCotangentMap μ i g a comm) ≫ H.hom
    ∃ z : (L.cycles 0).val.obj (op V),
      (L.iCycles 0).val.app (op V) z =
        (((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
            (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv.val.app (op V)
              (cotangentSheafGenerator φ 0 V (MvPolynomial.X b)) ∧
      (m.val.app (op U)).hom ((θ.val.app (op U)).hom ((H.inv.val.app (op U)).hom
        ((c.val.app (op U)).hom (modulePullbackPointValue g _ p
          ((F.inv.val.app (op V)).hom ((e.hom.val.app (op V)).hom
            (((L.homologyπ 0).val.app (op V)).hom z))))))) =
        cotangentPulledBackRingSections g.geometric a p (r.hom.app (op V) b) -
          cotangentPulledBackRingSections g.geometric a p (l.hom.app (op V) b) := by
  intro L N T Q m θ F H c
  obtain ⟨z, t, hz, ht, hzt⟩ := (isCotangentDiagonalHomologyComparison_iff φ l r μ e).mp he V b
  refine ⟨z, hz, ?_⟩
  let y := r.hom.app (op V) b - l.hom.app (op V) b
  let y' := cotangentPulledBackRingSections g.geometric a p y
  have hy : μ.hom.app (op V) y = 0 := by
    dsimp only [y]
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg (fun f => f.hom.app (op V) b) (hr.trans hl.symm))
  have hy' : i.hom.app (op U) y' = 0 := by
    have hw := cotangentPulledBackRingSections_square (g := g.geometric)
      (φ := μ) (φ' := i) (a := a) (b := g.structureMap) (comm := comm) (V := V) (U := U) p
    have hval : i.hom.app (op U) y' =
        cotangentPulledBackRingSections g.geometric g.structureMap p (μ.hom.app (op V) y) := by
      convert congrArg (fun f => f y) hw using 2
    rw [hval, hy, map_zero]
  obtain ⟨x, hx⟩ := ((cotangentSquareZeroKernel_existsUnique i hs hq).exists.choose_spec.2.2.1 U y').mp hy'
  obtain ⟨s, hsx, hsy⟩ := exists_cotangentKernelInSourceRing_lift i hs hq U x
  obtain ⟨t', ht', hv⟩ := exists_cycle_cotangentSquareZeroQuotientTruncation i hs hq hi U s
  have ht'' : (T.iCycles (-1)).val.app (op U) t' = cotangentConormalCycleValue i U y' :=
    ht'.trans (congrArg (cotangentConormalCycleValue i U) (hsy.trans hx))
  have hc := ringedToposCotangentMap_value_on_cycle μ i g a comm hμ p y t ht t' ht''
  have hc' : (c.val.app (op U)).hom (modulePullbackPointValue g _ p
      ((F.inv.val.app (op V)).hom ((e.hom.val.app (op V)).hom
        (((L.homologyπ 0).val.app (op V)).hom z)))) =
      ((T.homologyπ (-1)).val.app (op U)).hom t' := by
    exact (congrArg (fun v => (c.val.app (op U)).hom (modulePullbackPointValue g _ p
      ((F.inv.val.app (op V)).hom v))) hzt).trans hc
  rw [hc', ← map_sub]
  exact (congrArg (m.val.app (op U)).hom (hv.trans hsx)).trans hx

end HodgeAtoms.Stack
