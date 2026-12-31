module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Chow.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization
import Other.AlgebraicGeometry.Cycle.SmoothPair.PointCoclassSection
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api

@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The rational homology class of a closed point has degree one: its augmentation in
degree zero is one. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_cohomology.closed_point_integral.point_homology_degree"]
theorem closedPointHomology_augmentation_eq_one (N : ℕ)
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [IsLocallyNoetherian Y.left] [IsProjective Y.hom]
    [LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ))]
    [SmoothOfRelativeDimension N Y.hom] [ConnectedSpace Y.left] [DecidableEq Y.left]
    (x : Y.left) (hx : IsClosed ({x} : Set Y.left))
    (cx : ↥(TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Y.left 0))
    (hcx : (cx : AlgebraicCycle Y.left ℤ) = Function.locallyFinsuppWithin.single x 1) :
    ((TopCat.of (ComplexPoint Y)).singularHomology₀ε (ModuleCat.of ℚ ℚ)).hom
        (projectiveCycleClass Y 0
          (TensorProduct.tmul ℤ (1 : ℚ) (TauCeti.AlgebraicGeometry.Chow.cycleClass cx))) = 1 := by
  classical
  let X := Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))
  letI : IsProjective X.hom := complexSpecIdentity_isProjective
  letI : AlgebraicGeometry.IsIntegral X.left := inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of ℂ)))
  letI : IsLocallyNoetherian X.left :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of ℂ)))
  letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of ℂ))))
  letI : Unique X.left := by
    change Unique (Spec (CommRingCat.of ℂ))
    infer_instance
  let g := genericPoint X.left
  let α : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.left 0 :=
    ⟨Function.locallyFinsuppWithin.single g 1,
      TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff.mpr (by
        intro y _
        apply TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr
        exact ⟨0, Order.height_eq_zero.mpr (fun z _ => (Subsingleton.elim y z).le), rfl⟩)⟩
  let z : ComplexPoint Y := Over.homMk
    (AlgebraicGeometry.pointOfClosedPoint Y.hom x hx)
    (AlgebraicGeometry.pointOfClosedPoint_comp Y.hom x hx)
  letI : IsClosedImmersion z.left :=
    AlgebraicGeometry.ComplexPoint.complexPoint_isClosedImmersion Y z
  letI : IsProper z.left := inferInstance
  have hgx : z.left g = x := by
    simp [z, AlgebraicGeometry.pointOfClosedPoint_apply]
  have hαpush :
      (TauCeti.AlgebraicGeometry.Chow.cyclesPushforward z.left α :
        AlgebraicCycle Y.left ℤ) = Function.locallyFinsuppWithin.single x 1 := by
    ext y
    by_cases hy : y = x
    · subst y
      rw [← hgx, TauCeti.AlgebraicGeometry.Chow.cyclesPushforward_apply]
      simp [α]
    · have hy' : y ∉ Set.range z.left := by
        rintro ⟨u, hu⟩
        have hux : z.left u = x := by
          simpa [z] using AlgebraicGeometry.pointOfClosedPoint_apply Y.hom x hx u
        exact hy (hu.symm.trans hux)
      rw [TauCeti.AlgebraicGeometry.Chow.cyclesPushforward_apply_of_notMem_range
        (i := z.left) α hy']
      simp [hy]
  have hαpush' : TauCeti.AlgebraicGeometry.Chow.cyclesPushforward z.left α = cx := by
    apply Subtype.ext
    exact hαpush.trans hcx.symm
  have hmap : HodgeAtoms.Chow.ChowGroup.map ℂ z.left
      (TauCeti.AlgebraicGeometry.Chow.cycleClass α) =
        TauCeti.AlgebraicGeometry.Chow.cycleClass cx := by
    rw [HodgeAtoms.Chow.ChowGroup.map_cycleClass,
      TauCeti.AlgebraicGeometry.Chow.cyclesMap_eq_cyclesPushforward, hαpush']
  let a : TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left 0 :=
    (TauCeti.AlgebraicGeometry.Chow.ChowGroup.equivIntOfUnique X.left).symm 1
  have ha : TauCeti.AlgebraicGeometry.Chow.cycleClass α = a := by
    apply (TauCeti.AlgebraicGeometry.Chow.ChowGroup.equivIntOfUnique X.left).injective
    rw [TauCeti.AlgebraicGeometry.Chow.ChowGroup.equivIntOfUnique_cycleClass]
    have hcoeff : (TauCeti.AlgebraicGeometry.Chow.ChowGroup.equivIntOfUnique X.left) a = 1 := by
      simp [a]
    rw [hcoeff]
    simp [α, show (default : X.left) = g from Subsingleton.elim _ _]
  have hsource : projectiveCycleClass X 0
      (TensorProduct.tmul ℤ (1 : ℚ) (TauCeti.AlgebraicGeometry.Chow.cycleClass α)) =
        (TauCeti.singularHomology₀Section
          (X := TopCat.of (ComplexPoint X)) (ModuleCat.of ℚ ℚ) (𝟙 X)).hom 1 := by
    have hspec := HodgeAtoms.projectiveCycleClass_specComplex
    have hspec' : projectiveCycleClass X 0 (TensorProduct.tmul ℤ (1 : ℚ) a) =
        (TauCeti.singularHomology₀Section
          (X := TopCat.of (ComplexPoint X)) (ModuleCat.of ℚ ℚ) (𝟙 X)).hom 1 := by
      exact hspec.1
    have hrewrite := congrArg (fun b : TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left 0 =>
      projectiveCycleClass X 0 (TensorProduct.tmul ℤ (1 : ℚ) b)) ha
    exact hrewrite.trans hspec'
  have hnat := HodgeAtoms.projectiveCycleClass_proper_pushforward X Y z 0
    (TensorProduct.tmul ℤ (1 : ℚ) (TauCeti.AlgebraicGeometry.Chow.cycleClass α))
  have hmap' : (HodgeAtoms.Chow.ChowGroup.map ℂ z.left).toIntLinearMap
      (TauCeti.AlgebraicGeometry.Chow.cycleClass α) =
        TauCeti.AlgebraicGeometry.Chow.cycleClass cx := by
    simpa using hmap
  rw [TensorProduct.map_tmul, LinearMap.id_apply, hmap'] at hnat
  have hnat' : projectiveCycleClass Y 0
      (TensorProduct.tmul ℤ (1 : ℚ) (TauCeti.AlgebraicGeometry.Chow.cycleClass cx)) =
      AlgebraicTopology.Singular.homologyMap ℚ 0
        (AlgebraicGeometry.complexAnalytification.map z)
        (projectiveCycleClass X 0
          (TensorProduct.tmul ℤ (1 : ℚ) (TauCeti.AlgebraicGeometry.Chow.cycleClass α))) := by
    simpa using hnat
  have hεnaturality :
      ((TopCat.of (ComplexPoint Y)).singularHomology₀ε (ModuleCat.of ℚ ℚ)).hom.comp
          (AlgebraicTopology.Singular.homologyMap ℚ 0
            (AlgebraicGeometry.complexAnalytification.map z)) =
        ((TopCat.of (ComplexPoint X)).singularHomology₀ε (ModuleCat.of ℚ ℚ)).hom := by
    exact congrArg
      (fun f : AlgebraicTopology.Singular.Homology ℚ
          (TopCat.of (ComplexPoint X)) 0 ⟶ ModuleCat.of ℚ ℚ => f.hom)
      (TauCeti.singularHomologyMap_singularHomology₀ε
        (R := ModuleCat.of ℚ ℚ) (AlgebraicGeometry.complexAnalytification.map z))
  have hsection :
      (((TopCat.of (ComplexPoint X)).singularHomology₀ε (ModuleCat.of ℚ ℚ)).hom.comp
        (TauCeti.singularHomology₀Section
          (X := TopCat.of (ComplexPoint X)) (ModuleCat.of ℚ ℚ) (𝟙 X)).hom) 1 = 1 := by
    have h := congrArg
      (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => f.hom 1)
      (TauCeti.singularHomology₀Section_singularHomology₀ε
        (R := ModuleCat.of ℚ ℚ) (X := TopCat.of (ComplexPoint X))
        (x := (𝟙 X : ComplexPoint X)))
    exact h
  rw [hnat', hsource]
  change (((TopCat.of (ComplexPoint Y)).singularHomology₀ε
      (ModuleCat.of ℚ ℚ)).hom.comp
      (AlgebraicTopology.Singular.homologyMap ℚ 0
        (AlgebraicGeometry.complexAnalytification.map z)))
      ((TauCeti.singularHomology₀Section
        (X := TopCat.of (ComplexPoint X)) (ModuleCat.of ℚ ℚ) (𝟙 X)).hom 1) = 1
  rw [hεnaturality]
  exact hsection

end HodgeAtoms
