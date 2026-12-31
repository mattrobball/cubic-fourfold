module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Oka.Analytification.GAGA.SheafAnalytification
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.projective_analytification_complex_points_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.analytic_picard_algebraic.rank_one_faithfully_flat_descent_generator
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Oka.Geometry.RingedSpace.LocallyRingedSpace.ModulesStalk
import Oka.Geometry.RingedSpace.LocallyRingedSpace.RestrictModulesOver
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality

public section

open AlgebraicGeometry CategoryTheory

open scoped TensorProduct

namespace HodgeAtoms

/-- If the analytification of `F` is invertible, then at every closed point the
algebraic stalk of `F` is free of rank one on a single generator. -/
@[blueprint "analytic_invertible_closed_stalk_generator"]
theorem analytic_invertible_closed_stalk_generator
    (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ)
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (hY : «def.projective_variety» Y.left Y.hom)
    (F : SheafOfModules Y.left.toLocallyRingedSpace.ringSheaf)
    [TauCeti.SheafOfModules.IsInvertible
      ((ComplexAnalytic.analytificationModules
        (schemeLFTOfOverComplex Y (inferInstance : LocallyOfFiniteType Y.hom))).obj F)]
    (x : Y.left) (hx : x ∈ closedPoints Y.left) :
    ∃ m : (Y.left.toLocallyRingedSpace.stalkFunctor x).obj F,
      Function.Bijective (LinearMap.toSpanSingleton (Y.left.presheaf.stalk x)
        ((Y.left.toLocallyRingedSpace.stalkFunctor x).obj F) m) := by
  obtain ⟨_, hProj⟩ := hY
  have : IsProjective Y.hom := hProj
  have hLFT : LocallyOfFiniteType Y.hom := inferInstance
  let T : ComplexAnalytic.SchemeLFTℂ.{0} := schemeLFTOfOverComplex Y hLFT
  obtain ⟨eH, heH⟩ := projectiveAnalytificationComplexPointsHomeomorph Y hLFT
  let z : ComplexPoint Y :=
    Over.homMk (pointOfClosedPoint Y.hom x hx) (pointOfClosedPoint_comp Y.hom x hx)
  have hunder : z.underlying = x := by
    simp only [Point.underlying, Point.stalkData]
    rw [SpecToEquivOfLocalRing_apply_fst]
    exact pointOfClosedPoint_apply Y.hom x hx (IsLocalRing.closedPoint ℂ)
  let w := eH.symm z
  have hbase : (ComplexAnalytic.analytificationπLRS T).base w = x := by
    rw [heH w, Homeomorph.apply_symm_apply]
    exact hunder
  let πr := ComplexAnalytic.analytificationπLRS T
  let Man := (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace
  rw [← hbase]
  have hff : (πr.stalkMap w).hom.FaithfullyFlat :=
    ComplexAnalytic.faithfullyFlat_stalkMap_analytificationπ T w
  let M_an : SheafOfModules Man.ringSheaf := πr.pullbackModules.obj F
  have : TauCeti.SheafOfModules.IsInvertible M_an := by
    simpa [ComplexAnalytic.analytificationModules, πr] using
      (inferInstance : TauCeti.SheafOfModules.IsInvertible
        ((ComplexAnalytic.analytificationModules T).obj F))
  let atlas := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M_an
  have hcov : TopologicalSpace.IsOpenCover atlas.X :=
    (Opens.coversTop_iff _ atlas.X).mp atlas.coversTop
  have hw : w ∈ ⨆ i, atlas.X i := by
    rw [hcov]
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_top]
    exact Set.mem_univ _
  obtain ⟨i, hi⟩ := (TopologicalSpace.Opens.mem_iSup).mp hw
  let U := atlas.X i
  let YU := Man.restrict U.isOpenEmbedding
  let p : YU := ⟨w, hi⟩
  let f : YU ⟶ Man := Man.ofRestrict U.isOpenEmbedding
  let σ := f.stalkMapRingEquiv p
  let eSemi := f.stalkPullbackModulesSemilinearEquiv p M_an
  let eUnitOver : SheafOfModules.unit (Man.ringSheaf.over U) ≅ M_an.over U :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm ≪≫ atlas.iso i
  let eFun : SheafOfModules.unit YU.ringSheaf ≅
      (Man.restrictOverEquiv U).functor.obj (M_an.over U) :=
    (U.sheafOfModulesEquivOverUnit Man.ringSheaf).symm ≪≫
      (Man.restrictOverEquiv U).functor.mapIso eUnitOver
  let eRest : (Man.restrictModules U).obj M_an ≅ SheafOfModules.unit YU.ringSheaf :=
    Man.restrictModulesObjIso U M_an ≪≫ eFun.symm
  let eStalk : (YU.stalkFunctor p).obj ((Man.restrictModules U).obj M_an) ≃ₗ[YU.presheaf.stalk p]
      (YU.stalkFunctor p).obj (SheafOfModules.unit YU.ringSheaf) :=
    ((YU.stalkFunctor p).mapIso eRest).toLinearEquiv
  let eFree : (YU.stalkFunctor p).obj (SheafOfModules.unit YU.ringSheaf) ≃ₗ[YU.presheaf.stalk p]
      (YU.stalkFunctor p).obj (SheafOfModules.free (R := YU.ringSheaf) PUnit.{1}) :=
    ((YU.stalkFunctor p).mapIso (TauCeti.SheafOfModules.freePUnitIsoUnit YU.ringSheaf).symm).toLinearEquiv
  let eRank : (YU.stalkFunctor p).obj (SheafOfModules.free (R := YU.ringSheaf) PUnit.{1}) ≃ₗ[YU.presheaf.stalk p]
      YU.presheaf.stalk p :=
    (LocallyRingedSpace.basisStalkFree PUnit.{1} p).repr ≪≫ₗ
      Finsupp.uniqueLinearEquiv (R := YU.presheaf.stalk p) (M := YU.presheaf.stalk p) PUnit.unit
  let eChart : (YU.stalkFunctor p).obj ((Man.restrictModules U).obj M_an) ≃ₗ[YU.presheaf.stalk p]
      YU.presheaf.stalk p :=
    eStalk.trans (eFree.trans eRank)
  let N := (Man.stalkFunctor w).obj M_an
  let B := Man.presheaf.stalk w
  let _ := RingHomInvPair.of_ringEquiv σ
  let _ := RingHomInvPair.of_ringEquiv_symm σ
  let L : N →ₗ[B] B :=
    { toFun := fun n => σ.symm (eChart (eSemi.toLinearMap.toFun n))
      map_add' := fun a b => by
        have h1 : eSemi.toLinearMap.toFun (a + b) =
            eSemi.toLinearMap.toFun a + eSemi.toLinearMap.toFun b :=
          eSemi.map_add' a b
        simp only [h1, map_add]
        rfl
      map_smul' := fun r n => by
        have h1 : eSemi.toLinearMap.toFun (r • n) =
            σ r • eSemi.toLinearMap.toFun n :=
          eSemi.map_smul' r n
        simp only [h1, map_smul, smul_eq_mul, map_mul, RingHom.id_apply]
        have h2 : σ.symm (σ r) = r := σ.symm_apply_apply r
        rw [h2]
        exact (smul_eq_mul r _).symm }
  let eAn : N ≃ₗ[B] B :=
    LinearEquiv.ofBijective L <| by
      have hψ : (L : N → B) =
          σ.symm.toEquiv.toFun ∘ eChart.toEquiv.toFun ∘ eSemi.toLinearMap.toFun := by
        funext n
        rfl
      rw [hψ]
      exact (σ.symm.toEquiv.bijective.comp
        (eChart.toEquiv.bijective.comp eSemi.toEquiv.bijective))
  let R := Y.left.presheaf.stalk (πr.base w)
  let Malg := (Y.left.toLocallyRingedSpace.stalkFunctor (πr.base w)).obj F
  let φ : _ →+* _ := (πr.stalkMap w).hom
  have hφff : φ.FaithfullyFlat := hff
  let _ : Algebra R B := φ.toAlgebra
  have : Module.FaithfullyFlat ↑R ↑B := hφff
  let eLin : N ≃ₗ[B] (ModuleCat.extendScalars φ).obj Malg :=
    ((πr.pullbackModulesStalkIso w).app F).toLinearEquiv
  let eTen : (ModuleCat.extendScalars (algebraMap ↑R ↑B)).obj Malg ≃ₗ[↑B] (↑B ⊗[↑R] Malg) :=
    (ModuleCat.extendScalarsAlgebraMapIso Malg).toLinearEquiv
  exact exists_bijective_toSpanSingleton_of_faithfullyFlat
    ((eTen.symm.trans eLin.symm).trans eAn)

end HodgeAtoms
