module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.Concepts.AlgebraicSurfaceOverField
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.ample_energy_positive.invertible_curve_degree.coherent_cohomology_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.integral_curve_cartier
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_numberChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Criterion
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
@[expose] public section
open CategoryTheory MonoidalCategory MonoidalClosed TopologicalSpace AlgebraicGeometry Scheme.Modules
open TauCeti.AlgebraicGeometry (LineBundleClass)
namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.intersection_euler_degree"]
theorem riemannRochMinusCurveIntersectionEulerDegree
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    (hSdim : topologicalKrullDim S.scheme = 2)
    (hS : AlgebraicSurfaceOverField S.scheme S.structureMap)
    (C : Scheme) [AlgebraicGeometry.IsIntegral C]
    (f : C ⟶ Spec (.of ℂ))
    (i : C ⟶ S.scheme) [IsClosedImmersion i]
    (hOver : i ≫ S.structureMap = f)
    (hC : topologicalKrullDim C = 1)
    [TauCeti.SheafOfModules.IsInvertible i.ker.toModules] :
    letI : S.scheme.Over (Spec (.of ℂ)) := ⟨S.structureMap⟩
    letI : C.Over (Spec (.of ℂ)) := ⟨f⟩
    letI : MonoidalCategory S.scheme.Modules :=
      TauCeti.SheafOfModules.monoidalCategory S.scheme.sheaf
    letI : MonoidalClosed S.scheme.Modules :=
      TauCeti.SheafOfModules.monoidalClosed S.scheme.sheaf
    let OS : S.scheme.Modules := SheafOfModules.unit S.scheme.ringCatSheaf
    let Ominus : S.scheme.Modules := i.ker.toModules
    let Oplus : S.scheme.Modules := (ihom Ominus).obj OS
    let ΩS := S.scheme.relativeDifferentials ℂ
    let ωS : S.scheme.Modules := (SheafOfModules.exteriorPower S.scheme.sheaf 2).obj ΩS
    let L : S.scheme.Modules := ωS ⊗ Oplus
    let LC : C.Modules := (Scheme.Modules.pullback i).obj L
    let OC : C.Modules := SheafOfModules.unit C.ringCatSheaf
    let OplusInv : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
        i.ker (HodgeAtoms.integral_curve_cartier S.over C i hC)
    let ωInv : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme :=
      ⟨ωS, HodgeAtoms.canonicalSurfaceDifferentials_determinant_invertible S⟩
    let LInv : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme :=
      TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct ωInv OplusInv
    LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk LInv) =
      Scheme.Modules.eulerCharBelow ℂ C LC 3 -
        Scheme.Modules.eulerCharBelow ℂ C OC 3 := by
  letI : S.scheme.Over (Spec (.of ℂ)) := ⟨S.structureMap⟩
  letI : C.Over (Spec (.of ℂ)) := ⟨f⟩
  letI : MonoidalCategory S.scheme.Modules :=
    TauCeti.SheafOfModules.monoidalCategory S.scheme.sheaf
  letI : MonoidalClosed S.scheme.Modules :=
    TauCeti.SheafOfModules.monoidalClosed S.scheme.sheaf
  let OS : S.scheme.Modules := SheafOfModules.unit S.scheme.ringCatSheaf
  let Ominus : S.scheme.Modules := i.ker.toModules
  let Oplus : S.scheme.Modules := (ihom Ominus).obj OS
  let ΩS := S.scheme.relativeDifferentials ℂ
  let ωS : S.scheme.Modules := (SheafOfModules.exteriorPower S.scheme.sheaf 2).obj ΩS
  let L : S.scheme.Modules := ωS ⊗ Oplus
  let LC : C.Modules := (Scheme.Modules.pullback i).obj L
  let OC : C.Modules := SheafOfModules.unit C.ringCatSheaf
  let OplusInv : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme :=
    HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
      i.ker (HodgeAtoms.integral_curve_cartier S.over C i hC)
  let ωInv : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme :=
    ⟨ωS, HodgeAtoms.canonicalSurfaceDifferentials_determinant_invertible S⟩
  let LInv : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct ωInv OplusInv
  haveI : IsProper i :=
    (Iff.mp (AlgebraicGeometry.IsClosedImmersion.iff_isProper_and_mono i) inferInstance).1
  haveI : IsProper S.structureMap := inferInstance
  haveI : IsProper f := by
    have hComp : IsProper (i ≫ S.structureMap) := inferInstance
    rw [hOver] at hComp
    exact hComp
  haveI : IsProper (C ↘ Spec (.of ℂ)) := by
    have hComp : IsProper (i ≫ S.structureMap) := inferInstance
    rw [hOver] at hComp
    exact hComp
  haveI : C.IsCurveOver ℂ := ⟨hC⟩
  haveI : IsLocallyNoetherian C :=
    LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of ℂ))
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := S.scheme.ringCatSheaf) ωS := ωInv.property
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := S.scheme.ringCatSheaf) Oplus := OplusInv.property
  haveI : ωS.IsLocallyFree := by
    let F := ωS
    exact inferInstanceAs F.IsLocallyFree
  haveI : ωS.IsFiniteType := by
    let F := ωS
    exact inferInstanceAs F.IsFiniteType
  haveI : Oplus.IsLocallyFree := by
    let F := Oplus
    exact inferInstanceAs F.IsLocallyFree
  haveI : Oplus.IsFiniteType := by
    let F := Oplus
    exact inferInstanceAs F.IsFiniteType
  haveI : ωS.IsQuasicoherent := by
    change ωInv.obj.IsQuasicoherent
    infer_instance
  haveI : Oplus.IsQuasicoherent := by
    change OplusInv.obj.IsQuasicoherent
    infer_instance
  have hLCcoh : SheafOfModules.IsCoherent LC := by
    exact HodgeAtoms.qc_finite_type_is_coherent_module LC
  have hOCcoh : SheafOfModules.IsCoherent OC := by
    exact HodgeAtoms.qc_finite_type_is_coherent_module OC
  have hLCvan :=
    HodgeAtoms.integral_projective_curve_coherent_cohomology_finite C LC hLCcoh
  have hOCvan :=
    HodgeAtoms.integral_projective_curve_coherent_cohomology_finite C OC hOCcoh
  have hLC2 : Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology LC 2) :=
    hLCvan.2 2 (by omega)
  have hOC2 : Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OC 2) :=
    hOCvan.2 2 (by omega)
  have hLC3 : Scheme.Modules.eulerCharBelow ℂ C LC 3 =
      Scheme.Modules.eulerCharBelow ℂ C LC 2 := by
    rw [Scheme.Modules.eulerCharBelow_succ]
    letI : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology LC 2) := hLC2
    rw [Module.finrank_zero_of_subsingleton]
    norm_num
  have hOC3 : Scheme.Modules.eulerCharBelow ℂ C OC 3 =
      Scheme.Modules.eulerCharBelow ℂ C OC 2 := by
    rw [Scheme.Modules.eulerCharBelow_succ]
    letI : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OC 2) := hOC2
    rw [Module.finrank_zero_of_subsingleton]
    norm_num
  have hIntersection :
      LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk LInv) =
        Scheme.Modules.eulerCharBelow ℂ C LC 3 -
          Scheme.Modules.eulerCharBelow ℂ C OC 3 := by
    have hAtTwo :
        LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk LInv) =
          Scheme.Modules.eulerCharBelow ℂ C LC 2 -
            Scheme.Modules.eulerCharBelow ℂ C OC 2 := by
      have hLobj : LInv.obj ≅ L := by
        simpa [L, Oplus, Ominus, OS, ωInv, OplusInv, LInv,
          HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»] using
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso ωInv OplusInv)
      have hLCiso :
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj LInv).obj ≅ LC := by
        change (Scheme.Modules.pullback i).obj LInv.obj ≅
          (Scheme.Modules.pullback i).obj L
        exact (Scheme.Modules.pullback i).mapIso hLobj
      have hOCiso :
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial S.scheme)).obj ≅ OC := by
        change (Scheme.Modules.pullback i).obj
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial S.scheme).obj ≅
          SheafOfModules.unit C.ringCatSheaf
        exact TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackTrivialObjIso i ≪≫
          TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit C
      have h :=
        TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_mk_eq_eulerCharBelow_sub
          ℂ i LInv
      rw [Scheme.Modules.eulerCharBelow_congr ℂ hLCiso 2,
        Scheme.Modules.eulerCharBelow_congr ℂ hOCiso 2] at h
      exact h
    calc
      _ = Scheme.Modules.eulerCharBelow ℂ C LC 2 -
          Scheme.Modules.eulerCharBelow ℂ C OC 2 := hAtTwo
      _ = Scheme.Modules.eulerCharBelow ℂ C LC 3 -
          Scheme.Modules.eulerCharBelow ℂ C OC 3 := by
            rw [← hLC3, ← hOC3]
  exact hIntersection

end HodgeAtoms
