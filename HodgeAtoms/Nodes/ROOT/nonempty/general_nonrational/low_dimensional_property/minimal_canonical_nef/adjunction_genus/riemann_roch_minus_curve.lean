module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.Concepts.AlgebraicSurfaceOverField
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.degree_tensor_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.curve_euler_difference
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.intersection_euler_degree
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.integral_curve_cartier
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_numberChild1
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
@[expose] public section
open CategoryTheory MonoidalCategory MonoidalClosed TopologicalSpace AlgebraicGeometry Scheme.Modules
open TauCeti.AlgebraicGeometry (LineBundleClass)
namespace HodgeAtoms

/-- Riemann-Roch for `D = -C` on a smooth projective surface: 2 χ(S, O_S(-C)) = 2 χ(S, O_S) + C·C + K_S·C. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve"]
theorem riemannRochMinusCurve
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    (hSdim : topologicalKrullDim S.scheme = 2)
    (hS : AlgebraicSurfaceOverField S.scheme S.structureMap)
    (C : Scheme) [IsIntegral C]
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
    let dot (M : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme) : ℤ :=
      LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk M)
    2 * Scheme.Modules.eulerCharBelow ℂ S.scheme Ominus 3 =
      2 * Scheme.Modules.eulerCharBelow ℂ S.scheme OS 3 + dot OplusInv + dot ωInv := by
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
  let d := fun M : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme =>
    LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk M)
  have hCurveDiff := HodgeAtoms.riemannRochMinusCurveEulerDifference
    S hSdim hS C f i hOver hC
  have hIntersection := HodgeAtoms.riemannRochMinusCurveIntersectionEulerDegree
    S hSdim hS C f i hOver hC
  have hAdditive := degreeTensorAdditive S C f i hOver hC
  change 2 * Scheme.Modules.eulerCharBelow ℂ S.scheme i.ker.toModules 3 =
    2 * Scheme.Modules.eulerCharBelow ℂ S.scheme
        (SheafOfModules.unit S.scheme.ringCatSheaf) 3 +
      d OplusInv + d ωInv
  have hEuler : d LInv =
      2 * (Scheme.Modules.eulerCharBelow ℂ S.scheme i.ker.toModules 3 -
        Scheme.Modules.eulerCharBelow ℂ S.scheme
          (SheafOfModules.unit S.scheme.ringCatSheaf) 3) := by
    calc
      d LInv = Scheme.Modules.eulerCharBelow ℂ C LC 3 -
          Scheme.Modules.eulerCharBelow ℂ C OC 3 := by
            exact hIntersection
      _ = 2 * (Scheme.Modules.eulerCharBelow ℂ S.scheme i.ker.toModules 3 -
          Scheme.Modules.eulerCharBelow ℂ S.scheme
            (SheafOfModules.unit S.scheme.ringCatSheaf) 3) := hCurveDiff.symm
  have hDot : d LInv = d ωInv + d OplusInv := hAdditive.2.1 ωInv OplusInv
  omega

end HodgeAtoms
