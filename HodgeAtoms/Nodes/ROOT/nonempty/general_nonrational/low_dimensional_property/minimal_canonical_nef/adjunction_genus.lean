module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.Concepts.AlgebraicSurfaceOverField
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisor_intersection_number
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.integral_curve_cartier
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_numberChild1
@[expose] public section
open CategoryTheory MonoidalCategory MonoidalClosed TopologicalSpace AlgebraicGeometry Scheme.Modules
open TauCeti.AlgebraicGeometry (LineBundleClass)
namespace HodgeAtoms

/-- Adjunction genus for an integral curve on a smooth projective surface:
`p_a(C) = 1 - χ(C, O_C)` and `C·C + K_S·C = 2 p_a(C) - 2`, where the
intersection numbers are the ones in `curve_intersection_number`
(`C·C` via `divisorIntersectionNumber`, `K_S·C` via
`LineBundleClass.intersectionNumber`), `p_a(C)` is the existing
`HodgeAtoms.arithmeticGenus` `1 - Scheme.Modules.eulerCharBelow ℂ C (unit) 2`,
and `χ(C, O_C)` at truncation `3` agrees with truncation `2` by cohomology
vanishing above degree `1`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus"]
theorem adjunctionGenus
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
    let OC : C.Modules := SheafOfModules.unit C.ringCatSheaf
    let ΩS := S.scheme.relativeDifferentials ℂ
    let ωS : S.scheme.Modules := (SheafOfModules.exteriorPower S.scheme.sheaf 2).obj ΩS
    let OplusInv : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
        i.ker (HodgeAtoms.integral_curve_cartier S.over C i hC)
    let ωInv : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme :=
      ⟨ωS, HodgeAtoms.canonicalSurfaceDifferentials_determinant_invertible S⟩
    let CdotC : ℤ :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisorIntersectionNumber
        S C f i hOver hC i.ker (HodgeAtoms.integral_curve_cartier S.over C i hC)
    let KdotC : ℤ :=
      LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk ωInv)
    let hstructPa : (C ↘ Spec (.of ℂ)) = f := rfl
    letI : IsProper (C ↘ Spec (.of ℂ)) :=
      hstructPa ▸ (hOver ▸ (inferInstance : IsProper (i ≫ S.structureMap)))
    let hdim : topologicalKrullDim C ≤ 1 := le_of_eq hC
    let pa : ℤ := HodgeAtoms.arithmeticGenus ℂ C hdim
    CdotC + KdotC = 2 * pa - 2 := by
  letI : S.scheme.Over (Spec (.of ℂ)) := ⟨S.structureMap⟩
  letI : C.Over (Spec (.of ℂ)) := ⟨f⟩
  letI : MonoidalCategory S.scheme.Modules :=
    TauCeti.SheafOfModules.monoidalCategory S.scheme.sheaf
  letI : MonoidalClosed S.scheme.Modules :=
    TauCeti.SheafOfModules.monoidalClosed S.scheme.sheaf
  let OplusInv : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme :=
    HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
      i.ker (HodgeAtoms.integral_curve_cartier S.over C i hC)
  let ωS : S.scheme.Modules :=
    (SheafOfModules.exteriorPower S.scheme.sheaf 2).obj (S.scheme.relativeDifferentials ℂ)
  let ωInv : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme :=
    ⟨ωS, HodgeAtoms.canonicalSurfaceDifferentials_determinant_invertible S⟩
  let hstructPa : (C ↘ Spec (.of ℂ)) = f := rfl
  letI : IsProper (C ↘ Spec (.of ℂ)) :=
    hstructPa ▸ (hOver ▸ (inferInstance : IsProper (i ≫ S.structureMap)))
  let hdim : topologicalKrullDim C ≤ 1 := le_of_eq hC
  let OC : C.Modules := SheafOfModules.unit C.ringCatSheaf
  have htrunc : Scheme.Modules.eulerCharBelow ℂ C OC 3 =
      Scheme.Modules.eulerCharBelow ℂ C OC 2 := by
    letI := Scheme.Modules.cohomologyBaseModule ℂ C OC 2
    have hnat := HodgeAtoms.native_structure_cohomology ℂ C hdim
    have hvan2 : Subsingleton
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OC 2) := by
      simpa [OC] using hnat.2 2 (by omega)
    have hz2 : Module.finrank ℂ
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OC 2) = 0 :=
      @Module.finrank_zero_of_subsingleton ℂ
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OC 2) _ _ _ _ hvan2
    rw [show (3 : ℕ) = 2 + 1 by norm_num,
      Scheme.Modules.eulerCharBelow_succ, hz2]
    simp
  have hpaChi : HodgeAtoms.arithmeticGenus ℂ C hdim =
      1 - Scheme.Modules.eulerCharBelow ℂ C OC 3 := by
    unfold HodgeAtoms.arithmeticGenus
    show 1 - Scheme.Modules.eulerCharBelow ℂ C OC 2 =
      1 - Scheme.Modules.eulerCharBelow ℂ C OC 3
    rw [← htrunc]
  have hSeq : Scheme.Modules.eulerCharBelow ℂ C OC 3 =
        Scheme.Modules.eulerCharBelow ℂ S.scheme (SheafOfModules.unit S.scheme.ringCatSheaf) 3 -
          Scheme.Modules.eulerCharBelow ℂ S.scheme i.ker.toModules 3 := by
    have hraw :=
      (HodgeAtoms.structure_sequence_euler S.scheme S.structureMap C i hC).2.2.2.2.2.2.2.2.2.2.2
    rw [hOver] at hraw
    exact hraw
  have hRR : 2 * Scheme.Modules.eulerCharBelow ℂ S.scheme i.ker.toModules 3 =
        2 * Scheme.Modules.eulerCharBelow ℂ S.scheme (SheafOfModules.unit S.scheme.ringCatSheaf) 3 +
          LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk OplusInv) +
          LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk ωInv) :=
    HodgeAtoms.riemannRochMinusCurve S hSdim hS C f i hOver hC
  have hCC :
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisorIntersectionNumber
            S C f i hOver hC i.ker (HodgeAtoms.integral_curve_cartier S.over C i hC) =
          LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk OplusInv) := rfl
  show
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisorIntersectionNumber
        S C f i hOver hC i.ker (HodgeAtoms.integral_curve_cartier S.over C i hC) +
      LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk ωInv) =
    2 * HodgeAtoms.arithmeticGenus ℂ C hdim - 2
  omega

end HodgeAtoms
