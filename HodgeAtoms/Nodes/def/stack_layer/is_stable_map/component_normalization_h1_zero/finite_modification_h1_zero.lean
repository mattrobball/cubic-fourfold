module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Vanishing of structure-sheaf `H¹` passes from an integral proper curve to any finite
modification of that curve. -/
@[blueprint "stable_map_finite_modification_h1_zero"]
theorem subsingleton_cohomology_one_of_finite_modification
    (K : Type u) [Field K] {C N : Scheme.{u}}
    [C.Over (Spec (.of K))] [N.Over (Spec (.of K))]
    [Scheme.IsCurveOver (X := C) K] [Scheme.IsCurveOver (X := N) K]
    (ν : N ⟶ C) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of K))]
    (hC : Subsingleton
      (Scheme.Modules.Cohomology (SheafOfModules.unit C.ringCatSheaf) 1)) :
    Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit N.ringCatSheaf) 1) := by
  let O_C : C.Modules := SheafOfModules.unit C.ringCatSheaf
  let O_N : N.Modules := SheafOfModules.unit N.ringCatSheaf
  let φ := SheafOfModules.unitToPushforwardObjUnit ν.toRingCatSheafHom
  letI : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  letI : IsSchemeTheoreticallyDominant ν := .of_isDominant ν
  have hO_N : O_N.IsQuasicoherent := TauCeti.AlgebraicGeometry.isQuasicoherent_structureSheaf N
  letI : O_N.IsQuasicoherent := hO_N
  let ePush := ν.cohomologyPushforwardBaseLinearEquivOfIsAffineHom K O_N 1
  have hmap : Function.Surjective (Scheme.Modules.cohomologyMap φ 1) :=
    ν.cohomologyMap_unitToPushforwardObjUnit_one_surjective
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) K).le
  let g : Scheme.Modules.Cohomology O_C 1 → Scheme.Modules.Cohomology O_N 1 :=
    fun x => ePush (Scheme.Modules.cohomologyMap φ 1 x)
  have hgsurj : Function.Surjective g := ePush.surjective.comp hmap
  refine ⟨?_⟩
  intro a b
  obtain ⟨x, hx⟩ := hgsurj a
  obtain ⟨y, hy⟩ := hgsurj b
  calc
    a = g x := hx.symm
    _ = g y := congrArg g (Subsingleton.elim x y)
    _ = b := hy

end HodgeAtoms
