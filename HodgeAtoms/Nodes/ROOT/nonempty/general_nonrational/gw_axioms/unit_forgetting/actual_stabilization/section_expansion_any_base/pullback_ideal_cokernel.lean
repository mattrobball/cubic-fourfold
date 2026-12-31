module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Unit
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Limits

/-- Pulling the quotient by an ideal back to a scheme on which the ideal
vanishes gives the structure sheaf. -/
theorem pullback_idealCokernel_iso {T X : Scheme.{u}} (s : T ⟶ X)
    (I : X.IdealSheafData) (hs : I ≤ s.ker) :
    Nonempty ((Scheme.Modules.pullback s).obj (cokernel (C := X.Modules) I.sheafι) ≅
      Scheme.Modules.unit T) := by
  let F := Scheme.Modules.pullback s
  have : F.IsLeftAdjoint := ⟨_, ⟨Scheme.Modules.pullbackPushforwardAdjunction s⟩⟩
  have : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  have hz : IsZero (I.comap s).sheaf := by
    rw [(I.le_ker_iff_comap_eq_bot s).mp hs]
    exact Scheme.IdealSheafData.isZero_sheaf_bot
  have hι : F.map I.sheafι ≫ (Scheme.Modules.pullbackObjUnitIso s).hom = 0 := by
    unfold F
    rw [← I.pullbackSheafHom_sheafι, hz.eq_zero_of_src (I.comap s).sheafι]
    exact comp_zero
  refine ⟨(PreservesCokernel.iso F I.sheafι).trans ?_⟩
  exact (cokernel.mapIso (F.map I.sheafι) (0 : F.obj I.sheaf ⟶ Scheme.Modules.unit T)
    (Iso.refl _) (Scheme.Modules.pullbackObjUnitIso s)
    (hι.trans comp_zero.symm)).trans cokernelZeroIsoTarget

end HodgeAtoms.Stack
