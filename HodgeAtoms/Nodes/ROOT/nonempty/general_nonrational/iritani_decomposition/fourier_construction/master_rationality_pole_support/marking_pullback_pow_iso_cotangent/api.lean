module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module.contact_line_identifications
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorExteriorSymmetricAlgebras
import StacksFrontier.AlgebraicGeometry.RegularIdealSheaf.SectionwiseKernel
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatCoproduct
import all TauCeti.AlgebraicGeometry.IdealSheaf.Module

public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open HodgeAtoms.Nodes.Concepts Stacks.AlgebraicGeometry.RegularIdealSheaf
open Scheme.Modules
namespace HodgeAtoms
universe u

/-- The restriction of a power of the ideal of a Cartier section is the corresponding
tensor power of its marked cotangent line. -/
theorem marking_pullback_pow_iso_cotangent {T X : Scheme.{u}} (π : X ⟶ T) (x : T ⟶ X)
    [IsClosedImmersion x] (hx : x ≫ π = 𝟙 T) (hJ : x.ker.IsEffectiveCartier) (k : ℕ) :
    Nonempty ((pullback x).obj (x.ker ^ k).sheaf ≅
      Stacks.SheafOfModules.tensorPower (Opens.grothendieckTopology T)
        (gwMarkedSectionCotangentLine π x) k) := by
  have he : x.ker.submodule = definingIdealOfHom x := by
    refine eq_definingIdealOfHom_of_mem_iff x x.ker.submodule ?_
    intro V s
    change s ∈ x.ker.submodule.toSubmodule.obj (Opposite.op V) ↔ _
    rw [Scheme.IdealSheafData.submodule_obj]
    exact x.mem_ker_sections_iff
  obtain ⟨e⟩ := pullback_idealSheaf_iso_markedSectionCotangentLine π x hx
  let d : (pullback x).obj x.ker.sheaf ≅ gwMarkedSectionCotangentLine π x :=
    (pullback x).mapIso (eqToIso (congrArg SheafOfModules.Submodule.toSheafOfModules he) ≪≫
      definingIdealOfHomIso x) ≪≫ e
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨(pullback x).mapIso (asIso (⊤ : X.IdealSheafData).sheafι) ≪≫ pullbackObjUnitIso x⟩
  | succ n ih =>
    cases n with
    | zero =>
      rw [pow_one]
      exact ⟨d⟩
    | succ n =>
      obtain ⟨a⟩ := ih
      rw [pow_succ' x.ker (n+1)]
      have : IsIso (x.ker.sheafMul (x.ker ^ (n+1))) := x.ker.isIso_sheafMul (TauCeti.isEffectiveCartier_pow hJ _)
      refine ⟨(pullback x).mapIso (asIso (x.ker.sheafMul (x.ker ^ (n+1)))).symm ≪≫
        (Functor.Monoidal.μIso (pullback x) x.ker.sheaf (x.ker ^ (n+1)).sheaf).symm ≪≫
        (d ⊗ᵢ a) ≪≫ ?_⟩
      let L := gwMarkedSectionCotangentLine π x
      let M := Stacks.SheafOfModules.tensorPower (Opens.grothendieckTopology T) L (n+1)
      exact SheafOfModules.tensorUnderlyingIso (R := T.sheaf) L M ≪≫
        (PresheafOfModules.sheafification (R := T.ringCatSheaf) (𝟙 T.ringCatSheaf.obj)).mapIso
          (Stacks.SheafOfModules.FlatCoproduct.tensorObjIso T.presheaf L.val M.val).symm ≪≫
        eqToIso (Stacks.SheafOfModules.Tensor.sheafTensor_obj_obj T.sheaf L M).symm

end HodgeAtoms
