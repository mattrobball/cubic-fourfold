module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory

theorem HodgeAtoms.localDeterminantLine_eq
    {S W P : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (d : ℕ)
    (hsmooth : SmoothOfRelativeDimension d p) (hpositive : 1 ≤ d)
    (hregular : HodgeAtoms.IsRegularClosedImmersion i)
    (hconormalRank : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧
      Nonempty
        (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅
          ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hregular.1)).obj).over U)) :
    HodgeAtoms.localDeterminantLine p i d hsmooth hpositive hregular hconormalRank =
      letI : IsClosedImmersion i := hregular.1
      let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
        ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
          S.sheaf P.sheaf).symm ⟨p.c⟩
      let Ω : P.Modules :=
        (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
      ((SheafOfModules.exteriorPower W.sheaf d).obj ((Scheme.Modules.pullback i).obj Ω)) ⊗
        (ihom (((SheafOfModules.exteriorPower W.sheaf (d - 1)).obj i.conormal.obj))).obj
          (𝟙_ W.Modules) := by
  rfl
