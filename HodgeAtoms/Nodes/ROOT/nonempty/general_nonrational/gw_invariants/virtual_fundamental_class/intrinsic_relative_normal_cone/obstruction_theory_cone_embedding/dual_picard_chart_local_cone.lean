module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_symmetric_cone
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.cone_stack_presentation_public.gradedConeProj
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

universe u

/-- Over a locally Noetherian scheme, the dual of a finite locally free sheaf is a coherent
quasicoherent sheaf. -/
theorem dualFiniteLocallyFreeSheaf_isCoherent {U : Scheme.{u}} [IsLocallyNoetherian U]
    (F : FiniteLocallyFreeSheaf U) :
    SheafOfModules.IsCoherent
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F.dual).obj := by
  have hq : ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F.dual).obj.IsQuasicoherent := by
    rw [FiniteLocallyFreeSheaf.toQuasicoherent_obj_obj]
    infer_instance
  have ht : ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F.dual).obj.IsFiniteType := by
    rw [FiniteLocallyFreeSheaf.toQuasicoherent_obj_obj]
    infer_instance
  haveI := hq
  haveI := ht
  exact qc_finite_type_is_coherent_module
    ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F.dual).obj

/-- The degree-one component of the symmetric cone algebra is of finite type. -/
theorem dualPicardChartSymmetricConeAlgebra_degreeOne_isFiniteType
    {U : Scheme.{u}} (D : QuasicoherentSheaf U) (hD : SheafOfModules.IsCoherent D.obj) :
    ((dualPicardChartSymmetricConeAlgebra D hD).B.obj.X 1).IsFiniteType :=
  (dualPicardChartSymmetricConeAlgebra D hD).oneComponent_coherent.isFiniteType

set_option backward.isDefEq.respectTransparency false in
/-- The graded cone scheme of the symmetric cone algebra of the dual of a finite locally
free sheaf `F` is the total space of `F`, over the base. -/
noncomputable def dualPicardChartConeOverIsoTotalSpace {U : Scheme.{u}}
    (F : FiniteLocallyFreeSheaf U)
    (hD : SheafOfModules.IsCoherent
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F.dual).obj) :
    ((gradedRelativeSpec U).obj
      (op (dualPicardChartSymmetricConeAlgebra
        ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F.dual) hD).B)).fst ≅
      (totalSpaceScheme U).obj F := by
  refine eqToIso ?_
  rw [dualPicardChartSymmetricConeAlgebra_B]
  rfl

/-- The graded cone scheme of the symmetric cone algebra of the dual of `F` is the
underlying scheme of the total space of `F`. -/
noncomputable def dualPicardChartConeSchemeIsoTotalSpace {U : Scheme.{u}}
    (F : FiniteLocallyFreeSheaf U)
    (hD : SheafOfModules.IsCoherent
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F.dual).obj) :
    gradedConeScheme
        (dualPicardChartSymmetricConeAlgebra
          ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F.dual) hD) ≅
      ((totalSpaceScheme U).obj F).left where
  hom := (dualPicardChartConeOverIsoTotalSpace F hD).hom.left
  inv := (dualPicardChartConeOverIsoTotalSpace F hD).inv.left
  hom_inv_id := AffineSchemeOver.hom_left_inv_left _
  inv_hom_id := AffineSchemeOver.inv_left_hom_left _

/-- The isomorphism from the cone scheme to the total space is over the base. -/
theorem dualPicardChartConeSchemeIsoTotalSpace_hom_proj {U : Scheme.{u}}
    (F : FiniteLocallyFreeSheaf U)
    (hD : SheafOfModules.IsCoherent
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F.dual).obj) :
    (dualPicardChartConeSchemeIsoTotalSpace F hD).hom ≫
        ((totalSpaceScheme U).obj F).hom =
      gradedConeProj
        (dualPicardChartSymmetricConeAlgebra
          ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F.dual) hD) :=
  MorphismProperty.Over.w (dualPicardChartConeOverIsoTotalSpace F hD).hom

end HodgeAtoms
