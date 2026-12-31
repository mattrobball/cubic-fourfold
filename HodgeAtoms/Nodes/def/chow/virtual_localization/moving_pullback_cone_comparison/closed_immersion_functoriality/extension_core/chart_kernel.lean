module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_zero
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.pullback_sections_closed
import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.CechExplicitComparison
public section
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_chartKernel {F X : StackInGroupoids.{0}} {i : StackInGroupoids.Hom F X}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    (U : SchemeChartEtaleObjectData F.toSchPseudofunctor)
    (T : SchemeChartEtaleObjectData X.toSchPseudofunctor) [IsAffine T.U]
    (a : ((sectionPairFunctor i hX hF).obj T.object).obj.obj (op U.object))
    (j : U.U ⟶ T.U) [AlgebraicGeometry.IsClosedImmersion j]
    (hj : relativeChartMap i hF hX U T a = j)
    (v : Γ(j.conormal.obj, ⊤)) :
    ∃ (σ : Γ(j.ker.sheaf, ⊤)) (w : (cotangentKernelInSourceRing.{1}
        (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op U.object)),
      v = -(Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
        (j.pullbackSections j.ker.sheaf ⊤ σ)) ∧
      dmConormalKernelInclusion i hX hF U.object w =
        dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a)
          (dmChartFunction T (j.ker.sheafι.app ⊤ σ)) := by
  obtain ⟨σ,hσ⟩ := surjective_pullbackSectionsLE_top_of_isClosedImmersion j j.ker.sheaf
    (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.hom ⊤ (-v))
  have hk := (dmConormalPulledBackFunction_mem_ker_iff U T a
    (j.ker.sheafι.app ⊤ σ)).mpr (by
      rw [hj]
      exact (Scheme.Hom.mem_ker_sections_iff j).mp (j.ker.sheafι_app_mem ⊤ σ))
  obtain ⟨κ,hκ,hk'⟩ := dmConormalKernelInclusion_spec i hX hF
  obtain ⟨w,hw⟩ := (hk' (op U.object)).2.2 _ hk
  refine ⟨σ,w,?_, (hκ U.object w).symm.trans hw⟩
  rw [← j.pullbackSectionsLE_top, hσ]
  have h := congrArg (fun m => Scheme.Modules.Hom.app m ⊤ (-v))
    j.conormalObjIsoPullbackKer.hom_inv_id
  exact (neg_neg v).symm.trans (congrArg Neg.neg h.symm)
end HodgeAtoms
