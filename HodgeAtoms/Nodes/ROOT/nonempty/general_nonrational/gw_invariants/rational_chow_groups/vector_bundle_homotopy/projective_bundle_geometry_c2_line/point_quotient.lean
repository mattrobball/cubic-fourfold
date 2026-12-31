module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.section_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_point_twist
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualQuasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_point_twist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.section_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The degree-one quotient of `EFl^∨` at a section of its projective bundle is the degree-one
quotient of `EF^∨` at the image section, twisted by `EL^∨`. -/
theorem schemeTensorTwistPointIso_quotient {T : Scheme.{u}} (EF EL EFl : FiniteLocallyFreeSheaf T)
    (hEL : ∀ t, EL.rank t = 1) (ψ : EFl ≅ EF ⊗ EL)
    (s : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent EFl).obj)
    (hs : s ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent EFl).obj = 𝟙 T)
    (s' : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent EF).obj)
    (hss' : s ≫ (schemeTensorTwistPointIso EF EL EFl hEL ψ).hom = s')
    (hs' : s' ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent EF).obj = 𝟙 T) :
    ∃ Φ : (Scheme.Modules.pullback s).obj (schemeTautologicalO1 (dualQuasicoherent EFl)).obj ≅
        (Scheme.Modules.pullback s').obj (schemeTautologicalO1 (dualQuasicoherent EF)).obj ⊗
          EL.dual.obj,
      quotientAtSection (schemeQuasicoherentDegreeOneQuotient (dualQuasicoherent EFl)) s hs ≫
          Φ.hom =
        (((Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
            ((FiniteLocallyFreeSheaf.dualFunctor.mapIso ψ.op).symm ≪≫
              finiteLocallyFree_dualTensorIso EF EL)) ≪≫
          (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι
            EF.dual EL.dual).symm).hom ≫
        (quotientAtSection (schemeQuasicoherentDegreeOneQuotient (dualQuasicoherent EF)) s' hs' ⊗ₘ
          𝟙 EL.dual.obj) := by
  let N : InvertibleSheaf T := ⟨EL.dual.obj,
    (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one EL.dual).mpr (fun t => by
      rw [FiniteLocallyFreeSheaf.rank_dual_apply]; exact hEL t)⟩
  let D := dualQuasicoherent EFl
  let D₀ := dualQuasicoherent EF
  have : D.obj.IsQuasicoherent := D.property
  have : D₀.obj.IsQuasicoherent := D₀.property
  have : SheafOfModules.isInvertible T N.obj := N.property
  have : (D₀.obj ⊗ N.obj).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_tensorObj T D₀.obj N.obj
  let θ : D.obj ≅ D₀.obj ⊗ N.obj :=
    ((Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
        ((FiniteLocallyFreeSheaf.dualFunctor.mapIso ψ.op).symm ≪≫
          finiteLocallyFree_dualTensorIso EF EL)) ≪≫
      (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι EF.dual EL.dual).symm
  let e : (Scheme.Modules.pullback (𝟙 T)).obj D.obj ≅ D₀.obj ⊗ N.obj :=
    (Scheme.Modules.pullbackId T).app D.obj ≪≫ θ
  have : IsIso e.hom := e.isIso_hom
  have : Epi e.hom := IsIso.epi_of_iso _
  let k := Scheme.Modules.projectiveBundleMap (𝟙 T) D.obj (D₀.obj ⊗ N.obj) e.hom
  have hsq := projectiveBundleMap_ofIso_isPullback (𝟙 T) D.obj (D₀.obj ⊗ N.obj) e
  have hk : IsIso k := hsq.isIso_fst_of_isIso
  have hkπ : k ≫ Scheme.Modules.projectiveBundleπ D.obj =
      Scheme.Modules.projectiveBundleπ (D₀.obj ⊗ N.obj) := hsq.w.trans (Category.comp_id _)
  have hhom : (schemeTensorTwistPointIso EF EL EFl hEL ψ).hom =
      inv k ≫ (schemeProjectiveBundleTwistIso T D₀.obj N).hom :=
    schemeTensorTwistPointIso_hom EF EL EFl hEL ψ
  refine schemeO1_section_twist D D₀ N θ k rfl hkπ
    (schemeProjectiveBundleTwistIso_hom_π T D₀.obj N) (s ≫ inv k) ?_ s ?_ hs s' ?_ hs'
  · rw [Category.assoc, ← hkπ, IsIso.inv_hom_id_assoc]
    exact hs
  · rw [Category.assoc, IsIso.inv_hom_id]
    exact Category.comp_id _
  · rw [Category.assoc, ← hhom]
    exact hss'

end HodgeAtoms.Stack
