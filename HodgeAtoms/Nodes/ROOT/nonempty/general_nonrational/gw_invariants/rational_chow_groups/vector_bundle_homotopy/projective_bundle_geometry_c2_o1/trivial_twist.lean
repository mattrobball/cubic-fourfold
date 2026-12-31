module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_scheme_twist
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_twist_trivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_twist_nat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1.quotient_along
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1.pullback_comparisons
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1.quotient_along_square
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1.base_change_along

public section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- When `M` is trivial, `δ ≫ (t ⊗ 𝟙)` factors through the degree-one quotient of `P(D ⊗ M)`,
where `t` is the quotient of `P(D)` pulled back along the twist isomorphism. -/
theorem twist_quotient_factor_of_trivial {T : Scheme.{u}} (D : QuasicoherentSheaf T)
    (M : InvertibleSheaf T) [D.obj.IsQuasicoherent] [(D.obj ⊗ M.obj).IsQuasicoherent]
    (trivM : 𝟙_ T.Modules ≅ M.obj)
    (hq : (D.obj ⊗ M.obj).IsQuasicoherent)
    (hπ : (schemeProjectiveBundleTwistIso T D.obj M).hom ≫
        Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) =
      Scheme.Modules.projectiveBundleπ (D.obj ⊗ M.obj)) :
    ∃ h : (schemeTautologicalO1 ⟨D.obj ⊗ M.obj, hq⟩).obj ⟶
        (Scheme.Modules.pullback (schemeProjectiveBundleTwistIso T D.obj M).hom).obj
            (schemeTautologicalO1 D).obj ⊗
          (Scheme.Modules.pullback (Scheme.Modules.projectiveBundleπ (D.obj ⊗ M.obj))).obj M.obj,
      schemeQuasicoherentDegreeOneQuotient ⟨D.obj ⊗ M.obj, hq⟩ ≫ h =
        Functor.OplaxMonoidal.δ
            (Scheme.Modules.pullback (Scheme.Modules.projectiveBundleπ (D.obj ⊗ M.obj)))
            D.obj M.obj ≫
          (quotientAlong (schemeQuasicoherentDegreeOneQuotient D) (schemeProjectiveBundleTwistIso T D.obj M).hom _ hπ ⊗ₘ 𝟙 _) := by
  let DM : QuasicoherentSheaf T := ⟨D.obj ⊗ M.obj, hq⟩
  haveI : DM.obj.IsQuasicoherent := hq
  let τ : D.obj ≅ D.obj ⊗ M.obj := (ρ_ D.obj).symm ≪≫ MonoidalCategory.whiskerLeftIso D.obj trivM
  let τpb : (Scheme.Modules.pullback (𝟙 T)).obj D.obj ≅ DM.obj :=
    (Scheme.Modules.pullbackId T).app D.obj ≪≫ τ
  haveI : Epi τpb.hom := @IsIso.epi_of_iso _ _ _ _ τpb.hom τpb.isIso_hom
  have htw : (schemeProjectiveBundleTwistIso T D.obj M).hom =
      Scheme.Modules.projectiveBundleMap (𝟙 T) D.obj DM.obj τpb.hom :=
    schemeProjectiveBundleTwistIso_eq_map_of_trivial D.obj M trivM
  have w : (schemeProjectiveBundleTwistIso T D.obj M).hom ≫
        Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) =
      Scheme.Modules.projectiveBundleπ (DM.obj : T.Modules) ≫ 𝟙 T :=
    hπ.trans (Category.comp_id _).symm
  obtain ⟨Ψ, hΨ⟩ := schemeO1_baseChange_along (𝟙 T) D DM τpb
    (schemeProjectiveBundleTwistIso T D.obj M).hom htw w
  exact quotientAlong_factor_of_trivial (schemeQuasicoherentDegreeOneQuotient D)
    (schemeQuasicoherentDegreeOneQuotient DM) trivM (schemeProjectiveBundleTwistIso T D.obj M).hom
    hπ Ψ (quotientAlong_of_id (schemeQuasicoherentDegreeOneQuotient D)
      (schemeQuasicoherentDegreeOneQuotient DM) τ.hom τpb.hom rfl
      (schemeProjectiveBundleTwistIso T D.obj M).hom w hπ Ψ.hom hΨ)


end HodgeAtoms.Stack
