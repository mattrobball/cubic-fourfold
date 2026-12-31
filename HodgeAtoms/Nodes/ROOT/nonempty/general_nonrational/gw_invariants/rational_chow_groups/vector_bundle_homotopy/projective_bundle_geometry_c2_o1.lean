module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_scheme_twist
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1.local_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1.open_twist

public section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The degree-one quotient of `P(D ⊗ M)` and `δ ≫ (t ⊗ 𝟙)` differ by an isomorphism. -/
theorem schemeO1_twist_iso_exists {T : Scheme.{u}} (D : QuasicoherentSheaf T)
    (M : InvertibleSheaf T) [D.obj.IsQuasicoherent] [(D.obj ⊗ M.obj).IsQuasicoherent]
    (hq : (D.obj ⊗ M.obj).IsQuasicoherent)
    (hπ : (schemeProjectiveBundleTwistIso T D.obj M).hom ≫
        Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) =
      Scheme.Modules.projectiveBundleπ (D.obj ⊗ M.obj)) :
    ∃ ψ : (schemeTautologicalO1 ⟨D.obj ⊗ M.obj, hq⟩).obj ≅
        (Scheme.Modules.pullback (schemeProjectiveBundleTwistIso T D.obj M).hom).obj
            (schemeTautologicalO1 D).obj ⊗
          (Scheme.Modules.pullback (Scheme.Modules.projectiveBundleπ (D.obj ⊗ M.obj))).obj M.obj,
      schemeQuasicoherentDegreeOneQuotient ⟨D.obj ⊗ M.obj, hq⟩ ≫ ψ.hom =
        Functor.OplaxMonoidal.δ
            (Scheme.Modules.pullback (Scheme.Modules.projectiveBundleπ (D.obj ⊗ M.obj)))
            D.obj M.obj ≫
          (quotientAlong (schemeQuasicoherentDegreeOneQuotient D) (schemeProjectiveBundleTwistIso T D.obj M).hom _ hπ ⊗ₘ 𝟙 _) := by
  haveI : SheafOfModules.isInvertible T M.obj := M.property
  haveI : Epi (schemeQuasicoherentDegreeOneQuotient ⟨D.obj ⊗ M.obj, hq⟩) :=
    schemeTautologicalQuotient_epi _
  haveI : Epi (schemeQuasicoherentDegreeOneQuotient D) := schemeTautologicalQuotient_epi D
  haveI : Epi (quotientAlong (schemeQuasicoherentDegreeOneQuotient D)
      (schemeProjectiveBundleTwistIso T D.obj M).hom _ hπ) := quotientAlong_epi _ _ _ _
  haveI : SheafOfModules.isInvertible _
      ((schemeTautologicalO1 ⟨D.obj ⊗ M.obj, hq⟩).obj) := (schemeTautologicalO1 _).property
  haveI : SheafOfModules.isInvertible _
      ((Scheme.Modules.pullback (schemeProjectiveBundleTwistIso T D.obj M).hom).obj
          (schemeTautologicalO1 D).obj) :=
    ((InvertibleSheaf.pullback (schemeProjectiveBundleTwistIso T D.obj M).hom).obj
      (schemeTautologicalO1 D)).property
  refine exists_iso_tensor_of_local_factor
    (Scheme.Modules.projectiveBundleπ (D.obj ⊗ M.obj)) D.obj M.obj
    (schemeQuasicoherentDegreeOneQuotient ⟨D.obj ⊗ M.obj, hq⟩)
    (quotientAlong (schemeQuasicoherentDegreeOneQuotient D)
      (schemeProjectiveBundleTwistIso T D.obj M).hom _ hπ) fun x => ?_
  obtain ⟨U, -, hxU, -, ⟨eU⟩⟩ :=
    Scheme.Modules.exists_isAffineOpen_mem_trivialization_le M.obj
      (x := Scheme.Modules.projectiveBundleπ (D.obj ⊗ M.obj) x) (W := ⊤) (by simp)
  have trivM' : 𝟙_ U.toScheme.Modules ≅ (Scheme.Modules.pullback U.ι).obj M.obj :=
    eU ≪≫ (Scheme.Modules.restrictFunctorIsoPullback U.ι).app M.obj
  obtain ⟨V, ι, hι, hrange, h, hh⟩ :=
    twist_quotient_factor_over_open U.ι D M trivM' hq hπ
  exact ⟨V, ι, hι, hrange x ⟨⟨_, hxU⟩, rfl⟩, h, hh⟩

end HodgeAtoms.Stack
