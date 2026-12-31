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

public section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Base change of the degree-one quotient of `P(D)` along a map `k` that equals the bundle map of
an isomorphism `e : g^* D ≅ D'`. -/
theorem schemeO1_baseChange_along {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    [D.obj.IsQuasicoherent] [D'.obj.IsQuasicoherent]
    (e : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj) [Epi e.hom]
    (k : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) ⟶
      Scheme.Modules.projectiveBundle (D.obj : T.Modules))
    (hk : k = Scheme.Modules.projectiveBundleMap g D.obj D'.obj e.hom)
    (w : k ≫ Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) =
      Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules) ≫ g) :
    ∃ ψ : (Scheme.Modules.pullback k).obj (schemeTautologicalO1 D).obj ≅
        (schemeTautologicalO1 D').obj,
      quotientAlong (schemeQuasicoherentDegreeOneQuotient D) k
          (Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules) ≫ g) w ≫ ψ.hom =
        (Scheme.Modules.pullbackComp
            (Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules)) g).inv.app D.obj ≫
          (Scheme.Modules.pullback
            (Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules))).map e.hom ≫
          schemeQuasicoherentDegreeOneQuotient D' := by
  subst hk
  obtain ⟨ψ, hψ⟩ := schemeO1_baseChange_iso g D D' e
  refine ⟨ψ, ?_⟩
  refine Eq.trans ?_ (congrArg ((Scheme.Modules.pullbackComp
    (Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules)) g).inv.app D.obj ≫ ·) hψ)
  refine (congrArg (· ≫ ψ.hom) (quotientAlong_def (schemeQuasicoherentDegreeOneQuotient D)
    _ _ w)).trans ?_
  exact (Iso.inv_hom_id_app_assoc (Scheme.Modules.pullbackComp
      (Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules)) g) D.obj _).symm.trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)


end HodgeAtoms.Stack
