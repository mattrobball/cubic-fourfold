module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison

public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m

/-- Unfolding formula for `nativeEtaleSingleComparison` in any universe `u` and any degree `n`. -/
theorem nativeEtaleSingleComparison_def (X : Scheme.{u}) (n : ℤ) (M : X.Modules) :
    let φ := etaleZariskiRingedToposMorphism X
    let F := nativeZariskiModuleLift X
    let h := private_decl% (nativeZariskiModuleLift_exact X)
    letI := h.1
    letI := h.2.1
    letI := h.2.2
    letI := zariskiHasDerivedCategory X
    nativeEtaleSingleComparison X n M =
      (L(φ)).map ((F.mapDerivedCategorySingleFunctor n).hom.app M) ≫
        ringedToposSinglePullbackComparison φ n (F.obj M) := by rfl

end HodgeAtoms
