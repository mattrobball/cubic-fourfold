module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear

@[expose] public section

open CategoryTheory AlgebraicGeometry Scheme.Modules

namespace HodgeAtoms

/- The canonical closed-immersion comparison on sheaf cohomology is linear over the base field.
The actions are the native base-ring actions on `Scheme.Modules.Cohomology`, induced from the
scheme structure maps. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.closed_immersion_cohomology"]
theorem closed_immersion_cohomology_complex_linear
    {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
    (i : X ⟶ Y) [IsClosedImmersion i]
    (hi : i ≫ (Y ↘ Spec (.of ℂ)) = (X ↘ Spec (.of ℂ)))
    (G : X.Modules) [G.IsQuasicoherent] (q : ℕ) :
    ∀ (c : ℂ) (x : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G q),
      ((TauCeti.AlgebraicGeometry.cohomologyPushforwardIso i G q).inv (c • x) :
          TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            ((Scheme.Modules.pushforward i).obj G) q) =
        c • ((TauCeti.AlgebraicGeometry.cohomologyPushforwardIso i G q).inv x :
          TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            ((Scheme.Modules.pushforward i).obj G) q) := by
  intro c x
  have hOver : i.IsOver (Spec (.of ℂ)) := ⟨hi⟩
  have h := (AlgebraicGeometry.Scheme.Hom.cohomologyPushforwardBaseLinearEquiv i ℂ G q).symm.map_smul c x
  simp only [AlgebraicGeometry.Scheme.Hom.cohomologyPushforwardBaseLinearEquiv_symm_apply] at h
  exact h

end HodgeAtoms

end
