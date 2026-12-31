module

public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family»
import all HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family»

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Unfolding characterization of stability for an `r`-marked prestable algebraic-space family:
every marked scheme model of every geometric fiber over an algebraically closed field in
universe `u` is stable as a prestable map to the base point. -/
theorem MarkedCurveFamily.isStable_def {T : Scheme.{u}} {r : ℕ} (X : MarkedCurveFamily T r) :
    X.IsStable ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T),
        let F := X.pullback s
        ∀ (P : PointedPrestableFamily (Spec (.of K)) r)
          (e : yoneda.obj P.total ≅ F.space.left.obj),
          (e.hom ≫ F.space.hom.hom = yoneda.map P.toBase ∧
            ∀ i, yoneda.map (P.marking i) ≫ e.hom = (F.marking i).hom) →
          PrestableMap.IsStableMap (q := 𝟙 _) ⟨P, P.toBase, Category.comp_id _⟩ := by
  rfl

end HodgeAtoms.Stack
