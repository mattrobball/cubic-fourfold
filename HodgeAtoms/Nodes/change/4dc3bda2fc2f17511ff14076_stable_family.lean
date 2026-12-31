module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_pullback
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A marked algebraic-space family is stable if every marked scheme model of each actual
geometric fiber is stable for the point target. A model identifies the projection and all
the markings. -/
@[blueprint "stable_marked_algebraic_space_family"]
def MarkedCurveFamily.IsStable {T : Scheme.{u}} {r : ℕ} (X : MarkedCurveFamily T r) :
    Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T),
    let F := X.pullback s
    let models := fun (P : PointedPrestableFamily (Spec (.of K)) r)
        (e : yoneda.obj P.total ≅ F.space.left.obj) ↦
      e.hom ≫ F.space.hom.hom = yoneda.map P.toBase ∧
        ∀ i, yoneda.map (P.marking i) ≫ e.hom = (F.marking i).hom
    ∀ P e, models P e →
      PrestableMap.IsStableMap (q := 𝟙 _) ⟨P, P.toBase, Category.comp_id _⟩

end HodgeAtoms.Stack
