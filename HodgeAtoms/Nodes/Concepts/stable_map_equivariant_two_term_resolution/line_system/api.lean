module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system

public section
open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack.MarkedLineSystem
universe u
variable {B : Scheme.{u}} {Y : Over B} {n : ℕ}

/-- The line bundles of a system pulled back from the target. -/
theorem ofTarget_sheaf (N : InvertibleSheaf Y.left) (S : Over B)
    (x : MarkedMapObject Y.hom S.hom n) :
    (ofTarget N).sheaf S x = (InvertibleSheaf.pullback (x.of.obj.map ≫ pullback.fst _ _)).obj N :=
  (rfl)

/-- The line bundles of a tensor product of systems. -/
theorem tensor_sheaf (L K : MarkedLineSystem Y n) (S : Over B) (x : MarkedMapObject Y.hom S.hom n) :
    (L.tensor K).sheaf S x = (L.sheaf S x).tensorProduct (K.sheaf S x) := (rfl)

/-- The line bundles of a tensor power of a system. -/
theorem power_sheaf (L : MarkedLineSystem Y n) (r : ℕ) (S : Over B)
    (x : MarkedMapObject Y.hom S.hom n) :
    (L.power r).sheaf S x = TauCeti.tensorPow (L.sheaf S x) r := (rfl)

/-- The line bundles of the system of a polarization. -/
theorem ofPolarization_sheaf {H : InvertibleSheaf Y.left}
    {hH : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B),
      letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
      HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
        ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
    {d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData Y H hH n d hd)
    (S : Over B) (x : MarkedMapObject Y.hom S.hom n) :
    (ofPolarization pol).sheaf S x = pol.sheaf S x := (rfl)

end HodgeAtoms.Stack.MarkedLineSystem
