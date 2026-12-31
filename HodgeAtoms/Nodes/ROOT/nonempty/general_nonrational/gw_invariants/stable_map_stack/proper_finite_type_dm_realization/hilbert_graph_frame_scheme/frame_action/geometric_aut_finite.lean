module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.stability_iff_finite_automorphisms

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A stable marked map over an algebraically closed field has finitely many automorphisms. -/
theorem markedMap_finite_aut {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ) (K : Type u) [Field K]
    [IsAlgClosed K] (g : Spec (.of K) ⟶ S) (ξ : MarkedMapObject sY g n)
    (hξ : PrestableMap.IsStableMap ξ.of.obj) : Finite (Aut ξ) := by
  have h (g' : Spec (.of K) ⟶ S) (he : 𝟙 _ ≫ g = g') :
      Finite (Aut ((markedMapPull sY n
        (Over.homMk (𝟙 _) he : Over.mk g' ⟶ Over.mk g)).obj ξ)) := by
    subst g'
    exact ((stable_iff_finite_aut sY n).2 _ g ξ).mp hξ K (𝟙 _)
  have : Finite (Aut ((markedMapPull sY n (𝟙 (Over.mk g))).obj ξ)) :=
    h g (Category.id_comp g)
  let e := (markedMapPullId sY n (Over.mk g)).app ξ
  exact Finite.of_equiv (Aut ((markedMapPull sY n (𝟙 (Over.mk g))).obj ξ))
    (Aut.isoEquiv.trans ((Iso.isoCongr e e).trans Aut.isoEquiv.symm))

end HodgeAtoms.Stack
