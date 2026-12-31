module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_inr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_connecting
import StacksFrontier.CategoryTheory.Triangulated.HomologyOfTheMiddleVertex
public section
open CategoryTheory CategoryTheory.Pretriangulated CochainComplex DerivedCategory
namespace HodgeAtoms.CoherentConeMap
variable {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]

/-- A coherent comparison over a fixed source preserves cone homology
from degree minus one onwards if the target comparison does. -/
theorem truncIso {X Y Y' : CochainComplex B ℤ} {d : X ⟶ Y} {d' : X ⟶ Y'}
    {π : Q.obj Y ⟶ Q.obj Y'} {c : Q.obj (mappingCone d) ⟶ Q.obj (mappingCone d')}
    (h : CoherentConeMap d d' (𝟙 (Q.obj X)) π c)
    (hπ : ∀ n : ℤ, -1 ≤ n → IsIso ((homologyFunctor B n).map π)) :
    ∀ n : ℤ, -1 ≤ n → IsIso ((homologyFunctor B n).map c) := by
  intro n hn
  let φ : Q.mapTriangle.obj (mappingCone.triangle d) ⟶ Q.mapTriangle.obj (mappingCone.triangle d') :=
    { hom₁ := 𝟙 (Q.obj X)
      hom₂ := π
      hom₃ := c
      comm₁ := h.comm
      comm₂ := h.inr
      comm₃ := (Category.assoc _ _ _).trans h.connecting.symm }
  have hi : IsIso ((𝟙 (Q.obj X))⟦(1 : ℤ)⟧') := (CategoryTheory.shiftFunctor (DerivedCategory B) (1 : ℤ)).map_isIso _
  have hn' := hπ (n + 1) (by omega)
  exact Stacks.CategoryTheory.Functor.isIso_homology₂_of_triangleMorphism (homologyFunctor B 0)
    (rot_of_distTriang _ (mappingCone_triangle_distinguished d))
    (rot_of_distTriang _ (mappingCone_triangle_distinguished d'))
    ((rotate _).map φ) (n-1) n (n+1) (by omega) rfl
    (by simp only [rotate_map_hom₃, φ]; infer_instance)
    (hπ n hn)
    (by simp only [rotate_map_hom₃, φ]; infer_instance)
    (show Mono ((homologyFunctor B (n+1)).map π) by infer_instance)

end HodgeAtoms.CoherentConeMap
