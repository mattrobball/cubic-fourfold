module
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
import all HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

theorem schemeEtaleComparisonFunctor_id_obj_v (S : Scheme.{u}) :
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v =
      Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor := by
  -- strong transformations into a discrete pseudofunctor are determined by their components
  have hext : ∀ {F : SchPseudofunctor.{u}}
      (α β : F.StrongTrans (schemeStack S).toSchPseudofunctor),
      (∀ b, α.app b = β.app b) → α = β := by
    rintro F ⟨a₁, n₁, _, _, _⟩ ⟨a₂, n₂, _, _, _⟩ h
    obtain rfl : a₁ = a₂ := funext h
    obtain rfl : @n₁ = @n₂ := by
      funext b c v
      apply Iso.ext
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _
    rfl
  refine hext _ _ fun b => ?_
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext (fun x => rfl) fun x y φ => ?_
  exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _

/-- The stored chart scheme of a comparison-functor object is the underlying scheme. -/
theorem schemeEtaleComparisonFunctor_obj_U (S : Scheme.{u}) (T : S.Etale) :
    ((schemeEtaleComparisonFunctor S).obj T).U = T.left := by
  rfl

/-- The algebraic space of a comparison-functor object is the functor of points of its scheme. -/
theorem schemeEtaleComparisonFunctor_obj_V (S : Scheme.{u}) (T : S.Etale) :
    ((schemeEtaleComparisonFunctor S).obj T).object.V = AlgSpace.ofScheme.obj T.left := by
  rfl

/-- A comparison-functor arrow is the algebraic-space map of the underlying scheme arrow. -/
theorem schemeEtaleComparisonFunctor_map_φ (S : Scheme.{u}) {T T' : S.Etale} (k : T ⟶ T') :
    EtaleSiteHom.φ
        ((inducedFunctor (fun A : SchemeChartEtaleObjectData
            (schemeStack S).toSchPseudofunctor => A.object)).map
          ((schemeEtaleComparisonFunctor S).map k)) =
      AlgSpace.ofScheme.map k.left := by
  rfl

/-- The chart map of a comparison-functor object sends a point `x : Z → T` to `x ≫ (T → S)`. -/
theorem schemeEtaleComparisonFunctor_obj_v_app_obj (S : Scheme.{u}) (T : S.Etale)
    (Z : Scheme.{u}ᵒᵖ) (x : ((schemeEtaleComparisonFunctor S).obj T).object.V.obj.obj Z) :
    (((schemeEtaleComparisonFunctor S).obj T).object.v.app ⟨Z⟩).toFunctor.obj
        (ULift.up (Discrete.mk x)) =
      ULift.up (Discrete.mk ((show Z.unop ⟶ T.left from x) ≫ T.hom)) := by
  rfl

end HodgeAtoms.Stack
