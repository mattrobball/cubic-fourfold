module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The map of the identity smooth atlas of a scheme is a fiberwise equivalence:
it is the identity strong transformation. -/
theorem schemeStackSmoothAtlas_map_isFiberwiseEquiv (U : Scheme.{u}) :
    StackInGroupoids.Hom.IsFiberwiseEquiv (schemeStackSmoothAtlas U).map := by
  unfold schemeStackSmoothAtlas
  exact StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack U)

/-- The identity smooth atlas of a scheme stack is the smooth atlas with atlas scheme the
scheme itself and identity atlas map. -/
theorem schemeStackSmoothAtlas_spec (S : Scheme.{u}) :
    ∃ (A : SmoothAtlas (schemeStack S).toSchPseudofunctor),
      A.U = S ∧
        HEq A.map
          (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) ∧
        A = schemeStackSmoothAtlas S := by
  let A : SmoothAtlas (schemeStack S).toSchPseudofunctor :=
    { U := S
      map := Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
      isSmooth := isRepresentableWith_of_fiberwiseEquiv_holdsViaSome
        (P := @AlgebraicGeometry.Smooth)
        (fun _ => inferInstance)
        (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
        (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack S))
      isSurjective := isRepresentableWith_of_fiberwiseEquiv_holdsViaSome
        (P := @AlgebraicGeometry.Surjective)
        (fun _ => inferInstance)
        (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
        (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack S)) }
  refine ⟨A, rfl, ?_, ?_⟩
  · rfl
  · rfl

/-- A smooth atlas of the scheme stack of a scheme `U`, with atlas scheme `U` and atlas map
heterogeneously equal to the identity, is the identity smooth atlas. -/
theorem schemeStackSmoothAtlas_eq (U : Scheme.{u})
    (A : SmoothAtlas (schemeStack U).toSchPseudofunctor)
    (hU : A.U = U)
    (hmap : HEq A.map
      (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor)) :
    A = schemeStackSmoothAtlas U := by
  cases A with
  | mk U0 map0 isSmooth isSurjective =>
    dsimp only at hU hmap
    cases hU
    have hmap' : map0 =
        Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor :=
      eq_of_heq hmap
    subst hmap'
    rfl

end HodgeAtoms.Stack
