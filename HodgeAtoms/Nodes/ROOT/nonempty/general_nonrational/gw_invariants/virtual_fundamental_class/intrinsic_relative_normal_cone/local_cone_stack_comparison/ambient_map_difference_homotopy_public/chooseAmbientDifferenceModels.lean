module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_map_difference_homotopy_public.existsChosenAmbientDifferenceModels
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

@[expose] public noncomputable section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack







/-- Choose the conormal differentials and the relative cotangent comparison maps using the
degree-zero models for the given smooth atlas. -/
def chooseAmbientDifferenceModels
    {B : Scheme.{0}} (S : StackOver B) (hS : IsAlgebraicStack S.X)
    (P P' U U' : Over B)
    (p : (schemeStack P.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (p' : (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp' : IsRepresentableWith (HoldsViaSome @Smooth) p')
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q₀ q₁ : P' ⟶ P)
    [IsClosedImmersion i.left] [IsClosedImmersion i'.left] [Smooth q₀.left] [Smooth q₁.left]
    (overS₀ :
      (show (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (schemeStackMap q₀.left).vcomp p) ≅ p')
    (overS₁ :
      (show (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (schemeStackMap q₁.left).vcomp p) ≅ p')
    (sq₀ : i' ≫ q₀ = h ≫ i) (sq₁ : i' ≫ q₁ = h ≫ i)
    (a : SmoothAtlas S.X.toSchPseudofunctor) :
    AmbientDifferenceModels p p' i.left i'.left h.left :=
  (existsChosenAmbientDifferenceModels S hS P P' U U' p p' hp hp' i i' h q₀ q₁ overS₀ overS₁ sq₀ sq₁ a).choose


end HodgeAtoms.Stack
