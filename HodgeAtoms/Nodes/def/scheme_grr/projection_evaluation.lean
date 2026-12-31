module

public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectTwist
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Stacks Stacks.Chow
open Stacks.AlgebraicGeometry (projectiveSpaceOver)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open Stacks.Cohomology.PerfectComplexes (IsPerfect)
open scoped TensorProduct
open Stacks.AlgebraicGeometry (derivedPushforwardModules)
universe u
attribute [local instance 10000] HasDerivedCategory.standard

namespace HodgeAtoms.SchemeGRR

theorem projectionEvaluation {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (F : D ≌ D) (K G Z : D)
    (ek : F.functor.obj K ≅ Z) (eg : F.functor.obj G ≅ L.obj (R.obj Z))
    (e : R.obj (L.obj (R.obj Z)) ≅ R.obj Z)
    (hop : ∀ f g : R.obj Z ⟶ R.obj Z, g ≫ f = 𝟙 _ → IsIso f) :
    ∃ a : G ⟶ K, IsIso (R.map (F.functor.map a)) := by
  have h := hop (e.inv ≫ R.map (adj.counit.app Z)) (adj.unit.app _ ≫ e.hom)
    (by simp [adj.right_triangle_components])
  have hh : IsIso (R.map (adj.counit.app Z)) := by
    have h' : IsIso (e.hom ≫ (e.inv ≫ R.map (adj.counit.app Z))) := by infer_instance
    simpa using h'
  refine ⟨F.functor.preimage (eg.hom ≫ adj.counit.app Z ≫ ek.inv), ?_⟩
  rw [Functor.map_preimage, Functor.map_comp, Functor.map_comp]
  infer_instance

end HodgeAtoms.SchemeGRR
