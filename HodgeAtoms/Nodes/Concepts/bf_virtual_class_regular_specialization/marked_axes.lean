module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.double_atlas
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees
/-- Cartesian markings of a single double deformation chart. -/
abbrev HasMarkedAxes {K : Type} [Field K]
    {C N : StackOver (Spec (.of K))} (embed : StackOver.Hom C N)
    (A₀ : ClosedSubstack C.X) (B₀ : ClosedSubstack N.X)
    {d : ℕ} (J : DoubleDeformationChart K N.X d) : Prop :=
  letI : CommRing J.I.AssociatedGraded := inferInstanceAs (CommRing J.I.AssociatedGraded)
  letI : Algebra J.R J.I.AssociatedGraded := inferInstanceAs (Algebra J.R J.I.AssociatedGraded)
  letI : CommRing J.J.AssociatedGraded := inferInstanceAs (CommRing J.J.AssociatedGraded)
  letI : Algebra J.R J.J.AssociatedGraded := inferInstanceAs (Algebra J.R J.J.AssociatedGraded)
  let D := Spec (.of (J.I.map (algebraMap J.R J.J.AssociatedGraded)).AssociatedGraded)
  let E := Spec (.of (J.J.map (algebraMap J.R J.I.AssociatedGraded)).AssociatedGraded)
  let T := Spec (.of (doubleExtRees J.I J.J ⧸ Ideal.span {u J.I J.J,v J.I J.J}))
  let l : D ⟶ T := Spec.map (CommRingCat.ofHom (toRightAssocGradedLift J.I J.J))
  let r : E ⟶ T := Spec.map (CommRingCat.ofHom (toLeftAssocGradedLift J.I J.J))
  (∃ f : StackInGroupoids.Hom (schemeStack D) A₀.toStack,
    IsTwoCartesian f (schemeStackMap (l ≫ J.t))
      ((A₀.inclusionOver C).left.vcomp embed.left) ((schemeStackMap J.q).vcomp J.τ)) ∧
  (∃ f : StackInGroupoids.Hom (schemeStack E) B₀.toStack,
    IsTwoCartesian f (schemeStackMap (r ≫ J.t))
      (B₀.inclusionOver N).left ((schemeStackMap J.q).vcomp J.τ))
end HodgeAtoms.Stack
