module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_chart
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.common_zero
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees
set_option backward.isDefEq.respectTransparency false in
/-- The common zero of the double deformation maps into the tensor chart. -/
noncomputable abbrev MarkedSpecializationChart.toDouble {K : Type} [Field K]
    {Y' Y B : StackOver (Spec (.of K))} {i : StackOver.Hom Y' Y}
    {D : StackDeformationSpace i} {t : StackOver.Hom B Y}
    {X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X B.X}
    {hB : IsAlgebraicStack B.X} {M M₀ : StackFiniteLocallyFreeModule X}
    {δ : M₀.carrier ⟶ M.carrier} {N : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom N X} {Z : ClosedSubstack N}
    {m : ∀ y, M.carrier.val.obj (op ((map π).obj y))}
    {s : N.toSchPseudofunctor.CoGrothendieck → D.total.X.toSchPseudofunctor.CoGrothendieck}
    {θ : ∀ y, (map D.projection.left).obj (s y) ⟶ (map t.left).obj ((map p).obj ((map π).obj y))}
    {d : ℕ} {W : SpecializationFrame D t p hB M}
    (A : MarkedSpecializationChart δ π Z m s θ d W) : DoubleDeformationChart K N d :=
  letI : CommRing W.A.AssociatedGraded := inferInstanceAs (CommRing W.A.AssociatedGraded)
  letI : Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) W.A.AssociatedGraded :=
    inferInstanceAs (Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) W.A.AssociatedGraded)
  letI : CommRing W.G.AssociatedGraded := inferInstanceAs (CommRing W.G.AssociatedGraded)
  letI : Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) W.G.AssociatedGraded :=
    inferInstanceAs (Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) W.G.AssociatedGraded)
  letI := A.closed
  letI := (regularSpecialization_commonZero W.A W.G).2.1
  ⟨.of (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)), A.domain, A.alg, A.finite, W.A, W.G,
    A.U, A.compact, A.V, A.τ, A.etale, A.q, A.smooth, A.integral, A.r, A.pure, A.dim,
    Spec.map (CommRingCat.ofHom (tensorToQuot W.A W.G).toRingHom) ≫ A.ι, inferInstance⟩
end HodgeAtoms.Stack
