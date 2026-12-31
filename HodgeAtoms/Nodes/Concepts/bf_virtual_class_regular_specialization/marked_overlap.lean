module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.to_double
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.finish_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.chart_points
public section

open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HomologicalComplex

open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

open scoped AlgebraicGeometry TensorProduct Classical

open HodgeAtoms.doubleExtRees

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_markedOverlap
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ P.zero.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ P.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre P.differential).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor))))
    {Y' Y : StackOver (Spec (.of K))} {i : StackOver.Hom Y' Y}
    {D : StackDeformationSpace i} {t : StackOver.Hom B Y}
    (W V : SpecializationFrame D t p.left hB.1 M₁)
    (hw : IsConormalFrame hX.1 hB.1 E.presentation P.differential
      (P.iso.hom ≫ E.morphism) M₁ b₁ W.W W.w W.s)
    (hv : IsConormalFrame hX.1 hB.1 E.presentation P.differential
      (P.iso.hom ≫ E.morphism) M₁ b₁ V.W V.w V.s)
    (hj : IsClosedImmersion (StackOver.twoFibreProductFst t i).left)
    {N : StackInGroupoids.{0}} (π : StackInGroupoids.Hom N X.X)
    (Z : ClosedSubstack N) (m : ∀ y, M₁.carrier.val.obj (op ((map π).obj y)))
    (s : N.toSchPseudofunctor.CoGrothendieck → D.total.X.toSchPseudofunctor.CoGrothendieck)
    (θ : ∀ y, (map D.projection.left).obj (s y) ⟶ (map t.left).obj ((map p.left).obj ((map π).obj y)))
    (d : ℕ) (A : MarkedSpecializationChart δ π Z m s θ d W)
    (A' : MarkedSpecializationChart δ π Z m s θ d V)
    :
    let Q := fun T : DoubleDeformationChart K N d => CommRingCat.of (doubleExtRees T.I T.J)
    let T := fun D : DoubleDeformationChart K N d =>
      Spec (.of (Q D ⧸ Ideal.span {u D.I D.J, v D.I D.J}))
    let l : ∀ D, T D ⟶ Spec (Q D) := fun D =>
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {u D.I D.J, v D.I D.J} : Ideal (Q D))))
    let obj := fun D : DoubleDeformationChart K N d => fun {S : Scheme.{0}} (a : S ⟶ D.U) =>
      (D.τ.app ⟨op S⟩).toFunctor.obj (show ULift.{1} (Discrete (S ⟶ D.U)) from ⟨⟨a⟩⟩)
    let D₁ := A.toDouble
    let D₂ := A'.toDouble
    ∀ (L : Type) [Field L] (a : Spec (.of L) ⟶ T D₁) (b : Spec (.of L) ⟶ D₂.V),
      Nonempty (obj D₁ (a ≫ D₁.t ≫ D₁.q) ≅ obj D₂ (b ≫ D₂.q)) →
      ∃ (F : Type) (_ : Field F) (r : Spec (.of F) ⟶ Spec (.of L))
        (c : Spec (.of F) ⟶ T D₂), c ≫ D₂.t = r ≫ b ∧
        ∀ b' : Spec (.of L) ⟶ T D₂, b' ≫ D₂.t = b →
      ∃ (P : CommRingCat.{0}) (_ : IsDomain P) (p : Spec P ⟶ Spec (.of K)) (_ : LocallyOfFiniteType p)
        (f : Q D₁ ⟶ P) (g : Q D₂ ⟶ P),
        Smooth (Spec.map f) ∧ Smooth (Spec.map g) ∧ f (u D₁.I D₁.J) = g (u D₂.I D₂.J) ∧
        f (v D₁.I D₁.J) = g (v D₂.I D₂.J) ∧
        ∃ c : Spec (.of F) ⟶ Spec P,
          c ≫ Spec.map f = r ≫ a ≫ l D₁ ∧ c ≫ Spec.map g = r ≫ b' ≫ l D₂ := by
  intro Q T l obj D₁ D₂ L _ a b e
  let : CommRing W.A.AssociatedGraded := inferInstanceAs (CommRing W.A.AssociatedGraded)
  let : Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) W.A.AssociatedGraded := inferInstanceAs (Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) W.A.AssociatedGraded)
  let : Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.A.AssociatedGraded := inferInstanceAs (Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.A.AssociatedGraded)
  let : CommRing W.G.AssociatedGraded := inferInstanceAs (CommRing W.G.AssociatedGraded)
  let : Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) W.G.AssociatedGraded := inferInstanceAs (Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) W.G.AssociatedGraded)
  let : Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.G.AssociatedGraded := inferInstanceAs (Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.G.AssociatedGraded)
  let o := obj D₁ (a ≫ D₁.t ≫ D₁.q)
  let z : N.toSchPseudofunctor.CoGrothendieck := ⟨Spec (.of L), o⟩
  obtain ⟨f,hf⟩ := exists_schemePointObject_arrow_of_iso A.τ o (a ≫ D₁.t ≫ D₁.q) ⟨Iso.refl _⟩
  obtain ⟨g,hg⟩ := exists_schemePointObject_arrow_of_iso A'.τ o (b ≫ D₂.q) e
  have hfa : f.base = (a ≫ D₁.t) ≫ A.q := hf.trans (Category.assoc _ _ _).symm
  have hz := (A.cut z f (a ≫ D₁.t) hfa).mpr (by
    let τ : SpecializationFrame.tensorRing W.A W.G ⟶
        CommRingCat.of (doubleExtRees W.A W.G ⧸ Ideal.span {u W.A W.G,v W.A W.G}) :=
      CommRingCat.ofHom (tensorToQuot W.A W.G).toRingHom
    exact ⟨a ≫ Spec.map τ, Category.assoc a (Spec.map τ) A.ι⟩)
  obtain ⟨b₂,hb₂⟩ := (A'.cut z g b hg).mp hz
  have := A'.closed
  refine regularSpecialization_finishLift (K := K) W.A W.G V.A V.G a b b₂ A'.ι hb₂ ?_
  refine regularSpecialization_markedLift hX hB p E M₁ M₀ δ P b₀ b₁ hb W V hw hv hj
    π Z m s θ d A A' z f g (Iso.refl (Spec (.of L))) a b₂ ?_ ?_
  · rw [Iso.refl_hom,Category.id_comp]
    exact hfa
  · rw [Iso.refl_hom,Category.id_comp,hb₂]
    exact hg
end HodgeAtoms.Stack
