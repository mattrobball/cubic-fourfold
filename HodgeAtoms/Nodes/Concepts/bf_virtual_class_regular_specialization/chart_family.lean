module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_overlap
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cover_atlas
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.finite_charts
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

theorem regularSpecialization_chartFamily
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
    (hj : IsClosedImmersion (StackOver.twoFibreProductFst t i).left)
    (N : StackOver (Spec (.of K))) (hN : IsSeparatedDMFiniteType N)
    (π : StackInGroupoids.Hom N.X X.X)
    (Z : ClosedSubstack N.X) (m : ∀ y, M₁.carrier.val.obj (op ((map π).obj y)))
    (s : N.X.toSchPseudofunctor.CoGrothendieck → D.total.X.toSchPseudofunctor.CoGrothendieck)
    (d : ℕ) (axes : DoubleDeformationChart K N.X d → Prop)
    (charts : ∃ θ : ∀ y, (map D.projection.left).obj (s y) ⟶ (map t.left).obj ((map p.left).obj ((map π).obj y)),
      ∀ z : StackPoints N.X,
        ∃ (W : SpecializationFrame D t p.left hB.1 M₁)
          (A : MarkedSpecializationChart δ π Z m s θ d W),
          IsConormalFrame hX.1 hB.1 E.presentation P.differential (P.iso.hom ≫ E.morphism)
            M₁ b₁ W.W W.w W.s ∧ z ∈ Set.range (StackPoints.ofScheme A.τ) ∧ axes A.toDouble) :
    ∃ (n : ℕ) (A : Fin n → DoubleDeformationChart K N.X d),
      (∀ z : StackPoints N.X, ∃ (j : Fin n) (x : (A j).U), StackPoints.ofScheme (A j).τ x = z) ∧
      (∀ j, axes (A j)) ∧
      let M := Fin n
      let U := fun m => (A m).U
      let V := fun m => (A m).V
      let τ := fun m => (A m).τ
      let q := fun m => (A m).q
      let B := fun m => CommRingCat.of (doubleExtRees (A m).I (A m).J)
      let u : ∀ m, B m := fun m => doubleExtRees.u (A m).I (A m).J
      let v : ∀ m, B m := fun m => doubleExtRees.v (A m).I (A m).J
      let T := fun m => Spec (.of (B m ⧸ Ideal.span {u m, v m}))
      let l : ∀ m, T m ⟶ Spec (B m) := fun m =>
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {u m, v m})))
      let t : ∀ m, T m ⟶ V m := fun m => (A m).t
      let obj := fun m {S : Scheme.{0}} (a : S ⟶ U m) =>
        ((τ m).app (.mk (op S))).toFunctor.obj (show ULift.{1} (Discrete (S ⟶ U m)) from ⟨⟨a⟩⟩)
      ∃ Z : StackPoints N.X → Prop,
        (∀ m (x : V m), x ∈ Set.range (t m) ↔ Z (StackPoints.ofScheme (τ m) (q m x))) ∧
      (∀ (L : Type) [Field L] (m n : M) (a : Spec (.of L) ⟶ T m) (b : Spec (.of L) ⟶ T n),
        Nonempty (obj m (a ≫ t m ≫ q m) ≅ obj n (b ≫ t n ≫ q n)) →
        ∃ (P : CommRingCat.{0}) (_ : IsDomain P) (p : Spec P ⟶ Spec (.of K)) (_ : LocallyOfFiniteType p)
          (f : B m ⟶ P) (g : B n ⟶ P),
          Smooth (Spec.map f) ∧ Smooth (Spec.map g) ∧ f (u m) = g (u n) ∧ f (v m) = g (v n) ∧
          ∃ (L' : Type) (_ : Field L') (r : Spec (.of L') ⟶ Spec (.of L)) (c : Spec (.of L') ⟶ Spec P),
            c ≫ Spec.map f = r ≫ a ≫ l m ∧ c ≫ Spec.map g = r ≫ b ≫ l n) := by
  obtain ⟨θ, pts⟩ := charts
  choose frame A ha using pts
  let J := fun z => (A z).toDouble
  obtain ⟨n,f,cover⟩ := regularSpecialization_finiteCharts N hN
    (fun z => (A z).U) (fun z => (A z).τ) (fun z => (A z).etale)
    (fun z => ⟨z,(ha z).2.1⟩)
  refine ⟨n,fun l => J (f l),cover,fun l => (ha (f l)).2.2,?_⟩
  refine regularSpecialization_coverAtlas (fun l : Fin n => J (f l)) ?_
  intro R _ l r
  exact regularSpecialization_markedOverlap hX hB p E M₁ M₀ δ P b₀ b₁ hb
    (frame (f l)) (frame (f r)) (ha (f l)).1 (ha (f r)).1 hj π Z
    m s θ d (A (f l)) (A (f r)) R
end HodgeAtoms.Stack
