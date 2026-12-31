module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.field_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_chart
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.field_coordinates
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
/-- The marked chart evaluations persist under a common field extension,
giving a smooth overlap realizing both prescribed points. -/
theorem regularSpecialization_markedLift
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
    (z : N.toSchPseudofunctor.CoGrothendieck)
    (f : z ⟶ schemePointObject A.τ) (g : z ⟶ schemePointObject A'.τ)
    {F : Type} [Field F] (e : z.base ≅ Spec (.of F))
    (a : Spec (.of F) ⟶ Spec (.of (doubleExtRees W.A W.G ⧸ Ideal.span {u W.A W.G,v W.A W.G})))
    :
    letI : CommRing W.A.AssociatedGraded := inferInstanceAs (CommRing W.A.AssociatedGraded)
    letI : CommRing V.A.AssociatedGraded := inferInstanceAs (CommRing V.A.AssociatedGraded)
    letI : Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) W.A.AssociatedGraded := inferInstanceAs (Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) W.A.AssociatedGraded)
    letI : Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.A.AssociatedGraded := inferInstanceAs (Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.A.AssociatedGraded)
    letI : CommRing W.G.AssociatedGraded := inferInstanceAs (CommRing W.G.AssociatedGraded)
    letI : CommRing V.G.AssociatedGraded := inferInstanceAs (CommRing V.G.AssociatedGraded)
    letI : Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) W.G.AssociatedGraded := inferInstanceAs (Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) W.G.AssociatedGraded)
    letI : Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.G.AssociatedGraded := inferInstanceAs (Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.G.AssociatedGraded)
    ∀ (b₂ : Spec (.of F) ⟶ Spec (.of (V.A.AssociatedGraded ⊗[MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)]
      V.G.AssociatedGraded))),
    let τ : SpecializationFrame.tensorRing W.A W.G ⟶
        CommRingCat.of (doubleExtRees W.A W.G ⧸ Ideal.span {u W.A W.G,v W.A W.G}) :=
      CommRingCat.ofHom (tensorToQuot W.A W.G).toRingHom
    f.base = e.hom ≫ (a ≫ Spec.map τ ≫ A.ι) ≫ A.q →
    g.base = e.hom ≫ (b₂ ≫ A'.ι) ≫ A'.q →
    ∃ (Q : CommRingCat.{0}) (_ : IsDomain Q) (q : Spec Q ⟶ Spec (.of K)) (_ : LocallyOfFiniteType q)
      (j : CommRingCat.of (doubleExtRees W.A W.G) ⟶ Q) (j' : CommRingCat.of (doubleExtRees V.A V.G) ⟶ Q),
      Smooth (Spec.map j) ∧ Smooth (Spec.map j') ∧ j (u W.A W.G) = j' (u V.A V.G) ∧
      j (v W.A W.G) = j' (v V.A V.G) ∧
      ∃ (L : Type) (_ : Field L) (r : Spec (.of L) ⟶ Spec (.of F))
        (ρ : (doubleExtRees W.A W.G ⧸ Ideal.span {u W.A W.G,v W.A W.G}) →+* L)
        (z₂ : (V.A.AssociatedGraded ⊗[MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)] V.G.AssociatedGraded) →+* L),
        Spec.map (CommRingCat.ofHom ρ) = r ≫ a ∧ Spec.map (CommRingCat.ofHom z₂) = r ≫ b₂ ∧
        ∃ (w : Q →+* L) (s : (doubleExtRees V.A V.G ⧸ Ideal.span {u V.A V.G,v V.A V.G}) →+* L),
          w.comp j.hom = ρ.comp (Ideal.Quotient.mk _) ∧
          s.comp (Ideal.Quotient.mk _) = w.comp j'.hom ∧
          s.comp (tensorToQuot V.A V.G).toRingHom = z₂ := by
  let : CommRing W.A.AssociatedGraded := inferInstanceAs (CommRing W.A.AssociatedGraded)
  let : CommRing V.A.AssociatedGraded := inferInstanceAs (CommRing V.A.AssociatedGraded)
  let : Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) W.A.AssociatedGraded := inferInstanceAs (Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) W.A.AssociatedGraded)
  let : Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.A.AssociatedGraded := inferInstanceAs (Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.A.AssociatedGraded)
  let : CommRing W.G.AssociatedGraded := inferInstanceAs (CommRing W.G.AssociatedGraded)
  let : CommRing V.G.AssociatedGraded := inferInstanceAs (CommRing V.G.AssociatedGraded)
  let : Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) W.G.AssociatedGraded := inferInstanceAs (Algebra (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) W.G.AssociatedGraded)
  let : Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.G.AssociatedGraded := inferInstanceAs (Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.G.AssociatedGraded)
  intro b₂ τ hf hg
  let := A.alg
  have := A.finite
  have := A.domain
  let k := Spec.map (CommRingCat.ofHom
    ((algebraMap (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)) (doubleExtRees W.A W.G)).comp
      (algebraMap K (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)))))
  have : LocallyOfFiniteType k := (regularSpecialization_reesWitness K W.A W.G).choose
  refine regularSpecialization_fieldLift hX hB p E M₁ M₀ δ P b₀ b₁ hb W V hw hv hj k π z
    ((map π).map f ≫ A.a) ((map π).map g ≫ A'.a) ⟨e⟩ a b₂ ?_
  intro L _ w _ hw' l
  refine (regularSpecialization_fieldCoordinates hw'.some (l.base ≫ e.hom) a b₂).elim fun ν h₁ =>
    h₁.elim fun r h₂ => h₂.elim fun ρ h₃ => h₃.elim fun σ eqs => ?_
  have hr := eqs.1
  have hρ := eqs.2.1
  have hσ := eqs.2.2
  have : IsAffine ((map π).obj w).base := inferInstanceAs (IsAffine w.base)
  have he := A.eval w (l ≫ f) ν (τ ≫ CommRingCat.ofHom ρ) (by
    change l.base ≫ f.base = _
    rw [hf,Spec.map_comp,hρ, ← Category.assoc l.base e.hom, ← hr]
    simp only [Category.assoc]
    rfl)
  have he' := A'.eval w (l ≫ g) ν (CommRingCat.ofHom σ) (by
    change l.base ≫ g.base = _
    rw [hg,hσ, ← Category.assoc l.base e.hom, ← hr]
    simp only [Category.assoc]
    rfl)
  refine ⟨ν,r,ρ,σ,m w,s w,θ w,he.1,hρ,hσ,?_⟩
  rw [Functor.map_comp,Category.assoc] at he he'
  exact ⟨he.2,he'.2⟩
end HodgeAtoms.Stack
