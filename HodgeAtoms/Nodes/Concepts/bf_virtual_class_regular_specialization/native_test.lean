module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_frame_data
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_embedding
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_coordinates

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_test
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_triangle

public section

open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HomologicalComplex

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

open scoped AlgebraicGeometry TensorProduct

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The native chart differential gives a stabilized algebra testing the cone
equation with the prescribed sections. -/
theorem regularSpecialization_nativeTest {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) (chart : RelativeConeEmbeddingChart p)
    [IsClosedImmersion chart.i]
    [IsAffine chart.U] [IsAffine chart.P] (atlas : SmoothAtlas S.toSchPseudofunctor)
    (Ω : QuasicoherentSheaf chart.U)
    (diff : chart.i.conormal ⟶ Ω) (hd : IsChartCotangentDifferential hS atlas chart Ω.obj diff.hom)
    {N₀ N : StackFiniteLocallyFreeModule X} (g : N₀.carrier ⟶ N.carrier) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let OU := ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)
    let EU := SheafOfModules.{1} OU
    let hU : IsDeligneMumford (schemeStack chart.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let L := A.cotangentObject hX hS
    let RU := structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor
    let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism chart.toSource hX hU
    let D : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)) ⥤ DerivedCategory.{1} EU :=
      dmStackDerivedPullback chart.toSource hX hU
    let Z := (normalSheafChartEtaleObject chart).object
    let B := SheafOfModules.restrictScalars (structureSheafComparison X).hom
        ∀ {Y Y₀ : SheafOfModules.{1} (ringCatSheaf R)} (r₀ : Y ⟶ Y₀)
          (ψ : DerivedCategory.Q.obj (double r₀ Stacks.ComplexShape.upIntRelNegOneZero) ⟶ L)
          (_ : IsIso ((DerivedCategory.homologyFunctor EU 0).map (D.map ψ)))
          (_ : Epi ((DerivedCategory.homologyFunctor EU (-1)).map (D.map ψ)))
          (_ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) Y)
          (_ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) Y₀)
          (b : B.obj (stackFiniteLocallyFree_toEtale N) ≅ Y.dual)
          (b₀ : B.obj (stackFiniteLocallyFree_toEtale N₀) ≅ Y₀.dual)
          (_ : B.map (stackFiniteLocallyFree_toEtaleMap g) ≫ b.hom =
            b₀.hom ≫ (MonoidalClosed.pre r₀).app (SheafOfModules.unit (ringCatSheaf R)))
          {m : ℕ}
          (ι₀ : Fin m → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y₀.over Z))
          (π₀ : Fin m → (Y₀.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z)))
          (_ : ∑ i, π₀ i ≫ ι₀ i = 𝟙 _)
          {n : ℕ} (w : Fin n → Γ(chart.i.conormal.obj, ⊤))
          (s : Fin n → N.carrier.val.obj (op chart.point)),
          IsConormalFrame hX hS A r₀ ψ N b chart w s →
    ∃ (A₁ B₁ : chart.U.Modules),
      Module.Finite Γ(chart.U, ⊤) Γ(A₁, ⊤) ∧ Module.Projective Γ(chart.U, ⊤) Γ(A₁, ⊤) ∧
      Module.Finite Γ(chart.U, ⊤) Γ(B₁, ⊤) ∧ Module.Projective Γ(chart.U, ⊤) Γ(B₁, ⊤) ∧
    let A := Γ(A₁, ⊤)
    let B := Γ(B₁, ⊤)
    ∃ (l : N.carrier.val.obj (op chart.point) ≃ₗ[Γ(chart.U, ⊤)] Module.Dual Γ(chart.U, ⊤) A)
      (δ : A →ₗ[Γ(chart.U, ⊤)] B) (u : A →ₗ[Γ(chart.U, ⊤)] Γ(chart.i.conormal.obj, ⊤))
      (x₀ : Fin n → A),
      (∀ x, ∑ i, l (s i) x • x₀ i = x) ∧ (∀ i, w i = u (x₀ i)) ∧
    let P := Γ(chart.P, ⊤)
    let I := chart.i.ker.ideal ⟨⊤, isAffineOpen_top chart.P⟩
    let R := P ⧸ I
    let D := Γ(Ω.obj, ⊤)
    ∃ k : R ≃+* Γ(chart.U, ⊤), (∀ r, k (Ideal.Quotient.mk I r) = chart.i.appTop r) ∧
      letI := Module.compHom A k.toRingHom
      letI := Module.compHom B k.toRingHom
      letI := Module.compHom D k.toRingHom
      ∃ (δ' : A →ₗ[R] B) (u' : A →ₗ[R] I.Cotangent) (e : I.Cotangent ≃+ Γ(chart.i.conormal.obj, ⊤)),
        (∀ x, δ' x = δ x) ∧ (∀ x, e (u' x) = u x) ∧
        ∃ (σ : D →ₗ[R] B × I.Cotangent)
          (F : SymmetricAlgebra R (A × D) →ₐ[R] (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded)),
          Function.Surjective F ∧
          (∀ x, F (SymmetricAlgebra.ι R (A × D) x) =
            SymmetricAlgebra.ι R B ((δ'.prod u').coprod σ x).1 ⊗ₜ[R] (1 : I.AssociatedGraded) +
            (1 : SymmetricAlgebra R B) ⊗ₜ[R] Ideal.AssociatedGraded.ofCotangent I
              ((δ'.prod u').coprod σ x).2) ∧
          (∃ (j₀ : N₀.carrier.val.obj (op chart.point) ≃ₗ[Γ(chart.U, ⊤)] Module.Dual Γ(chart.U, ⊤) B)
            (a₁ : SmoothAtlas S.toSchPseudofunctor) (d₁ : chart.i.conormal.obj ⟶ Ω.obj)
            (g₁ : B × I.Cotangent →ₗ[R] D),
            IsChartCotangentDifferential hS a₁ chart Ω.obj d₁ ∧
            (∀ x : I, e (I.toCotangent x) =
              Scheme.Modules.Hom.app chart.i.conormalObjIsoPullbackKer.inv ⊤
                (chart.i.pullbackSections chart.i.ker.sheaf ⊤ (chart.i.ker.sectionMk x.val
                  ((Scheme.IdealSheafData.sections_eq_ideal chart.i.ker ⟨⊤, isAffineOpen_top chart.P⟩).ge x.property)))) ∧
            Function.Surjective ((δ'.prod u').coprod σ) ∧
            (∀ t x, l (g.val.app (op chart.point) t) x = j₀ t (δ' x)) ∧
            (∀ x, g₁ (δ' x, u' x) = 0) ∧ g₁.comp σ = LinearMap.id ∧
            ∀ y, g₁ (0, y) = -Scheme.Modules.Hom.app d₁ ⊤ (e y)) ∧
          ∀ {x : X.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ chart.point) [IsAffine x.base],
            letI := (φ.base.appTop.hom.comp k.toRingHom).toAlgebra
            ∃ E : N.carrier.val.obj (op x) ≃+ (A →ₗ[R] Γ(x.base, ⊤)),
              (∀ (m : N.carrier.val.obj (op chart.point)) (r : Γ(x.base, ⊤)) y,
                E (r • (show N.carrier.val.obj (op x) from N.carrier.val.map φ.op m)) y =
                  r * φ.base.appTop (l m y)) ∧
              ∀ (m : N.carrier.val.obj (op x)) (q : D →ₗ[R] Γ(x.base, ⊤)),
                ConePointEquationAt chart w g s φ m ↔
                ∃ h : (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded) →ₐ[R] Γ(x.base, ⊤),
                  h.comp F = SymmetricAlgebra.lift ((-E m).coprod q) := by
  refine fun {Y Y₀} r₀ ψ hzero hneg hY hY₀ b b₀ hg {m} ι₀ π₀ h₀ {n} w s hframe => ?_
  let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
  let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
  let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS atlas
  let U := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toSource.vcomp p) hU hS atlas
  have tri := regularSpecialization_markedTriangle chart hS atlas Ω diff hd
  refine tri.elim fun r h => h.elim fun smooth h => h.elim fun closed h => ?_
  exact regularSpecialization_chartTest hX hS A chart P U atlas chart.i.conormal.property
    Ω diff.hom hd chart.i.conormalObjIsoPullbackKer diff.hom chart.i.conormal.property Ω.property
    (LinearEquiv.refl _ _) (LinearEquiv.refl _ _) (fun _ => rfl) (fun _ => rfl)
    g r smooth closed h.1 h.2.1 h.2.2 r₀ ψ hzero hneg hY hY₀ b b₀ hg ι₀ π₀ h₀ w s hframe

end HodgeAtoms.Stack
