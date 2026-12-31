module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_frame_data
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_embedding
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_coordinates

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_test
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_triangle

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.native_test
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_criterion
import HodgeAtoms.Nodes.Concepts.dm_stack_derived_pullback_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.chosenRelativeConeChartQuotientPresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.cone_translation

public section

open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HomologicalComplex

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

open scoped AlgebraicGeometry TensorProduct

/-- The marked obstruction arrow retains its low-degree properties on a chart. -/
theorem regularSpecialization_chartHomology
    {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (E : RelativePerfectObstructionTheory p hX hS)
    (Q : GlobalTwoTermPresentation X hX (DerivedCategory.Q.obj E.resolution))
    (chart : RelativeConeEmbeddingChart p) :
    let EU := SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor))
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let D := dmStackDerivedPullback chart.toSource hX hU
    IsIso ((DerivedCategory.homologyFunctor EU 0).map (D.map (Q.iso.hom ≫ E.morphism))) ∧
    Epi ((DerivedCategory.homologyFunctor EU (-1)).map (D.map (Q.iso.hom ≫ E.morphism))) := by
  intro EU hU D
  obtain ⟨h₀, h₁⟩ := HodgeAtoms.dmStackDerivedPullback_homology_iso_epi chart.toSource hX hU E.morphism
    (by
      have : E.resolution.IsStrictlyLE 0 := E.boundedAbove
      have : E.resolution.IsLE 0 := inferInstance
      infer_instance)
    (relativeDmCotangent_isLE E.presentation hX hS) E.isoH0 E.epiHMinus1
  constructor
  · rw [D.map_comp, Functor.map_comp]
    infer_instance
  · have aux {C : Type 2} [Category.{1} C] {a b c : C} (f : a ⟶ b) (g : b ⟶ c)
        (hf : IsIso f) (hg : Epi g) : Epi (f ≫ g) := by infer_instance
    rw [D.map_comp, Functor.map_comp]
    exact aux _ _ (by infer_instance) h₁

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The stabilized affine chart presentation for a split frame of the marked obstruction theory. -/
theorem regularSpecialization_chartClosure
    {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (E : RelativePerfectObstructionTheory p hX hS)
    (N N₀ : StackFiniteLocallyFreeModule X) (g : N₀.carrier ⟶ N.carrier)
    (Q : GlobalTwoTermPresentation X hX (DerivedCategory.Q.obj E.resolution))
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale N₀) ≅ Q.zero.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale N) ≅ Q.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
          (stackFiniteLocallyFree_toEtaleMap g) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre Q.differential).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.toSchPseudofunctor))))
    (chart : RelativeConeEmbeddingChart p) [AlgebraicGeometry.IsClosedImmersion chart.i] [IsAffine chart.U] [IsAffine chart.P]
    {n : ℕ} (w : Fin n → Γ(chart.i.conormal.obj, ⊤)) (s : Fin n → N.carrier.val.obj (op chart.point))
    (hf : IsConormalFrame hX hS E.presentation Q.differential (Q.iso.hom ≫ E.morphism) N b₁ chart w s) :
      let split := fun (X : StackInGroupoids.{0}) (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (Y : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) =>
        let R := structureSheafCommRing X.toSchPseudofunctor
        ∃ (k : ℕ)
          (ι : Fin k → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y.over Z))
          (π : Fin k → (Y.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z))),
          ∑ i, π i ≫ ι i = 𝟙 _
    split X (normalSheafChartEtaleObject chart).object Q.zero →
    ∃ Ω : QuasicoherentSheaf chart.U, Scheme.Modules.isFiniteLocallyFree chart.U Ω.obj ∧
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
  intro split hs
  obtain ⟨m, ι, π, he⟩ := hs
  let C := chosenRelativeConeChartQuotientPresentation hS hS.nonempty_smoothAtlas.some chart
  let d : chart.i.conormal ⟶ C.tangentDual := ObjectProperty.homMk C.differential
  have hh := regularSpecialization_chartHomology hX hS E Q chart
  refine ⟨C.tangentDual, isFiniteLocallyFree_of_isChartCotangentDifferential hS C.smoothAtlas
    chart _ _ C.cotangentModel, ?_⟩
  exact regularSpecialization_nativeTest hX hS E.presentation chart C.smoothAtlas C.tangentDual d
    C.cotangentModel g Q.differential (Q.iso.hom ≫ E.morphism) hh.1 hh.2 Q.neg_locallyFree
    Q.zero_locallyFree b₁ b₀ hb ι π he w s hf

end HodgeAtoms.Stack
