module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.coefficient_map_natural_for_blowup.v1
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace HodgeAtoms

/-- Transport of the rational Hodge rank-one condition along an isomorphism of
topological spaces: the rational classes in degree four whose complexifications lie
in the given complex subspace form the rational span of the cup square exactly on
one side iff they do on the other, when pullback sends the hyperplane class and the
complex subspace to the corresponding ones. Recovered from grok-1215-8n1i. -/
theorem analyticTransport_rankTransport : ∀ {S R : TopCat.{0}} (g : R ⟶ S) [IsIso g]
      (hS : S.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
      (hR : R.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
      (LS : Submodule ℂ ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) 4).obj (Opposite.op S)))
      (LR : Submodule ℂ ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) 4).obj (Opposite.op R)))
      (h2 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        g 2).hom hS = hR)
      (hL : Submodule.map (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
          (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g 4).hom LS = LR),
      ({α : ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
            (ModuleCat.of ℚ (ULift.{0} ℚ)) 4).obj (Opposite.op S)) |
        (rationalToComplexBettiCoefficients S).1.2.2 4 (α ⊗ₜ[ℚ] (1 : ℂ)) ∈ LS} =
        ↑(Submodule.span ℚ {(((HomologicalComplex.homologyFunctor (ModuleCat ℚ)
            (ComplexShape.up ℕ) 4).mapIso (singularCochainULiftIso ℚ S).1).inv
          (S.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 (by ring) hS hS))} :
          Submodule ℚ ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
            (ModuleCat.of ℚ (ULift.{0} ℚ)) 4).obj (Opposite.op S))) ↔
      {α : ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
            (ModuleCat.of ℚ (ULift.{0} ℚ)) 4).obj (Opposite.op R)) |
        (rationalToComplexBettiCoefficients R).1.2.2 4 (α ⊗ₜ[ℚ] (1 : ℂ)) ∈ LR} =
        ↑(Submodule.span ℚ {(((HomologicalComplex.homologyFunctor (ModuleCat ℚ)
            (ComplexShape.up ℕ) 4).mapIso (singularCochainULiftIso ℚ R).1).inv
          (R.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 (by ring) hR hR))} :
          Submodule ℚ ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
            (ModuleCat.of ℚ (ULift.{0} ℚ)) 4).obj (Opposite.op R)))) := by
    intro S R g hg hS hR LS LR h2 hL
    haveI : IsIso g := hg
    have hbij : Function.Bijective (TopCat.singularCohomologyMap
        (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ) (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g 4).hom :=
      CategoryTheory.ConcreteCategory.bijective_of_isIso _
    have hβ : ∀ α : ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) 4).obj (Opposite.op S)),
        (rationalToComplexBettiCoefficients R).1.2.2 4
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
              (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g 4).hom α ⊗ₜ[ℚ] (1 : ℂ)) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
            (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g 4).hom
            ((rationalToComplexBettiCoefficients S).1.2.2 4 (α ⊗ₜ[ℚ] (1 : ℂ))) := by
      intro α
      have h := (coefficient_map_natural_for_blowup g).2.1 4 (α ⊗ₜ[ℚ] (1 : ℂ))
      exact (congrArg _ (TensorProduct.map_tmul _ _ _ _)).trans h
    have hset : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
          (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g 4).hom ''
        {α | (rationalToComplexBettiCoefficients S).1.2.2 4 (α ⊗ₜ[ℚ] (1 : ℂ)) ∈ LS} =
        {α | (rationalToComplexBettiCoefficients R).1.2.2 4 (α ⊗ₜ[ℚ] (1 : ℂ)) ∈ LR} := by
      ext b
      constructor
      · rintro ⟨α, hα, rfl⟩
        show (rationalToComplexBettiCoefficients R).1.2.2 4
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
              (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g 4).hom α ⊗ₜ[ℚ] (1 : ℂ)) ∈ LR
        have hmem : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
              (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g 4).hom
            ((rationalToComplexBettiCoefficients S).1.2.2 4 (α ⊗ₜ[ℚ] (1 : ℂ))) ∈ LR := by
          rw [← hL]
          exact ⟨_, hα, rfl⟩
        exact (hβ α).symm ▸ hmem
      · intro hb
        obtain ⟨α, rfl⟩ := hbij.surjective b
        refine ⟨α, ?_, rfl⟩
        have hb' : (rationalToComplexBettiCoefficients R).1.2.2 4
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
              (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g 4).hom α ⊗ₜ[ℚ] (1 : ℂ)) ∈ LR := hb
        have hb2 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
              (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g 4).hom
            ((rationalToComplexBettiCoefficients S).1.2.2 4 (α ⊗ₜ[ℚ] (1 : ℂ))) ∈ LR :=
          (hβ α) ▸ hb'
        rw [← hL] at hb2
        have hb := hb2
        obtain ⟨w, hw, hw2⟩ := hb
        have hinj := (CategoryTheory.ConcreteCategory.bijective_of_isIso
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
            (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g 4)).injective
        have hww : (rationalToComplexBettiCoefficients S).1.2.2 4 (α ⊗ₜ[ℚ] (1 : ℂ)) = w :=
          hinj hw2.symm
        show (rationalToComplexBettiCoefficients S).1.2.2 4 (α ⊗ₜ[ℚ] (1 : ℂ)) ∈ LS
        rw [hww]
        exact hw
    have hgen : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
          (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g 4).hom
        ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
            (singularCochainULiftIso ℚ S).1).inv).hom
          (S.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 (by ring) hS hS)) =
        (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
            (singularCochainULiftIso ℚ R).1).inv).hom
          (R.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 (by ring) hR hR) := by
      have hcup : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
            g 4).hom (S.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 (by ring) hS hS) =
          R.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 (by ring) hR hR := by
        rw [← h2]
        exact (TopCat.singularCup_naturality g ℚ (λ_ _).inv (λ_ _).hom 2 2 4 (by ring) hS hS).symm
      obtain ⟨-, hnatQ⟩ := singularCochainULiftIso_naturality ℚ g
      apply (CategoryTheory.ConcreteCategory.bijective_of_isIso
        (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
          (singularCochainULiftIso ℚ R).1).hom)).injective
      have hnat' : (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
            (singularCochainULiftIso ℚ R).1).hom).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
              (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g 4).hom
            ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
              (singularCochainULiftIso ℚ S).1).inv).hom
              (S.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 (by ring) hS hS))) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
            g 4).hom (S.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 (by ring) hS hS) := by
        have h := congrArg (fun φr => φr.hom
          ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
            (singularCochainULiftIso ℚ S).1).inv).hom
            (S.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 (by ring) hS hS))) (hnatQ 4)
        simp only [CategoryTheory.ConcreteCategory.comp_apply] at h
        rw [CategoryTheory.Iso.inv_hom_id_apply] at h
        exact h
      rw [hnat', hcup, CategoryTheory.Iso.inv_hom_id_apply]
    have hspan : Submodule.map (TopCat.singularCohomologyMap
          (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ) (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g 4).hom
        (Submodule.span ℚ {(((HomologicalComplex.homologyFunctor (ModuleCat ℚ)
            (ComplexShape.up ℕ) 4).mapIso (singularCochainULiftIso ℚ S).1).inv
          (S.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 (by ring) hS hS))} :
          Submodule ℚ ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
            (ModuleCat.of ℚ (ULift.{0} ℚ)) 4).obj (Opposite.op S))) =
        (Submodule.span ℚ {(((HomologicalComplex.homologyFunctor (ModuleCat ℚ)
            (ComplexShape.up ℕ) 4).mapIso (singularCochainULiftIso ℚ R).1).inv
          (R.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 (by ring) hR hR))} :
          Submodule ℚ ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
            (ModuleCat.of ℚ (ULift.{0} ℚ)) 4).obj (Opposite.op R))) := by
      erw [Submodule.map_span, Set.image_singleton, hgen]
      try rfl
    have h1 : ∀ α : ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) 4).obj (Opposite.op S)),
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
            (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g 4).hom α ∈
          {α | (rationalToComplexBettiCoefficients R).1.2.2 4 (α ⊗ₜ[ℚ] (1 : ℂ)) ∈ LR} ↔
        α ∈ {α | (rationalToComplexBettiCoefficients S).1.2.2 4 (α ⊗ₜ[ℚ] (1 : ℂ)) ∈ LS} := by
      intro α
      constructor
      · intro hb
        have hb2 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
              (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g 4).hom α ∈
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
              (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g 4).hom ''
              {α | (rationalToComplexBettiCoefficients S).1.2.2 4 (α ⊗ₜ[ℚ] (1 : ℂ)) ∈ LS} := by
          rw [hset]
          exact hb
        obtain ⟨α', hα', hα'eq⟩ := hb2
        have hαα : α' = α := hbij.injective hα'eq
        rwa [hαα] at hα'
      · intro hα
        rw [← hset]
        exact ⟨α, hα, rfl⟩
    have h2s : ∀ α : ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) 4).obj (Opposite.op S)),
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
            (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g 4).hom α ∈
          ↑(Submodule.span ℚ {(((HomologicalComplex.homologyFunctor (ModuleCat ℚ)
            (ComplexShape.up ℕ) 4).mapIso (singularCochainULiftIso ℚ R).1).inv
          (R.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 (by ring) hR hR))} :
            Submodule ℚ ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
              (ModuleCat.of ℚ (ULift.{0} ℚ)) 4).obj (Opposite.op R))) ↔
        α ∈ ↑(Submodule.span ℚ {(((HomologicalComplex.homologyFunctor (ModuleCat ℚ)
            (ComplexShape.up ℕ) 4).mapIso (singularCochainULiftIso ℚ S).1).inv
          (S.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 (by ring) hS hS))} :
            Submodule ℚ ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
              (ModuleCat.of ℚ (ULift.{0} ℚ)) 4).obj (Opposite.op S))) := by
      intro α
      rw [← hspan]
      constructor
      · intro hb
        obtain ⟨α', hα', hα'eq⟩ := hb
        have hαα : α' = α := hbij.injective hα'eq
        rwa [hαα] at hα'
      · intro hα
        exact ⟨α, hα, rfl⟩
    constructor
    · intro hSeq
      ext b
      obtain ⟨α, rfl⟩ := hbij.surjective b
      have hmid : α ∈ {α | (rationalToComplexBettiCoefficients S).1.2.2 4 (α ⊗ₜ[ℚ] (1 : ℂ)) ∈ LS} ↔
          α ∈ ↑(Submodule.span ℚ {(((HomologicalComplex.homologyFunctor (ModuleCat ℚ)
              (ComplexShape.up ℕ) 4).mapIso (singularCochainULiftIso ℚ S).1).inv
            (S.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 (by ring) hS hS))} :
            Submodule ℚ ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
              (ModuleCat.of ℚ (ULift.{0} ℚ)) 4).obj (Opposite.op S))) := by
        rw [hSeq]
        constructor <;> intro h <;> exact h
      exact (h1 α).trans (hmid.trans (h2s α).symm)
    · intro hSeqR
      ext b
      have hmid : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
            (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g 4).hom b ∈
          {α | (rationalToComplexBettiCoefficients R).1.2.2 4 (α ⊗ₜ[ℚ] (1 : ℂ)) ∈ LR} ↔
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
            (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g 4).hom b ∈
          ↑(Submodule.span ℚ {(((HomologicalComplex.homologyFunctor (ModuleCat ℚ)
              (ComplexShape.up ℕ) 4).mapIso (singularCochainULiftIso ℚ R).1).inv
            (R.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 (by ring) hR hR))} :
            Submodule ℚ ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
              (ModuleCat.of ℚ (ULift.{0} ℚ)) 4).obj (Opposite.op R))) := by
        rw [hSeqR]
        constructor <;> intro h <;> exact h
      exact ((h1 b).symm.trans (hmid.trans (h2s b)))

/-- The lifted (ULift coefficient) complex Hodge pieces map under pullback exactly as
the unlifted pieces do, via the ULift comparison isomorphisms. Recovered from
grok-1215-8n1i (dfac96e6bcb). -/
theorem analyticTransport_liftedPiecesMap : ∀ {A B : TopCat.{0}} (g : A ⟶ B)
      (PA : Submodule ℂ (A.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4))
      (PB : Submodule ℂ (B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4))
      (hmap : Submodule.map (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) g 4).hom PB = PA),
      Submodule.map (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
          (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g 4).hom
        (Submodule.map (((HomologicalComplex.homologyFunctor (ModuleCat ℂ)
            (ComplexShape.up ℕ) 4).mapIso (singularCochainULiftIso ℂ B).1).inv).hom PB) =
      Submodule.map (((HomologicalComplex.homologyFunctor (ModuleCat ℂ)
          (ComplexShape.up ℕ) 4).mapIso (singularCochainULiftIso ℂ A).1).inv).hom PA := by
    intro A B g PA PB hmap
    have hcomp : ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
          (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g 4).hom).comp
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 4).mapIso
          (singularCochainULiftIso ℂ B).1).inv).hom =
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 4).mapIso
          (singularCochainULiftIso ℂ A).1).inv).hom.comp
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) g 4).hom) := by
      apply LinearMap.ext
      intro x
      apply (CategoryTheory.ConcreteCategory.bijective_of_isIso
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 4).mapIso
          (singularCochainULiftIso ℂ A).1).hom)).injective
      have hnat := congrArg (fun φr => φr.hom
        ((((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 4).mapIso
          (singularCochainULiftIso ℂ B).1).inv).hom x))
        ((singularCochainULiftIso_naturality ℂ g).2 4)
      simp only [CategoryTheory.ConcreteCategory.comp_apply] at hnat
      rw [CategoryTheory.Iso.inv_hom_id_apply] at hnat
      exact hnat.trans (CategoryTheory.Iso.inv_hom_id_apply _ _).symm
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨(TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          g 4).hom z, hmap ▸ ⟨z, hz, rfl⟩, (congrArg (fun φr => φr z) hcomp).symm⟩
    · rintro ⟨w, hw, rfl⟩
      rw [← hmap] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      exact ⟨(((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 4).mapIso
          (singularCochainULiftIso ℂ B).1).inv).hom z, ⟨z, hz, rfl⟩,
        congrArg (fun φr => φr z) hcomp⟩

end HodgeAtoms
