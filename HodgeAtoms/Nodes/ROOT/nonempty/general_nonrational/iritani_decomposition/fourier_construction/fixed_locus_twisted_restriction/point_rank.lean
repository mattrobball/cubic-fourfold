module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_presentation
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Pt(" x ")" => schemeStack (Spec (CommRingCat.of (GeometricPoint.K x)))
local notation "Pres(" Y "," E "," a "," b ")" =>
  (CochainComplex.IsStrictlyGE E (-1) ∧ CochainComplex.IsStrictlyLE E 0 ∧
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y)))
      (HomologicalComplex.X E (-1)) ∧
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y)))
      (HomologicalComplex.X E 0) ∧
    EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison Y).inv).obj (HomologicalComplex.X E (-1))) a ∧
    EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison Y).inv).obj (HomologicalComplex.X E 0)) b)

variable {Q : StackInGroupoids.{0}}

/-- The rank of a complex at a geometric point: the rank of the term of degree zero minus
the rank of the term of degree minus one of a complex of two vector bundles on the point that
presents the pullback of the complex to the point, and zero if there is no such
presentation. -/
noncomputable def bigJFixed_point_rank (hQ : IsDeligneMumford Q) (x : GeometricPoint Q)
    (M : D[Q]) : ℤ :=
  open Classical in
  if h : ∃ (E : CochainComplex (DifferentialStackModules Pt(x)) ℤ) (r₁ r₀ : ℕ),
      Pres(Pt(x),E,r₁,r₀) ∧ Nonempty (DerivedCategory.Q.obj E ≅
        (dmStackDerivedPullback x.point hQ (schemeStack_isDeligneMumford _)).obj M)
  then (h.choose_spec.choose_spec.choose : ℤ) - h.choose_spec.choose else 0

/-- The rank at a geometric point is computed by every complex of two vector bundles on the
point that presents the pullback. -/
theorem bigJFixed_point_rank_eq (hQ : IsDeligneMumford Q) (x : GeometricPoint Q) (M : D[Q])
    (E : CochainComplex (DifferentialStackModules Pt(x)) ℤ) (r₁ r₀ : ℕ)
    (hE : Pres(Pt(x),E,r₁,r₀))
    (e : Nonempty (DerivedCategory.Q.obj E ≅
      (dmStackDerivedPullback x.point hQ (schemeStack_isDeligneMumford _)).obj M)) :
    bigJFixed_point_rank hQ x M = (r₀ : ℤ) - r₁ := by
  have h : ∃ (E : CochainComplex (DifferentialStackModules Pt(x)) ℤ) (r₁ r₀ : ℕ),
      Pres(Pt(x),E,r₁,r₀) ∧ Nonempty (DerivedCategory.Q.obj E ≅
        (dmStackDerivedPullback x.point hQ (schemeStack_isDeligneMumford _)).obj M) :=
    ⟨E, r₁, r₀, hE, e⟩
  unfold bigJFixed_point_rank
  rw [dite_eq_left h]
  obtain ⟨hF, ⟨f⟩⟩ := h.choose_spec.choose_spec.choose_spec
  obtain ⟨e⟩ := e
  have i₁ := hF.1
  have i₂ := hF.2.1
  have i₃ := hE.1
  have i₄ := hE.2.1
  let y : GeometricPoint Pt(x) := { K := x.K, point := 𝟙 (Pt(x)).toSchPseudofunctor }
  exact rank_sub_eq_of_bundleComplex_iso (schemeStack_isDeligneMumford _) ⟨y⟩ h.choose E
    hF.2.2.2.2.1 hF.2.2.2.2.2 hE.2.2.2.2.1 hE.2.2.2.2.2 (f ≪≫ e.symm)

/-- Isomorphic complexes have the same rank at every geometric point. -/
theorem bigJFixed_point_rank_iso (hQ : IsDeligneMumford Q) (x : GeometricPoint Q) {M N : D[Q]}
    (e : M ≅ N) : bigJFixed_point_rank hQ x M = bigJFixed_point_rank hQ x N := by
  by_cases h : ∃ (E : CochainComplex (DifferentialStackModules Pt(x)) ℤ) (r₁ r₀ : ℕ),
      Pres(Pt(x),E,r₁,r₀) ∧ Nonempty (DerivedCategory.Q.obj E ≅
        (dmStackDerivedPullback x.point hQ (schemeStack_isDeligneMumford _)).obj M)
  · obtain ⟨E, r₁, r₀, hE, ⟨f⟩⟩ := h
    rw [bigJFixed_point_rank_eq hQ x M E r₁ r₀ hE ⟨f⟩,
      bigJFixed_point_rank_eq hQ x N E r₁ r₀ hE
        ⟨f ≪≫ (dmStackDerivedPullback x.point hQ (schemeStack_isDeligneMumford _)).mapIso e⟩]
  · have h' : ¬ ∃ (E : CochainComplex (DifferentialStackModules Pt(x)) ℤ) (r₁ r₀ : ℕ),
        Pres(Pt(x),E,r₁,r₀) ∧ Nonempty (DerivedCategory.Q.obj E ≅
          (dmStackDerivedPullback x.point hQ (schemeStack_isDeligneMumford _)).obj N) :=
      fun ⟨E, r₁, r₀, hE, ⟨f⟩⟩ => h ⟨E, r₁, r₀, hE,
        ⟨f ≪≫ (dmStackDerivedPullback x.point hQ (schemeStack_isDeligneMumford _)).mapIso e.symm⟩⟩
    unfold bigJFixed_point_rank
    rw [dite_eq_right h, dite_eq_right h']

/-- The rank at a geometric point of a pulled back complex is the rank of the complex at
the image point. -/
theorem bigJFixed_point_rank_pullback {R : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (hR : IsDeligneMumford R) (w : StackInGroupoids.Hom R Q) (y : GeometricPoint R) (M : D[Q]) :
    bigJFixed_point_rank hR y ((dmStackDerivedPullback w hQ hR).obj M) =
      bigJFixed_point_rank hQ (GeometricPoint.mk y.K (y.point.vcomp w)) M := by
  let z : GeometricPoint Q := GeometricPoint.mk y.K (y.point.vcomp w)
  have c := (dmDerivedPullbackCompIso w y.point hQ hR (schemeStack_isDeligneMumford _)).app M
  by_cases h : ∃ (E : CochainComplex (DifferentialStackModules Pt(y)) ℤ) (r₁ r₀ : ℕ),
      Pres(Pt(y),E,r₁,r₀) ∧ Nonempty (DerivedCategory.Q.obj E ≅
        (dmStackDerivedPullback y.point hR (schemeStack_isDeligneMumford _)).obj
          ((dmStackDerivedPullback w hQ hR).obj M))
  · obtain ⟨E, r₁, r₀, hE, ⟨f⟩⟩ := h
    rw [bigJFixed_point_rank_eq hR y _ E r₁ r₀ hE ⟨f⟩,
      bigJFixed_point_rank_eq hQ z M E r₁ r₀ hE ⟨f ≪≫ c.symm⟩]
  · have h' : ¬ ∃ (E : CochainComplex (DifferentialStackModules Pt(z)) ℤ) (r₁ r₀ : ℕ),
        Pres(Pt(z),E,r₁,r₀) ∧ Nonempty (DerivedCategory.Q.obj E ≅
          (dmStackDerivedPullback z.point hQ (schemeStack_isDeligneMumford _)).obj M) :=
      fun ⟨E, r₁, r₀, hE, ⟨f⟩⟩ => h ⟨E, r₁, r₀, hE, ⟨f ≪≫ c⟩⟩
    unfold bigJFixed_point_rank
    rw [dite_eq_right h, dite_eq_right h']

end HodgeAtoms.Stack
