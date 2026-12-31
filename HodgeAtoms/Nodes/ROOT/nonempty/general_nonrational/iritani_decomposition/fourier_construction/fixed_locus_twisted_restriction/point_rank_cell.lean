module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans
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

/-- Two geometric points over the same field whose maps to the stack are isomorphic give
the same rank of a complex perfect of amplitude in `[-1, 0]`. -/
theorem bigJFixed_point_rank_cell (hQ : IsDeligneMumford Q) {A : D[Q]}
    (hA : PerfectAmplitudeComplex Q hQ A) {K : Type} [Field K]
    [IsAlgClosed K] {p p' : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) Q}
    (a : @Iso ((schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor ⟶
      Q.toSchPseudofunctor) _ p p') :
    bigJFixed_point_rank hQ (GeometricPoint.mk K p) A =
      bigJFixed_point_rank hQ (GeometricPoint.mk K p') A := by
  have c := (dmEtaleDerivedTwoMorphism hQ (schemeStack_isDeligneMumford _) a).app A
  obtain ⟨E, r₁, r₀, hE, ⟨f⟩⟩ := bigJFixed_point_presentation hQ A hA (GeometricPoint.mk K p)
  rw [bigJFixed_point_rank_eq hQ (GeometricPoint.mk K p) A E r₁ r₀ hE ⟨f⟩,
    bigJFixed_point_rank_eq hQ (GeometricPoint.mk K p') A E r₁ r₀ hE ⟨f ≪≫ c⟩]

/-- For a complex perfect of amplitude in `[-1, 0]`, the rank at a geometric point does not
change when the field of the point is enlarged. -/
theorem bigJFixed_point_rank_extend (hQ : IsDeligneMumford Q) {A : D[Q]}
    (hA : PerfectAmplitudeComplex Q hQ A) (x : GeometricPoint Q) (w : GeometricPoint Pt(x)) :
    bigJFixed_point_rank hQ (GeometricPoint.mk w.K (w.point.vcomp x.point)) A =
      bigJFixed_point_rank hQ x A := by
  obtain ⟨F, s₁, s₀, hF, f⟩ := bigJFixed_point_presentation hQ A hA x
  rw [← bigJFixed_point_rank_pullback hQ (schemeStack_isDeligneMumford _) x.point w A,
    bigJFixed_point_rank_global (schemeStack_isDeligneMumford _) w _ F s₁ s₀ hF f,
    bigJFixed_point_rank_eq hQ x A F s₁ s₀ hF f]

end HodgeAtoms.Stack
