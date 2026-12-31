module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_detect
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_two_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.zero_finite_locally_free
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_rank_free_biprod
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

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

/-- The rank at a geometric point of a complex presented on the whole stack by two vector
bundles of constant ranks is the difference of these ranks. -/
theorem bigJFixed_point_rank_global (hQ : IsDeligneMumford Q) (x : GeometricPoint Q) (M : D[Q])
    (E : CochainComplex (DifferentialStackModules Q) ℤ) (r₁ r₀ : ℕ) (hE : Pres(Q,E,r₁,r₀))
    (e : Nonempty (DerivedCategory.Q.obj E ≅ M)) :
    bigJFixed_point_rank hQ x M = (r₀ : ℤ) - r₁ := by
  obtain ⟨e⟩ := e
  rw [← bigJFixed_point_rank_iso hQ x e]
  have hM : PerfectAmplitudeComplex Q hQ (DerivedCategory.Q.obj E) :=
    perfectAmplitudeComplex_of_twoTerm hQ E hE.1 hE.2.1
      (fun n hn => by
        rcases hn with rfl | rfl
        · exact hE.2.2.1
        · exact hE.2.2.2.1)
  obtain ⟨F, s₁, s₀, hF, ⟨f⟩⟩ := bigJFixed_point_presentation hQ _ hM x
  rw [bigJFixed_point_rank_eq hQ x (DerivedCategory.Q.obj E) F s₁ s₀ hF ⟨f⟩]
  have i₁ := hF.1
  have i₂ := hF.2.1
  have i₃ := hE.1
  have i₄ := hE.2.1
  let y : GeometricPoint Pt(x) := { K := x.K, point := 𝟙 (Pt(x)).toSchPseudofunctor }
  exact (rank_sub_eq_of_derivedPullback_iso (schemeStack_isDeligneMumford _) hQ ⟨y⟩ x.point E F
    hE.2.2.2.2.1 hE.2.2.2.2.2 hF.2.2.2.2.1 hF.2.2.2.2.2 f.symm).symm

/-- The rank at a geometric point of a vector bundle of constant rank `r` placed in degree
minus one is `-r`. -/
theorem bigJFixed_point_rank_bundle (hQ : IsDeligneMumford Q) (x : GeometricPoint Q)
    (A : DifferentialStackModules Q) (r : ℕ)
    (hf : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor)) A)
    (hr : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison Q).inv).obj A) r) :
    bigJFixed_point_rank hQ x (((DerivedCategory.singleFunctor _ 0).obj A)⟦(1 : ℤ)⟧) =
      -(r : ℤ) := by
  obtain ⟨E, -, hE, -, ⟨p⟩, -⟩ := bigJFixed_single_rank hQ A r hf hr
  rw [bigJFixed_point_rank_global hQ x (((DerivedCategory.singleFunctor _ 0).obj A)⟦(1 : ℤ)⟧) E r 0 hE
    ⟨p ≪≫ (((DerivedCategory.singleFunctors (DifferentialStackModules Q)).shiftIso 1 (-1) 0
      (by decide)).app A).symm⟩]
  simp

/-- A zero complex has rank zero at every geometric point. -/
theorem bigJFixed_point_rank_zero (hQ : IsDeligneMumford Q) (x : GeometricPoint Q) {M : D[Q]}
    (h : IsZero M) : bigJFixed_point_rank hQ x M = 0 := by
  let F := SheafOfModules.restrictScalars.{1} (structureSheafComparison Q).inv
  have h₀ : IsZero (⨁ fun _ : Fin 0 => SheafOfModules.unit
      (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor))) :=
    TauCeti.isZero_biproduct_of_isEmpty _
  have hr : EtaleModuleHasRank (F.obj (0 : DifferentialStackModules Q)) 0 :=
    etaleModuleHasRank_of_iso (F.mapIso (h₀.iso (isZero_zero _))) (pot_rank_free_biprod Q hQ 0)
  obtain ⟨-, Z, -, hZ, -, hz⟩ := bigJFixed_single_rank hQ 0 0
    (isFiniteLocallyFree_of_isZero.{1,1,1} (isZero_zero _)) hr
  rw [bigJFixed_point_rank_global hQ x M Z 0 0 hZ ⟨hz.iso h⟩]
  simp

/-- A vector bundle vanishes if, placed in degree minus one, it has rank zero at every
geometric point. -/
theorem bigJFixed_point_rank_detect (hQ : IsDeligneMumford Q) (A : DifferentialStackModules Q)
    (hf : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor)) A)
    (h : ∀ x : GeometricPoint Q,
      bigJFixed_point_rank hQ x (((DerivedCategory.singleFunctor _ 0).obj A)⟦(1 : ℤ)⟧) = 0) :
    IsZero A := by
  apply bigJFixed_bundle_detect hQ A hf
  intro x n hn
  let Z := schemeStack (Spec (CommRingCat.of x.K))
  let hZ := schemeStack_isDeligneMumford (Spec (CommRingCat.of x.K))
  let H := dmStackDerivedPullback x.point hQ hZ
  let B := (dmModulePullback x.point hQ hZ).obj A
  obtain ⟨hs, _⟩ := (dmStackDerivedPullback_isTriangulated_isLE x.point hQ hZ).1
  let : H.CommShift ℤ := hs
  let η := inducedEtaleRingedToposMorphism x.point hQ hZ
  have hc := singlePullbackIsIsoOfFiniteLocallyFree _ _ η A hf
  let c : H.obj ((DerivedCategory.singleFunctor _ 0).obj A) ≅
      (DerivedCategory.singleFunctor _ 0).obj B := by
    unfold B
    rw [dmModulePullback]
    exact asIso (ringedToposSinglePullbackComparison η 0 A)
  obtain ⟨E, -, hE, -, ⟨p⟩, -⟩ := bigJFixed_single_rank hZ B n
    (dmModulePullback_isFiniteLocallyFree x.point hQ hZ A hf) hn
  have key := bigJFixed_point_rank_eq hQ x (((DerivedCategory.singleFunctor _ 0).obj A)⟦(1 : ℤ)⟧)
    E n 0 hE
    ⟨p ≪≫ (((DerivedCategory.singleFunctors (DifferentialStackModules Z)).shiftIso 1 (-1) 0
      (by decide)).app B).symm ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso c.symm ≪≫
      ((H.commShiftIso (1 : ℤ)).app _).symm⟩
  rw [h x] at key
  omega

end HodgeAtoms.Stack
