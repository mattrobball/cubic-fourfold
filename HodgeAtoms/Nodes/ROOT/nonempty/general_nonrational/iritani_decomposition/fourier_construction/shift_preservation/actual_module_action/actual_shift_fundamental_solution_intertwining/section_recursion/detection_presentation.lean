module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.marked_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_iso
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_pullback_resolution_termwise
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Limits MonoidalCategory
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "C[" X "]" => DifferentialStackModules (schemeStack X)
local notation "R[" X "]" => TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)
local notation "D[" X "]" => schemeStack_isDeligneMumford X
local notation "V[" X "," x "]" => dmModulePullback (schemeStackMap (show S ⟶ X from (x).left)) D[X] D[S]
local notation "rankOf[" X "," M "," n "]" => EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
  (structureSheafComparison (schemeStack X)).inv).obj M) n
attribute [local instance] smallEtaleHasDerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
/-- In a complex vanishing in degree -2, vanishing homology in degree -1 gives
injectivity of the differential out of degree -1. -/
private theorem twoTerm_mono_of_isZero_homology {C : Type*} [Category C] [Abelian C]
    (K : CochainComplex C ℤ) (h2 : Limits.IsZero (K.X (-2)))
    (hh : Limits.IsZero (K.homology (-1))) : Mono (K.d (-1) 0) := by
  have hnext : ComplexShape.next (ComplexShape.up ℤ) (-1) = 0 :=
    (ComplexShape.up ℤ).next_eq' (by rfl)
  have hprev : ComplexShape.prev (ComplexShape.up ℤ) (-1) = -2 :=
    (ComplexShape.up ℤ).prev_eq' (by rfl)
  have hf : (K.sc (-1)).f = 0 := by
    have h2' : Limits.IsZero ((K.sc (-1)).X₁) := by
      show Limits.IsZero (K.X (ComplexShape.prev (ComplexShape.up ℤ) (-1)))
      rw [hprev]; exact h2
    exact h2'.eq_of_src _ _
  have hmono : Mono (K.d (-1) (ComplexShape.next (ComplexShape.up ℤ) (-1))) :=
    ((K.sc (-1)).exact_iff_mono hf).mp
      ((ShortComplex.exact_iff_isZero_homology _).mpr hh)
  rw [hnext] at hmono
  exact hmono

/-- A fibrewise unobstructed two-term obstruction theory presents the pullback
of ordinary differentials by a map of the given ranks, injective on fibres. -/
theorem seidelDetectionPresentation (F : SmoothProjectiveComplexVariety)
    (M : StackOver S) (hM : IsDeligneMumford M.X)
    (G : StackOver S) (hG : IsDeligneMumford G.X)
    (w : StackInGroupoids.Hom (schemeStack F.scheme) G.X) (inc : StackInGroupoids.Hom G.X M.X)
    (Ob : RelativePerfectObstructionTheory M.toBase hM D[S].isAlgebraicStack)
    {r₁ r₀ : ℕ} (hr : Ob.HasRanks r₁ r₀)
    (hpt : ∀ x : ComplexPoint F.over, IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj
      ((dmStackDerivedPullback ((schemeStackMap (show S ⟶ F.scheme from x.left)).vcomp
        (w.vcomp inc)) hM D[S]).obj (DerivedCategory.Q.obj Ob.resolution)))) :
    ∃ (N₁ N₀ : C[F.scheme]) (d : N₁ ⟶ N₀),
      SheafOfModules.isFiniteLocallyFree R[F.scheme] N₁ ∧
      SheafOfModules.isFiniteLocallyFree R[F.scheme] N₀ ∧
      (∀ x : ComplexPoint F.over, Mono (V[F.scheme,x].map d)) ∧
      rankOf[F.scheme,N₁,r₁] ∧ rankOf[F.scheme,N₀,r₀] ∧
      Nonempty ((dmModulePullback w hG D[F.scheme]).obj
        ((dmModulePullback inc hM hG).obj (dmBaseDifferentials hM M.toBase)) ≅ cokernel d) := by
  let W := w.vcomp inc
  obtain ⟨L,hge,hle,h₁,h₀,_,e,_,hrk⟩ :=
    Ob.exists_pulledBackResolution_termwise (hX' := D[F.scheme]) W
  obtain ⟨a,b⟩ := hrk _ _ hr
  refine ⟨_,_,L.d (-1) 0,h₁,h₀,?_,a,b,?_⟩
  · intro x
    let p := schemeStackMap (show S ⟶ F.scheme from x.left)
    let φ := inducedEtaleRingedToposMorphism p D[F.scheme] D[S]
    let R := structureSheafCommRing (schemeStack F.scheme).toSchPseudofunctor
    let T := structureSheafCommRing (schemeStack S).toSchPseudofunctor
    let P := Sheaf.modulePullback R T φ
    letI : P.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R T φ).choose
    let A := (P.mapHomologicalComplex (ComplexShape.up ℤ)).obj L
    have : HasPullbacks (AlgebraicSpaceEtaleObject (schemeStack F.scheme).toSchPseudofunctor) :=
      etaleSite_hasPullbacks _
    letI := instHasSheafifyType (etaleTopology (schemeStack F.scheme).toSchPseudofunctor)
    letI := instHasSheafifyType (etaleTopology (schemeStack S).toSchPseudofunctor)
    have hc : IsIso ((Sheaf.ringedToposPullbackCochainComparison R T φ).app L) := by
      refine boundedFiniteLocallyFreeCochainComparisonIso.{1} _ _ _ _ (-1) 0 ?_ ?_
      · rintro n (hn | hn)
        · exact L.isZero_of_isStrictlyGE (-1) n hn
        · exact L.isZero_of_isStrictlyLE 0 n hn
      · intro n hn hn'
        obtain rfl | rfl : n = -1 ∨ n = 0 := by omega
        · exact h₁
        · exact h₀
    have hcomp : Nonempty ((dmStackDerivedPullback p D[F.scheme] D[S]).obj
        (DerivedCategory.Q.obj L) ≅ DerivedCategory.Q.obj A) := by
      rw [dmStackDerivedPullback_eq]
      exact ⟨asIso ((Sheaf.ringedToposPullbackCochainComparison R T φ).app L)⟩
    obtain ⟨c⟩ := hcomp
    let z := (dmDerivedPullbackCompIso W p hM D[F.scheme] D[S]).app
      (DerivedCategory.Q.obj Ob.resolution) ≪≫
      (dmStackDerivedPullback p D[F.scheme] D[S]).mapIso e ≪≫ c
    rw [dmModulePullback_def]
    apply twoTerm_mono_of_isZero_homology A
    · exact P.map_isZero (L.isZero_of_isStrictlyGE (-1) (-2) (by decide))
    · exact IsZero.of_iso (hpt x) (((DerivedCategory.homologyFunctor _ (-1)).mapIso z ≪≫
        (DerivedCategory.homologyFunctorFactors _ (-1)).app A).symm)
  · let H := DerivedCategory.homologyFunctor C[F.scheme] 0
    let B := dmBaseDifferentials hM M.toBase
    have hi := bigJFixed_restricted_iso M hM D[F.scheme] W Ob
    let j := asIso (H.map ((dmStackDerivedPullback W hM D[F.scheme]).map
      (Ob.morphism ≫ dmCotangentToDifferentials (X := M) hM Ob.presentation) ≫
      dmDegreeZeroPullback W hM D[F.scheme] B))
    have hz := L.isZero_of_isStrictlyLE 0 1 (by decide)
    have := L.isIso_homologyι 0 1 (by norm_num) (hz.eq_of_tgt _ _)
    exact ⟨(dmModulePullbackComp w inc D[F.scheme] hG hM).app B ≪≫
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso C[F.scheme] 0).app _).symm ≪≫
      j.symm ≪≫ H.mapIso e ≪≫ (DerivedCategory.homologyFunctorFactors _ 0).app L ≪≫
      asIso (L.homologyι 0) ≪≫ (L.opcyclesIsCokernel (-1) 0 (by norm_num)).coconePointUniqueUpToIso
        (colimit.isColimit _)⟩
end HodgeAtoms
