module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_two_term_projective_ranks
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Homology.Double
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.flag_projection_is_projectivization.incidence_equivalence.flag_moduli_public.HasConstantRank
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_chart_cotangent_conormal_ideal_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_chart_cotangent_conormal_iso_exists


@[expose] public section

namespace HodgeAtoms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory TensorProduct

universe u

private lemma module_finite_projective_rank_of_tilde_iso
    {S : Type u} [CommRing S]
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of S)))
    (M : ModuleCat.{u} (CommRingCat.of S))
    (e : E.obj ≅ tilde M)
    (r : ℕ)
    (hrank : ∀ x : Spec (CommRingCat.of S),
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank E x = r) :
    Module.Finite S M ∧ Module.Projective S M ∧
      ∀ p : PrimeSpectrum S, Module.rankAtStalk (R := S) M p = r := by
  have hM : Scheme.Modules.isFiniteLocallyFree (Spec (CommRingCat.of S)) (tilde M) :=
    (Scheme.Modules.isFiniteLocallyFree (Spec (CommRingCat.of S))).prop_of_iso e E.property
  obtain ⟨hfin, hproj⟩ := (TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde_iff M).mp hM
  refine ⟨hfin, hproj, fun p => ?_⟩
  have h1 : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank ⟨tilde M, hM⟩ p =
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank E p :=
    congrArg (fun f => f p)
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_eq_of_iso
        (F := E) (E := ⟨tilde M, hM⟩) e.symm)
  have h2 := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_eq_rankAtStalk
    ⟨tilde M, hM⟩ p
  have h3 := congrFun (Module.rankAtStalk_eq_of_equiv
    ((tilde.toTildeΓNatIso (R := CommRingCat.of S)).app M).toLinearEquiv) p
  exact h3.trans (h2.symm.trans (h1.trans (hrank p)))

private lemma locallyFree_and_rank_of_free_cover
    {X : Scheme.{u}} (F : X.Modules) (r : ℕ)
    (hF : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := X.ringCatSheaf.over U)
        (ULift.{u} (Fin r)) ≅ F.over U)) :
    ∃ hflf : Scheme.Modules.isFiniteLocallyFree X F,
      ∀ x : X, TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank ⟨F, hflf⟩ x = r := by
  choose U hU e using hF
  have hcov : TopologicalSpace.IsOpenCover U :=
    eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hU x⟩
  let q : SheafOfModules.LocalGeneratorsData.{u} (R := X.ringCatSheaf) F :=
    { I := X
      X := U
      coversTop := (_root_.Opens.coversTop_iff _ _).mpr hcov
      generators x :=
        (SheafOfModules.free.generatingSections (ULift.{u} (Fin r))).ofEpi (e x).some.hom }
  have hflf : Scheme.Modules.isFiniteLocallyFree X F := by
    refine (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType F).2
      ⟨q, ?_, ?_⟩
    · constructor
      intro x
      exact (SheafOfModules.free.generatingSections (ULift.{u} (Fin r))).isIso_ofEpi_π
        (e x).some.hom inferInstance
    · constructor
      intro x
      exact ⟨show Finite (ULift.{u} (Fin r)) from inferInstance⟩
  refine ⟨hflf, fun x => ?_⟩
  have : IsIso (q.generators x).π :=
    (SheafOfModules.free.generatingSections (ULift.{u} (Fin r))).isIso_ofEpi_π
      (e x).some.hom inferInstance
  simpa [q] using TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_eq_natCard
    ⟨F, hflf⟩ (hU x) (q.generators x)

/-- A sheaf of modules admitting a pointwise free trivialization of constant finite
rank has constant rank, in the sense of `FlagModuli.HasConstantRank`. -/
theorem hasConstantRank_of_free_cover {X : Scheme.{u}} (F : X.Modules) (r : ℕ)
    (hF : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := X.ringCatSheaf.over U)
        (ULift.{u} (Fin r)) ≅ F.over U)) :
    FlagModuli.HasConstantRank F r := by
  obtain ⟨hflf, hrank⟩ := locallyFree_and_rank_of_free_cover F r hF
  exact ⟨hflf, (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff ⟨F, hflf⟩ r).2
    fun x => hrank x⟩

@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_ranks.0.HodgeAtoms.chart_cotangent_ranks"]
theorem chart_cotangent_ranks
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {S W P : Scheme.{u}}
    (aS : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion aS]
    (p : P ⟶ S) (d c : ℕ) [SmoothOfRelativeDimension d p]
    (i : W ⟶ P) [IsClosedImmersion i]
    (hI : FlagModuli.HasConstantRank i.conormal.obj c)
    (v : Spec (CommRingCat.of B) ⟶ W) [IsOpenImmersion v]
    (A : Algebra.Extension.{u} R B)
    (a : Spec (CommRingCat.of A.Ring) ⟶ P) [IsOpenImmersion a]
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A.Ring)) ≫ aS)
    (hA : IsPullback v (Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))) i a) :
    (Module.Finite B A.CotangentSpace ∧ Module.Projective B A.CotangentSpace ∧
      ∀ x : PrimeSpectrum B, Module.rankAtStalk (R := B) A.CotangentSpace x = d) ∧
    (Module.Finite B A.Cotangent ∧ Module.Projective B A.Cotangent ∧
      ∀ x : PrimeSpectrum B, Module.rankAtStalk (R := B) A.Cotangent x = c) := by
  constructor
  · let q : Spec (CommRingCat.of A.Ring) ⟶ Spec (CommRingCat.of R) :=
      Spec.map (CommRingCat.ofHom (algebraMap R A.Ring))
    have hsm_ap : SmoothOfRelativeDimension d (a ≫ p) := by
      simpa using (inferInstance : SmoothOfRelativeDimension (0 + d) (a ≫ p))
    have hpb_q : IsPullback q (𝟙 (Spec (CommRingCat.of A.Ring))) aS (a ≫ p) := by
      refine IsOpenImmersion.isPullback q (𝟙 _) aS (a ≫ p) (by simpa [q] using ha) ?_
      rw [ha, Scheme.Hom.comp_preimage, Scheme.Hom.preimage_opensRange, Scheme.Hom.preimage_top]
      ext x
      simp [Scheme.Hom.opensRange]
    have hsm_q : SmoothOfRelativeDimension d q :=
      MorphismProperty.of_isPullback hpb_q.flip hsm_ap
    let : (Spec (CommRingCat.of A.Ring)).Over (Spec (CommRingCat.of R)) := ⟨q⟩
    have : SmoothOfRelativeDimension d (Spec (CommRingCat.of A.Ring) ↘ Spec (CommRingCat.of R)) :=
      hsm_q
    have : Smooth (Spec (CommRingCat.of A.Ring) ↘ Spec (CommRingCat.of R)) :=
      SmoothOfRelativeDimension.smooth d _
    let EΩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of A.Ring)) :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials R
        (Spec (CommRingCat.of A.Ring))
    obtain ⟨hfinΩ, hprojΩ, hrankΩ⟩ := module_finite_projective_rank_of_tilde_iso
      EΩ (ModuleCat.of (CommRingCat.of A.Ring) Ω[A.Ring⁄R])
      (eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj R
        (Spec (CommRingCat.of A.Ring))) ≪≫
        TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso R (CommRingCat.of A.Ring))
      d (fun x => TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R d x)
    refine ⟨inferInstance, inferInstance, fun x => ?_⟩
    rw [Module.rankAtStalk_baseChange]
    exact hrankΩ _
  · obtain ⟨hflf, hrank⟩ := hI
    have hrankW : ∀ x : W, TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank ⟨i.conormal.obj, hflf⟩ x = c :=
      fun x => (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff
        ⟨i.conormal.obj, hflf⟩ c).1 hrank x
    let EV : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of B)) :=
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback v).obj ⟨i.conormal.obj, hflf⟩
    have hIsec := HodgeAtoms.affineChartCotangentConormalIdealSection p aS A a v ha hA
    obtain ⟨e₁, -⟩ := HodgeAtoms.affineChartCotangentConormalIsoExists p aS A a v ha hA hIsec
    exact module_finite_projective_rank_of_tilde_iso
      EV (ModuleCat.of (CommRingCat.of B) A.Cotangent)
      (eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj v ⟨i.conormal.obj, hflf⟩) ≪≫ e₁)
      c (fun x =>
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_pullback_apply v ⟨i.conormal.obj, hflf⟩ x).trans
          (hrankW (v.base x)))

private lemma hasTwoTermProjectiveRanks_double
    {A : Type u} [CommRing A] {M₁ M₀ : ModuleCat.{u} A}
    (d : M₁ ⟶ M₀) (hRel : (ComplexShape.up ℤ).Rel (-1) 0) (r₀ r₁ : ℕ)
    [Module.Finite A M₀] [Module.Projective A M₀]
    [Module.Finite A M₁] [Module.Projective A M₁]
    (hr₀ : ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) M₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) M₁ p = r₁) :
    HasTwoTermProjectiveRanks (HomologicalComplex.double d hRel) r₀ r₁ := by
  let e₀ := (HomologicalComplex.doubleXIso₁ d hRel (by decide)).toLinearEquiv
  let e₁ := (HomologicalComplex.doubleXIso₀ d hRel).toLinearEquiv
  refine
    { support := fun j hj₁ hj₀ =>
        ModuleCat.isZero_iff_subsingleton.mp
          (HomologicalComplex.isZero_double_X d hRel j hj₁ hj₀)
      finite₀ := Module.Finite.equiv e₀.symm
      projective₀ := Module.Projective.of_equiv e₀.symm
      finite₁ := Module.Finite.equiv e₁.symm
      projective₁ := Module.Projective.of_equiv e₁.symm
      rank₀ := fun p => (congrFun (Module.rankAtStalk_eq_of_equiv e₀) p).trans (hr₀ p)
      rank₁ := fun p => (congrFun (Module.rankAtStalk_eq_of_equiv e₁) p).trans (hr₁ p) }

/-- The relative presentation complex of one compatible affine chart has constant
projective ranks, after arbitrary scalar extension.
For a surjection `A → B` of `R`-algebras with kernel `I`, the presentation
differential sends `[x]` in `I/I²` to `1 ⊗ dx` in `B ⊗[A] Ω[A⁄R]`.
`HomologicalComplex.double` puts these modules in degrees `-1` and `0`,
with zero terms elsewhere. The presentation is base changed along `B → T`.
The ambient open immersion is over `S`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_ranks"]
theorem affineOrientationComparisonAffineRanks
    {R B T : Type u} [CommRing R] [CommRing B] [CommRing T]
    [Algebra R B] [Algebra R T] [Algebra B T] [IsScalarTower R B T]
    {S W P : Scheme.{u}}
    (aS : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion aS]
    (p : P ⟶ S)
    (d c : ℕ) [SmoothOfRelativeDimension d p]
    (i : W ⟶ P) [IsClosedImmersion i]
    (hI : FlagModuli.HasConstantRank i.conormal.obj c)
    (v : Spec (CommRingCat.of B) ⟶ W) [IsOpenImmersion v]
    (A : Algebra.Extension.{u} R B)
    [Algebra.Smooth R A.Ring]
    (a : Spec (CommRingCat.of A.Ring) ⟶ P) [IsOpenImmersion a]
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A.Ring)) ≫ aS)
    (hA : IsPullback v (Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))) i a) :
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dC := ModuleCat.ofHom (A.cotangentComplex.baseChange T)
    let C := HomologicalComplex.double dC hRel
    HasTwoTermProjectiveRanks C d c := by
  intro hRel dC C
  obtain ⟨⟨hA0fin, hA0proj, hA0rk⟩, ⟨hA1fin, hA1proj, hA1rk⟩⟩ :=
    chart_cotangent_ranks aS p d c i hI v A a ha hA
  exact hasTwoTermProjectiveRanks_double dC hRel d c
    (fun x => (Module.rankAtStalk_baseChange x).trans (hA0rk _))
    (fun x => (Module.rankAtStalk_baseChange x).trans (hA1rk _))

end HodgeAtoms
