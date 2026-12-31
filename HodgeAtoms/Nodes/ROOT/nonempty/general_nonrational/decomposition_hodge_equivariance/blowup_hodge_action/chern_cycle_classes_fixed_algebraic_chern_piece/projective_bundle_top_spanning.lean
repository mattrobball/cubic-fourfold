module

public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.exceptional_fiber_complex_model_spec.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.exceptional_fiber_complex_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.finite_cover_of_fibre_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.frame_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.projective_bundle_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_algebraic_chern_piece.lines_top_spanning
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.invertible_sheaf_projective_bundle_pi_is_iso
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import TauCeti.CategoryTheory.Comma.Over
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms

/-- Top degree in the bundle of lines is generated over the base by the last fibre power. -/
theorem projectiveBundleTopSpanning
    (Y : Over (Spec (CommRingCat.of ℂ))) [Smooth Y.hom] [IsProjective Y.hom]
    [CompactSpace (ComplexPoint Y)] (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    {r : ℕ} (hr : 1 ≤ r)
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (hrank : ∀ x : Y.left, ∃ U : Y.left.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj E.obj.obj ≅
        SheafOfModules.free (ULift.{0} (Fin r))))
    [hsm : Smooth (projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom]
    [habs : SmoothOfRelativeDimension (d + (r - 1))
      (Over.mk ((projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom ≫ Y.hom)).hom]
    [ht2 : T2Space (ComplexPoint (Over.mk
      ((projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom ≫ Y.hom)))]
    [hsc : SecondCountableTopology (ComplexPoint (Over.mk
      ((projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom ≫ Y.hom)))] :
    let bundle := projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank
    let PT := Over.mk (bundle.1.hom ≫ Y.hom)
    let πOver : PT ⟶ Y := Over.homMk bundle.1.hom rfl
    let TD := TopCat.of (ComplexPoint PT)
    let TY := TopCat.of (ComplexPoint Y)
    let πTop : TD ⟶ TY := TopCat.ofHom (Point.continuousMap πOver)
    let p := invertibleSheafRationalHyperplane PT (d + (r - 1)) bundle.2
    (∀ n, 2 * d < n → ∀ x : TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) n, x = 0) →
    ∀ η : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * (d + (r - 1))),
    ∃ a : TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * d),
      (DirectSum.of (fun j => (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) (2 * (d + (r - 1))) η : OrdinaryCohomologyRing TD ℚ) =
        (DirectSum.of (fun j => (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) 2 p : OrdinaryCohomologyRing TD ℚ) ^ (r - 1) *
          DirectSum.of (fun j => (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) (2 * d) ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ)
            (k := ℚ) (M := ModuleCat.of ℚ ℚ) πTop (2 * d)).hom a) := by
  classical
  intro bundle PT πOver TD TY πTop p hv η
  by_cases h1 : r = 1
  · subst r
    have hL := E.obj.dual.isInvertible_iff_forall_rank_eq_one.mpr
      (fun x => (E.obj.rank_dual_apply x).trans (E.rank_apply x))
    let L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left := ⟨E.obj.dual.obj, hL⟩
    haveI : IsIso πOver.left := invertibleSheaf_projectiveBundleπ_isIso L
    haveI : IsIso πOver := Over.isIso_of_isIso_left πOver
    let j : TY ⟶ TD := TopCat.ofHom (Point.continuousMap (inv πOver))
    have hid : πTop ≫ j = 𝟙 TD := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro x
      change (x ≫ πOver) ≫ inv πOver = x
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    refine ⟨TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) j (2 * d) η, ?_⟩
    have hpow : ∀ x : OrdinaryCohomologyRing TD ℚ, x ^ (1 - 1 : ℕ) = 1 :=
      fun x => pow_zero x
    rw [hpow, one_mul]
    have he := TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℚ ℚ)
      (k := ℚ) (M := ModuleCat.of ℚ ℚ) πTop j (2 * d) η
    rw [hid, TopCat.singularCohomologyMap_id] at he
    exact congrArg (DirectSum.of (fun j => (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) (2 * d)) he
  have hRank : ∀ z : Y.left, ∃ U : Y.left.Opens, z ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj E.obj.obj ≅
        SheafOfModules.free (Fin r)) := by
    intro z
    obtain ⟨U, hz, e⟩ := hrank z
    exact ⟨U, hz, e.map fun i => i ≪≫ SheafOfModules.freeCongr Equiv.ulift⟩
  have hf := fun z : ComplexPoint Y =>
    @linesFiberModel Y.left Y.hom inferInstance inferInstance E.obj.obj E.obj.property d r
      inferInstance (by omega) hRank hrank (fun x => E.rank_apply x) z habs ht2 hsc
  obtain ⟨m, U, hOpen, hCover, hTriv⟩ :=
    finite_cover_of_fibre_charts (Point.continuousMap πOver)
      (TauCeti.ComplexProjectiveSpace (r - 1))
      (by
        let : E.obj.dual.obj.IsQuasicoherent :=
          E.obj.dual.obj.isQuasicoherent_of_isFiniteLocallyFree E.obj.dual.property
        exact projectiveBundle_trivialization_of_frame Y.hom E.obj.dual.obj E.obj.dual.property)
      (fun z => by obtain ⟨e, _⟩ := hf z; exact ⟨e⟩)
  exact linesTopSpanning πTop p d r (by omega) m U hOpen hCover hTriv hf hv η

end HodgeAtoms
