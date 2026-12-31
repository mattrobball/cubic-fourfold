module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import HodgeAtoms.Nodes.def.stack_layer.special_point_count
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.ResidueField
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_basis_o1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.closed_immersion_proj_base_change_very_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_component_degree_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.very_ample_component_map_degree_dichotomy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_contracted_component_log_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.polarization_total_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_euler_degree_sum_normalizations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.special_points
import HodgeAtoms.Nodes.def.stack_layer.genus_zero.pullback
import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Finiteness
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import Hironaka.Algebra.Proj.BaseChange

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace HodgeAtoms

/-- A Grothendieck projective morphism `q : V ⟶ S` admits an invertible sheaf `H` on `V` whose
pullback to every nonempty fibre over a field `K` is very ample over `K`. -/
theorem exists_fibrewiseVeryAmple_of_isGrothendieckProjective {S V : Scheme.{u}}
    (q : V ⟶ S) [IsGrothendieckProjective q] :
    ∃ H : InvertibleSheaf V,
      ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ S),
        Nonempty ↥(pullback q s) →
        letI : (pullback q s).Over (Spec (.of K)) := ⟨pullback.snd q s⟩
        IsVeryAmple K (pullback q s) ((InvertibleSheaf.pullback (pullback.fst q s)).obj H) := by
  classical
  obtain ⟨E, hEqc, hEft, i, hi_closed, hi_eq⟩ :=
    IsGrothendieckProjective.exists_isClosedImmersion (f := q)
  have : E.IsQuasicoherent := hEqc
  have : SheafOfModules.IsFiniteType.{u} E := hEft
  have : IsClosedImmersion i := hi_closed
  let D : QuasicoherentSheaf S := ⟨E, hEqc⟩
  let H : InvertibleSheaf V := (InvertibleSheaf.pullback i).obj (Stack.schemeTautologicalO1 D)
  refine ⟨H, fun K _ s hne => ?_⟩
  let : (pullback q s).Over (Spec (.of K)) := ⟨pullback.snd q s⟩
  have : Nonempty ↥(pullback q s) := hne
  let EK : (Spec (.of K)).Modules := (Scheme.Modules.pullback s).obj E
  have : EK.IsQuasicoherent := inferInstance
  have : EK.IsFiniteType := Scheme.Modules.isFiniteType_pullback s E
  let DK : QuasicoherentSheaf (Spec (.of K)) := ⟨EK, inferInstance⟩
  let f : EK.projectiveBundle ⟶ E.projectiveBundle :=
    @Scheme.Modules.projectiveBundleMap.{u} S (Spec (.of K)) s E EK hEqc inferInstance
      (𝟙 EK) inferInstance
  have hf_pb : IsPullback f EK.projectiveBundleπ E.projectiveBundleπ s :=
    Stack.projectiveBundleMap_ofIso_isPullback s E EK (Iso.refl EK)
  let iK : pullback q s ⟶ EK.projectiveBundle :=
    hf_pb.lift (pullback.fst q s ≫ i) (pullback.snd q s)
      (by rw [Category.assoc, hi_eq, pullback.condition])
  have hiK_fst : iK ≫ f = pullback.fst q s ≫ i := hf_pb.lift_fst _ _ _
  have hiK_snd : iK ≫ EK.projectiveBundleπ = pullback.snd q s := hf_pb.lift_snd _ _ _
  have hiK_pb : IsPullback (pullback.fst q s) iK i f :=
    IsPullback.of_bot (by rw [hiK_snd, hi_eq]; exact IsPullback.of_hasPullback q s)
      hiK_fst.symm hf_pb
  have : IsClosedImmersion iK := MorphismProperty.of_isPullback hiK_pb hi_closed
  -- Global sections of `EK` form a finite-dimensional vector space over `Γ(Spec K, ⊤) ≃+* K`.
  have hfinR : Module.Finite Γ(Spec (.of K), ⊤) Γ(EK, ⊤) :=
    Stacks.AlgebraicGeometry.moduleFinite_sections_on_affine EK ⊤ (isAffineOpen_top _)
  let eR : Γ(Spec (.of K), ⊤) ≃+* K := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  have hexBasis : ∀ {R : Type u} [CommRing R] (e : R ≃+* K) {M : Type u}
      [AddCommGroup M] [Module R M] [Module.Finite R M],
      ∃ r : ℕ, Nonempty (Module.Basis (ULift.{u} (Fin r)) R M) := by
    intro R _ e M _ _ hfinM
    let _modK : Module K M := Module.compHom M e.symm.toRingHom
    have hfinK : Module.Finite K M := by
      obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := R) (M := M)
      refine Module.Finite.of_fg_top ?_
      rw [Submodule.fg_iff_exists_fin_generating_family]
      refine ⟨n, f, ?_⟩
      ext x
      simp only [Submodule.mem_top, iff_true]
      have hx : x ∈ Submodule.span R (Set.range f) := by rw [hf]; trivial
      refine Submodule.span_induction (fun y hy => Submodule.subset_span hy)
        (Submodule.zero_mem _) (fun y z _ _ hy hz => Submodule.add_mem _ hy hz)
        (fun c y _ hy => ?_) hx
      have hc : c • y = (e c) • y := by
        change c • y = e.symm (e c) • y
        rw [e.symm_apply_apply]
      rw [hc]
      exact Submodule.smul_mem (Submodule.span K (Set.range f)) (e c) hy
    let bK := Module.finBasis K M
    let r : ℕ := Module.finrank K M
    refine ⟨r, ⟨Module.Basis.ofEquivFun
      { toFun := fun v i => e.symm (bK.repr v i.down)
        map_add' := fun v w => by ext i; simp
        map_smul' := fun a v => by
          ext i
          have hsmul : a • v = (e a) • v := by
            change a • v = e.symm (e a) • v
            rw [e.symm_apply_apply]
          change e.symm (bK.repr (a • v) i.down) = a * e.symm (bK.repr v i.down)
          rw [hsmul, LinearEquiv.map_smul]
          change e.symm (e a * bK.repr v i.down) = _
          rw [map_mul, e.symm_apply_apply]
        invFun := fun f => bK.repr.symm (Finsupp.equivFunOnFinite.symm fun j => e (f ⟨j⟩))
        left_inv := fun v => by
          apply bK.repr.injective
          ext j
          simp
        right_inv := fun f => by
          ext ⟨j⟩
          simp }⟩⟩
  obtain ⟨r, ⟨b⟩⟩ := hexBasis (M := Γ(EK, ⊤)) eR
  -- `r` cannot be `0`, because `pullback q s` is nonempty and maps into `EK.projectiveBundle`.
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    let b0 : Module.Basis (ULift.{u} (Fin 0)) Γ(Spec (.of K), ⊤) Γ(EK, ⊤) :=
      b.reindex (Equiv.ulift.trans ((finCongr hr_eq).trans Equiv.ulift.symm))
    let cmp0 := affineBundleBasisComparison (Spec (.of K)) EK (ULift.{u} (Fin 0)) b0
    let x0 : ↥(pullback q s) := Classical.arbitrary ↥(pullback q s)
    let y0 : Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 0)) Γ(Spec (.of K), ⊤)) :=
      cmp0.inv (iK x0)
    have htop := Proj.iSup_basicOpen_X_eq_top Γ(Spec (.of K), ⊤) (ULift.{u} (Fin 0))
    have hy0 : y0 ∈ ⨆ j : ULift.{u} (Fin 0),
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 0)) Γ(Spec (.of K), ⊤))
          (MvPolynomial.X j) := by
      rw [htop]; trivial
    obtain ⟨j, _⟩ := TopologicalSpace.Opens.mem_iSup.mp hy0
    exact Fin.elim0 j.down
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr_pos)
  let bN : Module.Basis (ULift.{u} (Fin (N + 1))) Γ(Spec (.of K), ⊤) Γ(EK, ⊤) :=
    b.reindex (Equiv.ulift.trans ((finCongr hN).trans Equiv.ulift.symm))
  -- Identify `EK.projectiveBundle` with `Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)`.
  let cmpAff := affineBundleBasisComparison (Spec (.of K)) EK (ULift.{u} (Fin (N + 1))) bN
  let ePoly : MvPolynomial (Fin (N + 1)) K ≃+*
      MvPolynomial (ULift.{u} (Fin (N + 1))) Γ(Spec (.of K), ⊤) :=
    (MvPolynomial.renameEquiv K (Equiv.ulift : ULift.{u} (Fin (N + 1)) ≃ Fin (N + 1)).symm).toRingEquiv.trans
      (MvPolynomial.mapEquiv (ULift.{u} (Fin (N + 1))) eR.symm)
  let fPoly : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K →+*ᵍ
      MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (N + 1))) Γ(Spec (.of K), ⊤) :=
    { toRingHom := ePoly.toRingHom
      map_mem := fun {d} {p} hp => by
        show (MvPolynomial.map eR.symm.toRingHom
          (MvPolynomial.rename (Equiv.ulift.symm) p)).IsHomogeneous d
        exact MvPolynomial.IsHomogeneous.map (hp.rename_isHomogeneous) eR.symm.toRingHom }
  let gPoly : MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (N + 1))) Γ(Spec (.of K), ⊤) →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K :=
    { toRingHom := ePoly.symm.toRingHom
      map_mem := fun {d} {p} hp => by
        show (MvPolynomial.rename Equiv.ulift
          (MvPolynomial.map eR.toRingHom p)).IsHomogeneous d
        exact (MvPolynomial.IsHomogeneous.map hp eR.toRingHom).rename_isHomogeneous }
  have hfPoly_irrel : HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (N + 1))) Γ(Spec (.of K), ⊤)) ≤
      HomogeneousIdeal.map fPoly
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)) :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective fPoly ePoly.surjective
  let isoPoly : Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (N + 1)))
        Γ(Spec (.of K), ⊤)) ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) :=
    Proj.mapIso fPoly gPoly ePoly.apply_symm_apply ePoly.symm_apply_apply
  have hisoPoly_hom : isoPoly.hom = Proj.map fPoly hfPoly_irrel :=
    Proj.mapIso_hom fPoly gPoly ePoly.apply_symm_apply ePoly.symm_apply_apply
  let j : pullback q s ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) :=
    iK ≫ cmpAff.inv ≫ isoPoly.hom
  have : IsClosedImmersion j := inferInstance
  -- Check that `j` lies over `Spec K`.
  have hj_over : j ≫ Proj.projToSpec (Fin (N + 1)) K = pullback.snd q s := by
    have hpoly_toSpec : isoPoly.hom ≫ Proj.projToSpec (Fin (N + 1)) K =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (N + 1)))
          Γ(Spec (.of K), ⊤)) ≫
          Spec.map (Scheme.ΓSpecIso (.of K)).inv := by
      rw [hisoPoly_hom, Proj.projToSpec, Proj.toSpecCoeff_def, Category.assoc]
      rw [Proj.map_toSpecZero_assoc fPoly hfPoly_irrel]
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 2
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      apply Subtype.ext
      change ePoly (MvPolynomial.C c) = MvPolynomial.C (eR.symm c)
      simp [ePoly]
    have haff_toSpec : cmpAff.hom ≫ EK.projectiveBundleπ =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (N + 1)))
          Γ(Spec (.of K), ⊤)) ≫
          Spec.map (Scheme.ΓSpecIso (.of K)).inv := by
      have h1 := affineBundleBasisComparison_hom_comp_projectiveBundleπ EK
        (ULift.{u} (Fin (N + 1))) bN
      have h2 : (affineOpens_isAffineOpen
            (⟨⊤, isAffineOpen_top (Spec (.of K))⟩ : (Spec (.of K)).affineOpens)).isoSpec.inv ≫
          (⊤ : (Spec (.of K)).Opens).ι =
          Spec.map (Scheme.ΓSpecIso (.of K)).inv := by
        change (isAffineOpen_top (Spec (.of K))).fromSpec = _
        rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec]
        rfl
      rw [h1, h2]
    have hinv_toSpec : cmpAff.inv ≫ isoPoly.hom ≫ Proj.projToSpec (Fin (N + 1)) K =
        EK.projectiveBundleπ := by
      rw [hpoly_toSpec, ← haff_toSpec, Iso.inv_hom_id_assoc]
    calc j ≫ Proj.projToSpec (Fin (N + 1)) K
        = iK ≫ cmpAff.inv ≫ isoPoly.hom ≫ Proj.projToSpec (Fin (N + 1)) K := by
            simp only [j, Category.assoc]
      _ = iK ≫ EK.projectiveBundleπ := by rw [hinv_toSpec]
      _ = pullback.snd q s := hiK_snd
  -- Identify `((pullback.fst q s)^* H).obj` with `(𝟙 _ ≫ j)^* O(1)`.
  have hL_iso : Nonempty (((InvertibleSheaf.pullback (pullback.fst q s)).obj H).obj ≅
      (Scheme.Modules.pullback (𝟙 (pullback q s) ≫ j)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1)) := by
    have eBC : (InvertibleSheaf.pullback f).obj (Stack.schemeTautologicalO1 D) ≅
        Stack.schemeTautologicalO1 DK :=
      Stack.schemeTautologicalO1BaseChange s D DK (Iso.refl EK)
    obtain ⟨eAff⟩ := affineBundleBasisComparison_pullback_schemeTautologicalO1 EK
      (ULift.{u} (Fin (N + 1))) bN
    have ePolyTwist : (Scheme.Modules.pullback isoPoly.hom).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1) ≅
        Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (N + 1)))
          Γ(Spec (.of K), ⊤)) 1 :=
      (Scheme.Modules.pullbackCongr hisoPoly_hom).app _ ≪≫
        Proj.pullbackTwistingSheafIso fPoly hfPoly_irrel
          (fun a : Fin (N + 1) => (MvPolynomial.X a : MvPolynomial (Fin (N + 1)) K))
          (fun a => MvPolynomial.X_mem_homogeneousSubmodule a)
          (Proj.iSup_basicOpen_eq_top _ MvPolynomial.X
            (MvPolynomial.irrelevant_eq_span_X (Fin (N + 1)) K).le) 1
    have e1 : ((InvertibleSheaf.pullback (pullback.fst q s)).obj H).obj ≅
        (Scheme.Modules.pullback (pullback.fst q s ≫ i)).obj
          (Stack.schemeTautologicalO1 D).obj :=
      (Scheme.Modules.pullbackComp (pullback.fst q s) i).app _
    have e2 : (Scheme.Modules.pullback (pullback.fst q s ≫ i)).obj
          (Stack.schemeTautologicalO1 D).obj ≅
        (Scheme.Modules.pullback iK).obj
          ((Scheme.Modules.pullback f).obj (Stack.schemeTautologicalO1 D).obj) :=
      (Scheme.Modules.pullbackCongr hiK_fst.symm).app _ ≪≫
        (Scheme.Modules.pullbackComp iK f).symm.app _
    have e3 : (Scheme.Modules.pullback iK).obj
          ((Scheme.Modules.pullback f).obj (Stack.schemeTautologicalO1 D).obj) ≅
        (Scheme.Modules.pullback iK).obj (Stack.schemeTautologicalO1 DK).obj :=
      (Scheme.Modules.pullback iK).mapIso ((ObjectProperty.ι _).mapIso eBC)
    have e4 : (Stack.schemeTautologicalO1 DK).obj ≅
        (Scheme.Modules.pullback (cmpAff.inv ≫ isoPoly.hom)).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1) := by
      have e4a : (Stack.schemeTautologicalO1 DK).obj ≅
          (Scheme.Modules.pullback cmpAff.inv).obj
            ((Scheme.Modules.pullback cmpAff.hom).obj (Stack.schemeTautologicalO1 DK).obj) :=
        ((Scheme.Modules.pullbackId _).app _).symm ≪≫
          (Scheme.Modules.pullbackCongr cmpAff.inv_hom_id.symm).app _ ≪≫
          (Scheme.Modules.pullbackComp cmpAff.inv cmpAff.hom).symm.app _
      exact e4a ≪≫ (Scheme.Modules.pullback cmpAff.inv).mapIso (eAff ≪≫ ePolyTwist.symm) ≪≫
        (Scheme.Modules.pullbackComp cmpAff.inv isoPoly.hom).app _
    have e5 : (Scheme.Modules.pullback iK).obj
          ((Scheme.Modules.pullback (cmpAff.inv ≫ isoPoly.hom)).obj
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1)) ≅
        (Scheme.Modules.pullback (𝟙 (pullback q s) ≫ j)).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1) :=
      (Scheme.Modules.pullbackComp iK (cmpAff.inv ≫ isoPoly.hom)).app _ ≪≫
        (Scheme.Modules.pullbackCongr (by simp [j])).app _
    exact ⟨e1 ≪≫ e2 ≪≫ e3 ≪≫ (Scheme.Modules.pullback iK).mapIso e4 ≪≫ e5⟩
  exact closedImmersion_proj_baseChange_isVeryAmple (R := K) (K := K)
    (𝟙 (Spec (.of K))) N j hj_over (𝟙 (pullback q s)) (IsPullback.of_id_fst)
    ((InvertibleSheaf.pullback (pullback.fst q s)).obj H) hL_iso

/-- **Degrees of the forgotten-mark polarization on geometric fibres.** Let `F` be a stable
genus-zero `(n + 1)`-pointed prestable map over `S` to `q : V ⟶ S` in the stable range, and let
`H` be an invertible sheaf on `V` whose pullback to every nonempty geometric fibre of `q` is very
ample. Let `F° = F.reindex Fin.castSuccEmb` and `L = stableMapPolarization F°.curve F°.map H`.
Then on every geometric fibre over `s : Spec K ⟶ S`:
(i) `L_s` has nonnegative degree on the normalization of every irreducible component `v`;
(ii) that degree is zero iff `v` is contracted by `F_s`, contains the last marking point, and has
special-point count `3` on `F_s`;
(iii) at most one irreducible component satisfies (ii);
(iv) `L_s` has total degree at least `1`. -/
theorem forgotten_polarization_degrees {S V : Scheme.{u}} (q : V ⟶ S) (n : ℕ)
    (F : PrestableMap q (n + 1)) (hF : PrestableMap.IsStableMap F)
    (hg : Stack.GenusZero F.curve.toBase)
    (hstableRange : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      3 ≤ n ∨ ¬ (Set.range (F.pullback s).map).Subsingleton)
    (H : InvertibleSheaf V)
    (hH : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      Nonempty ↥(pullback q s) →
      letI : (pullback q s).Over (Spec (.of K)) := ⟨pullback.snd q s⟩
      IsVeryAmple K (pullback q s) ((InvertibleSheaf.pullback (pullback.fst q s)).obj H)) :
    let F0 := F.reindex Fin.castSuccEmb
    let π := F0.curve.toBase
    let L := stableMapPolarization F0.curve F0.map H
    (∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback (pullback.fst π s)).obj L))) ∧
    (∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        (let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
         let ν := g.fromNormalization
         letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
         InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
           ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)) = 0) ↔
        ∃ (hE : (F.pullback s).IsContractedComponent v),
          {(F.pullback s).curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ v ∧
          specialPointCount (F.pullback s).curve hE.mem_irreducibleComponents.1.genericPoint = 3) ∧
    (∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      ∀ (v₁ v₂ : Set ↥(pullback π s))
        (hE₁ : (F.pullback s).IsContractedComponent v₁)
        (hE₂ : (F.pullback s).IsContractedComponent v₂),
        {(F.pullback s).curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ v₁ →
        specialPointCount (F.pullback s).curve hE₁.mem_irreducibleComponents.1.genericPoint = 3 →
        {(F.pullback s).curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ v₂ →
        specialPointCount (F.pullback s).curve hE₂.mem_irreducibleComponents.1.genericPoint = 3 →
        v₁ = v₂) ∧
    (∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
      1 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)) := by
  classical
  dsimp only
  let F0 := F.reindex Fin.castSuccEmb
  let π := F0.curve.toBase
  let L := stableMapPolarization F0.curve F0.map H
  -- Helper: on any geometric fibre `s : Spec K ⟶ S`, compare `L_s` to the fibre polarization
  -- `stableMapPolarization F0s.curve F0s.map Hs`.
  have hFibreSetup : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      let Fs := F.pullback s
      let F0s := F0.pullback s
      let Vs := pullback q s
      let : Vs.Over (Spec (.of K)) := ⟨pullback.snd q s⟩
      let Hs : InvertibleSheaf Vs := (InvertibleSheaf.pullback (pullback.fst q s)).obj H
      IsVeryAmple K Vs Hs ∧
      Stack.GenusZero F0s.curve.toBase ∧
      Nonempty ((InvertibleSheaf.pullback (pullback.fst π s)).obj L ≅
        stableMapPolarization F0s.curve F0s.map Hs) := by
    intro K _ _ s
    dsimp only
    let Fs := F.pullback s
    let F0s := F0.pullback s
    let Vs := pullback q s
    let : Vs.Over (Spec (.of K)) := ⟨pullback.snd q s⟩
    let Hs : InvertibleSheaf Vs := (InvertibleSheaf.pullback (pullback.fst q s)).obj H
    have hneVs : Nonempty Vs :=
      ⟨Fs.map (Fs.curve.marking (Fin.last n) (IsLocalRing.closedPoint K))⟩
    have hHs : IsVeryAmple K Vs Hs := hH K s hneVs
    have hg0s : Stack.GenusZero F0s.curve.toBase :=
      hg.of_isPullback (IsPullback.of_hasPullback F.curve.toBase s)
    have h1 : (InvertibleSheaf.pullback (pullback.fst π s)).obj L ≅
        stableMapPolarization F0s.curve (pullback.fst π s ≫ F0.map) H :=
      Stack.stableMapPolarizationPullbackIso F0.curve F0s.curve
        (IsPullback.of_hasPullback π s)
        (fun i => PointedPrestableFamily.pullback_marking_fst F0.curve s i)
        rfl H
    have h2 : stableMapPolarization F0s.curve F0s.map Hs ≅
        stableMapPolarization F0s.curve (pullback.fst π s ≫ F0.map) H := by
      dsimp only [stableMapPolarization]
      refine InvertibleSheaf.tensorProductCongrRight ?_
      let H₃ := InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
      have hHs3 : InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct Hs Hs) Hs ≅
          (InvertibleSheaf.pullback (pullback.fst q s)).obj H₃ :=
        (InvertibleSheaf.tensorProductCongrLeft
          (InvertibleSheaf.pullbackTensorProductIso (pullback.fst q s) H H).symm) ≪≫
          (InvertibleSheaf.pullbackTensorProductIso (pullback.fst q s)
            (InvertibleSheaf.tensorProduct H H) H).symm
      have hf0s_eq : F0s.map ≫ pullback.fst q s = pullback.fst π s ≫ F0.map :=
        F0.pullback_map_fst s
      let ePull3 : ((InvertibleSheaf.pullback F0s.map).obj
          ((InvertibleSheaf.pullback (pullback.fst q s)).obj H₃)).obj ≅
          ((InvertibleSheaf.pullback (pullback.fst π s ≫ F0.map)).obj H₃).obj :=
        (Scheme.Modules.pullbackComp F0s.map (pullback.fst q s)).app H₃.obj ≪≫
          (Scheme.Modules.pullbackCongr hf0s_eq).app H₃.obj
      let ePull3Inv : (InvertibleSheaf.pullback F0s.map).obj
          ((InvertibleSheaf.pullback (pullback.fst q s)).obj H₃) ≅
          (InvertibleSheaf.pullback (pullback.fst π s ≫ F0.map)).obj H₃ :=
        { hom := ObjectProperty.homMk ePull3.hom
          inv := ObjectProperty.homMk ePull3.inv
          hom_inv_id := by apply ObjectProperty.hom_ext; exact ePull3.hom_inv_id
          inv_hom_id := by apply ObjectProperty.hom_ext; exact ePull3.inv_hom_id }
      exact ((InvertibleSheaf.pullback F0s.map).mapIso hHs3) ≪≫ ePull3Inv
    exact ⟨hHs, hg0s, ⟨h1 ≪≫ h2.symm⟩⟩
  -- Helper: compute `a_v` and compare `specialPointCount` on `F0s` vs `Fs` for any component `v`.
  have hCompAnalysis : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
      (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
      let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
      let a_v := InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
        ((InvertibleSheaf.pullback (pullback.fst π s)).obj L))
      0 ≤ a_v ∧
      (a_v = 0 ↔
        ∃ (hE : (F.pullback s).IsContractedComponent v),
          {(F.pullback s).curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ v ∧
          specialPointCount (F.pullback s).curve hE.mem_irreducibleComponents.1.genericPoint = 3) := by
    intro K _ _ s v hv
    dsimp only
    obtain ⟨hHs, hg0s, ⟨ePol⟩⟩ := hFibreSetup K s
    let Fs := F.pullback s
    let F0s := F0.pullback s
    let Vs := pullback q s
    let : Vs.Over (Spec (.of K)) := ⟨pullback.snd q s⟩
    let Hs : InvertibleSheaf Vs := (InvertibleSheaf.pullback (pullback.fst q s)).obj H
    let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    let : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
    have hEqA : InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)) =
        InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
          (stableMapPolarization F0s.curve F0s.map Hs)) :=
      InvertibleSheaf.eulerDegree_congr K
        ((ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback ν).mapIso ePol))
    have hform : InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
          (stableMapPolarization F0s.curve F0s.map Hs)) =
        -2 + (specialPointCount F0s.curve hv.1.genericPoint : ℤ) +
          3 * InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (ν ≫ F0s.map)).obj Hs) :=
      stableMapPolarization_componentDegree_formula n F0s.curve F0s.map Hs hg0s v hv
    have hEqA' : InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)) =
        -2 + (specialPointCount F0s.curve hv.1.genericPoint : ℤ) +
          3 * InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (ν ≫ F0s.map)).obj Hs) :=
      hEqA.trans hform
    rw [hEqA']
    have hdich : ((⟨F0s.curve, F0s.map, F0s.w⟩ : PrestableMap (Vs ↘ Spec (.of K)) n).IsContractedComponent v ∧
          InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (ν ≫ F0s.map)).obj Hs) = 0) ∨
        (¬ (⟨F0s.curve, F0s.map, F0s.w⟩ : PrestableMap (Vs ↘ Spec (.of K)) n).IsContractedComponent v ∧
          1 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (ν ≫ F0s.map)).obj Hs)) :=
      veryAmple_componentMap_degree_dichotomy n F0s.curve F0s.map F0s.w Hs hHs v hv
    -- `F0s` and `Fs` have the same total space and map, so `IsContractedComponent` agrees.
    have hContrIff : (⟨F0s.curve, F0s.map, F0s.w⟩ : PrestableMap (Vs ↘ Spec (.of K)) n).IsContractedComponent v ↔
        Fs.IsContractedComponent v :=
      ⟨fun h => (PrestableMap.isContractedComponent_iff Fs).2
          ⟨h.mem_irreducibleComponents, h.subsingleton_image⟩,
        fun h => (PrestableMap.isContractedComponent_iff _).2
          ⟨h.mem_irreducibleComponents, h.subsingleton_image⟩⟩
    rcases hdich with ⟨hC0, hd0⟩ | ⟨hNC0, hd1⟩
    · have hCF : Fs.IsContractedComponent v := hContrIff.mp hC0
      rw [hd0, mul_zero, add_zero]
      have hStabFs : PrestableMap.IsStableMap Fs := hF.pullback s
      have hgFs : Stack.GenusZero Fs.curve.toBase := hg0s
      have hlogF := stableContractedComponent_logDegree_pos (n + 1) Fs.curve Fs.map Fs.w hgFs
        hStabFs v hv hCF
      dsimp only at hlogF
      have hspF_ge3 : 3 ≤ specialPointCount Fs.curve hv.1.genericPoint := by
        change 1 ≤ -2 + (specialPointCount Fs.curve hv.1.genericPoint : ℤ) at hlogF
        omega
      -- Relate `specialPointCount F0s.curve` and `specialPointCount Fs.curve` using `D1`.
      have : IsLocallyNoetherian (Spec (.of K)) :=
        inferInstanceAs (IsLocallyNoetherian (Spec (.of K)))
      have : IsLocallyNoetherian Fs.curve.total :=
        LocallyOfFiniteType.isLocallyNoetherian Fs.curve.toBase
      have : CompactSpace Fs.curve.total :=
        QuasiCompact.compactSpace_of_compactSpace Fs.curve.toBase
      have : AlgebraicGeometry.IsNoetherian Fs.curve.total := ⟨⟩
      have : IsLocallyNoetherian F0s.curve.total :=
        LocallyOfFiniteType.isLocallyNoetherian F0s.curve.toBase
      have : CompactSpace F0s.curve.total :=
        QuasiCompact.compactSpace_of_compactSpace F0s.curve.toBase
      have : AlgebraicGeometry.IsNoetherian F0s.curve.total := ⟨⟩
      have hX0 : Subsingleton (Scheme.Modules.Cohomology
          (SheafOfModules.unit Fs.curve.total.ringCatSheaf) 1) :=
        Stack.A0 Fs.curve.toBase hgFs
      have hspF_eq := Stack.specialPointCount_eq_ncard_of_component (C := Fs.curve) hX0 hv
      have hsp0_eq := Stack.specialPointCount_eq_ncard_of_component (C := F0s.curve) hX0 hv
      obtain ⟨hD1_eq, hD1_notMem⟩ := Stack.D1 Fs.curve v
      let m : Fs.curve.total := Fs.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)
      have hfin0 : {y : F0s.curve.total |
            y ∈ v ∧ (y ∉ F0s.curve.toBase.smoothLocus ∨
              ∃ i, y ∈ Set.range (F0s.curve.marking i))}.Finite := by
        have hfinC : ((F0s.curve.toBase.smoothLocus : Set F0s.curve.total)ᶜ).Finite :=
          Scheme.finite_compl_smoothLocus F0s.curve.total
            F0s.curve.prestableFamily.atWorstNodalOfRelativeDimensionOne
        have hfinM : (⋃ i : Fin n, Set.range (F0s.curve.marking i)).Finite :=
          Set.finite_iUnion fun i => Set.finite_range _
        refine (hfinC.union hfinM).subset ?_
        rintro y ⟨_, hns | ⟨i, hi⟩⟩
        · exact Or.inl hns
        · exact Or.inr (Set.mem_iUnion_of_mem i hi)
      by_cases hm : m ∈ v
      · have hset_eq :
            {y : Fs.curve.total |
              y ∈ v ∧ (y ∉ Fs.curve.toBase.smoothLocus ∨
                ∃ i, y ∈ Set.range (Fs.curve.marking i))} =
            insert m {y : F0s.curve.total |
              y ∈ v ∧ (y ∉ F0s.curve.toBase.smoothLocus ∨
                ∃ i, y ∈ Set.range (F0s.curve.marking i))} := by
          ext y
          constructor
          · intro hy
            rcases (Set.ext_iff.mp hD1_eq y).mp hy with h1 | ⟨_, h2⟩
            · exact Or.inr h1
            · exact Or.inl (Set.mem_singleton_iff.mp h2)
          · rintro (rfl | h1)
            · exact (Set.ext_iff.mp hD1_eq m).mpr (Or.inr ⟨hm, rfl⟩)
            · exact (Set.ext_iff.mp hD1_eq y).mpr (Or.inl h1)
        have hcard : specialPointCount Fs.curve hv.1.genericPoint =
            specialPointCount F0s.curve hv.1.genericPoint + 1 :=
          hspF_eq.trans ((congrArg Set.ncard hset_eq).trans
            ((Set.ncard_insert_of_notMem hD1_notMem hfin0).trans (congrArg (· + 1) hsp0_eq.symm)))
        refine ⟨by omega, ?_⟩
        constructor
        · intro hzero
          refine ⟨hCF, Set.singleton_subset_iff.mpr hm, ?_⟩
          change specialPointCount Fs.curve hv.1.genericPoint = 3
          omega
        · rintro ⟨hE, _, h3⟩
          change specialPointCount Fs.curve hv.1.genericPoint = 3 at h3
          omega
      · have hset_eq :
            {y : Fs.curve.total |
              y ∈ v ∧ (y ∉ Fs.curve.toBase.smoothLocus ∨
                ∃ i, y ∈ Set.range (Fs.curve.marking i))} =
            {y : F0s.curve.total |
              y ∈ v ∧ (y ∉ F0s.curve.toBase.smoothLocus ∨
                ∃ i, y ∈ Set.range (F0s.curve.marking i))} := by
          ext y
          constructor
          · intro hy
            rcases (Set.ext_iff.mp hD1_eq y).mp hy with h1 | ⟨hyv, h2⟩
            · exact h1
            · have hyEq : y = m := Set.mem_singleton_iff.mp h2
              exact absurd (hyEq ▸ hyv) hm
          · intro hy
            exact (Set.ext_iff.mp hD1_eq y).mpr (Or.inl hy)
        have hcard : specialPointCount Fs.curve hv.1.genericPoint =
            specialPointCount F0s.curve hv.1.genericPoint :=
          hspF_eq.trans ((congrArg Set.ncard hset_eq).trans hsp0_eq.symm)
        refine ⟨by omega, ?_⟩
        constructor
        · intro hzero
          omega
        · rintro ⟨_, hmsub, _⟩
          exact absurd (Set.singleton_subset_iff.mp hmsub) hm
    · have hNCF : ¬ Fs.IsContractedComponent v := fun h => hNC0 (hContrIff.mpr h)
      have hs0 : (0 : ℤ) ≤ (specialPointCount F0s.curve hv.1.genericPoint : ℤ) :=
        Int.natCast_nonneg _
      refine ⟨by omega, ?_⟩
      constructor
      · intro hzero; omega
      · rintro ⟨hCF, _, _⟩; exact absurd hCF hNCF
  refine ⟨fun K _ _ s v hv => (hCompAnalysis K s v hv).1,
    fun K _ _ s v hv => (hCompAnalysis K s v hv).2,
    fun K _ _ s v₁ v₂ hE₁ hE₂ hm₁ _ hm₂ _ => ?_,
    fun K _ _ s => ?_⟩
  · -- (iii) At most one irreducible component contains the smooth point `x_{n+1}(s)`.
    let Fs := F.pullback s
    let m : Fs.curve.total := Fs.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)
    have hsm : m ∈ Fs.curve.toBase.smoothLocus :=
      Fs.curve.range_marking_subset_smoothLocus (Fin.last n) ⟨IsLocalRing.closedPoint K, rfl⟩
    exact Stack.eq_of_mem_smoothLocus_irreducibleComponents Fs.curve.toBase hsm
      hE₁.mem_irreducibleComponents hE₂.mem_irreducibleComponents
      (Set.singleton_subset_iff.mp hm₁) (Set.singleton_subset_iff.mp hm₂)
  · -- (iv) Total degree of `L_s` is at least `1`.
    obtain ⟨hHs, hg0s, ⟨ePol⟩⟩ := hFibreSetup K s
    let Fs := F.pullback s
    let F0s := F0.pullback s
    let Vs := pullback q s
    let : Vs.Over (Spec (.of K)) := ⟨pullback.snd q s⟩
    let : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
    let Hs : InvertibleSheaf Vs := (InvertibleSheaf.pullback (pullback.fst q s)).obj H
    have hEqTot : InvertibleSheaf.eulerDegree K
          ((InvertibleSheaf.pullback (pullback.fst π s)).obj L) =
        InvertibleSheaf.eulerDegree K (stableMapPolarization F0s.curve F0s.map Hs) :=
      InvertibleSheaf.eulerDegree_congr K ((ObjectProperty.ι _).mapIso ePol)
    rw [hEqTot]
    -- Write the degree of `F0s` against `Hs` as a sum over irreducible components.
    have : IsLocallyNoetherian (Spec (.of K)) :=
      inferInstanceAs (IsLocallyNoetherian (Spec (.of K)))
    have : IsLocallyNoetherian F0s.curve.total :=
      LocallyOfFiniteType.isLocallyNoetherian F0s.curve.toBase
    have : CompactSpace F0s.curve.total :=
      QuasiCompact.compactSpace_of_compactSpace F0s.curve.toBase
    have : AlgebraicGeometry.IsNoetherian F0s.curve.total := ⟨⟩
    let : Finite (irreducibleComponents F0s.curve.total) :=
      finite_irreducibleComponents_of_isNoetherian
    let : Fintype (irreducibleComponents F0s.curve.total) :=
      Fintype.ofFinite (irreducibleComponents F0s.curve.total)
    have hdeg_sum : PrestableMap.degree K F0s (LineBundleClass.mk Hs) =
        ∑ w : irreducibleComponents F0s.curve.total,
          let g := F0s.curve.total.fromSpecResidueField w.property.1.genericPoint
          let ν := g.fromNormalization
          letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ F0s.curve.toBase⟩
          InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (ν ≫ F0s.map)).obj Hs) := by
      have h1 : PrestableMap.degree K F0s (LineBundleClass.mk Hs) =
          InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback F0s.map).obj Hs) := by
        rw [PrestableMap.degree_def, LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
      rw [h1]
      have hsum := nodal_euler_degree_sum_normalizations K F0s.curve.total F0s.curve.toBase
        ((InvertibleSheaf.pullback F0s.map).obj Hs)
      refine hsum.trans (Finset.sum_congr rfl fun w _ => ?_)
      let g := F0s.curve.total.fromSpecResidueField w.property.1.genericPoint
      let ν := g.fromNormalization
      let : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ F0s.curve.toBase⟩
      exact InvertibleSheaf.eulerDegree_congr K
        ((Scheme.Modules.pullbackComp ν F0s.map).app Hs.obj)
    have hterm_nonneg : ∀ w : irreducibleComponents F0s.curve.total,
        let g := F0s.curve.total.fromSpecResidueField w.property.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ F0s.curve.toBase⟩
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (ν ≫ F0s.map)).obj Hs) := by
      intro w
      rcases veryAmple_componentMap_degree_dichotomy n F0s.curve F0s.map F0s.w Hs hHs w.1 w.2
        with ⟨_, hd0⟩ | ⟨_, hd1⟩
      · dsimp only at hd0 ⊢; omega
      · dsimp only at hd1 ⊢; omega
    have hdeg_nonneg : 0 ≤ PrestableMap.degree K F0s (LineBundleClass.mk Hs) := by
      rw [hdeg_sum]
      exact Finset.sum_nonneg fun w _ => hterm_nonneg w
    let d : ℕ := (PrestableMap.degree K F0s (LineBundleClass.mk Hs)).toNat
    have hd_eq : PrestableMap.degree K F0s (LineBundleClass.mk Hs) = (d : ℤ) :=
      (Int.toNat_of_nonneg hdeg_nonneg).symm
    have h3dn : 3 ≤ 3 * d + n := by
      rcases hstableRange K s with hn3 | hnc
      · omega
      · -- Some irreducible component is not contracted, so `d ≥ 1`.
        have hexNC : ∃ w : irreducibleComponents F0s.curve.total, ¬ Fs.IsContractedComponent w.1 := by
          by_contra hall
          push Not at hall
          apply hnc
          -- Every component maps to a single point; since `F0s.curve.total` is connected,
          -- `Fs.map` is constant on the whole curve.
          have hconn : ConnectedSpace F0s.curve.total :=
            GeometricallyConnected.connectedSpace_of_subsingleton (f := F0s.curve.toBase)
          obtain ⟨x₀⟩ : Nonempty F0s.curve.total :=
            ⟨Fs.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)⟩
          let y₀ : Vs := Fs.map x₀
          let A : Set F0s.curve.total := {x | Fs.map x = y₀}
          have hA_eq : A = ⋃₀ {v ∈ irreducibleComponents F0s.curve.total | Fs.map '' v ⊆ {y₀}} := by
            ext x
            constructor
            · intro hx
              have hcomp : irreducibleComponent x ∈ irreducibleComponents F0s.curve.total :=
                irreducibleComponent_mem_irreducibleComponents x
              refine Set.mem_sUnion.mpr ⟨irreducibleComponent x, ⟨hcomp, ?_⟩, mem_irreducibleComponent⟩
              rintro _ ⟨z, hz, rfl⟩
              have hsub := (hall ⟨irreducibleComponent x, hcomp⟩).subsingleton_image
                ⟨z, hz, rfl⟩ ⟨x, mem_irreducibleComponent, rfl⟩
              exact Set.mem_singleton_iff.mpr (hsub.trans hx)
            · rintro ⟨v, ⟨_, hv⟩, hxv⟩
              exact Set.mem_singleton_iff.mp (hv ⟨x, hxv, rfl⟩)
          have hAc_eq : Aᶜ = ⋃₀ {v ∈ irreducibleComponents F0s.curve.total | ¬ Fs.map '' v ⊆ {y₀}} := by
            ext x
            constructor
            · intro hx
              have hcomp : irreducibleComponent x ∈ irreducibleComponents F0s.curve.total :=
                irreducibleComponent_mem_irreducibleComponents x
              refine Set.mem_sUnion.mpr ⟨irreducibleComponent x, ⟨hcomp, ?_⟩, mem_irreducibleComponent⟩
              intro hsub
              exact hx (Set.mem_singleton_iff.mp (hsub ⟨x, mem_irreducibleComponent, rfl⟩))
            · rintro ⟨v, ⟨hv, hvnot⟩, hxv⟩ hxy
              apply hvnot
              rintro _ ⟨z, hz, rfl⟩
              have hsub := (hall ⟨v, hv⟩).subsingleton_image ⟨z, hz, rfl⟩ ⟨x, hxv, rfl⟩
              exact Set.mem_singleton_iff.mpr (hsub.trans hxy)
          have hA_closed : IsClosed A := by
            rw [hA_eq]
            exact (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset
              (Set.sep_subset (irreducibleComponents F0s.curve.total) _)).isClosed_sUnion
              fun v hv => isClosed_of_mem_irreducibleComponents v hv.1
          have hAc_closed : IsClosed Aᶜ := by
            rw [hAc_eq]
            exact (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset
              (Set.sep_subset (irreducibleComponents F0s.curve.total) _)).isClosed_sUnion
              fun v hv => isClosed_of_mem_irreducibleComponents v hv.1
          have hA_clopen : IsClopen A := ⟨hA_closed, isClosed_compl_iff.mp hAc_closed⟩
          have hA_univ : A = Set.univ :=
            hA_clopen.eq_univ ⟨x₀, rfl⟩
          rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
          have ha : Fs.map a = y₀ := by
            have : a ∈ A := by rw [hA_univ]; trivial
            exact this
          have hb : Fs.map b = y₀ := by
            have : b ∈ A := by rw [hA_univ]; trivial
            exact this
          exact ha.trans hb.symm
        obtain ⟨w₀, hw₀⟩ := hexNC
        have hd_w0 : 1 ≤
            (let g := F0s.curve.total.fromSpecResidueField w₀.property.1.genericPoint
             let ν := g.fromNormalization
             letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ F0s.curve.toBase⟩
             InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (ν ≫ F0s.map)).obj Hs)) := by
          rcases veryAmple_componentMap_degree_dichotomy n F0s.curve F0s.map F0s.w Hs hHs w₀.1 w₀.2
            with ⟨hC0, _⟩ | ⟨_, hd1⟩
          · exact absurd ((PrestableMap.isContractedComponent_iff Fs).2
              ⟨hC0.mem_irreducibleComponents, hC0.subsingleton_image⟩) hw₀
          · exact hd1
        have hdeg_ge1 : 1 ≤ PrestableMap.degree K F0s (LineBundleClass.mk Hs) := by
          rw [hdeg_sum]
          have hle := Finset.single_le_sum (f := fun w : irreducibleComponents F0s.curve.total =>
              let g := F0s.curve.total.fromSpecResidueField w.property.1.genericPoint
              let ν := g.fromNormalization
              letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ F0s.curve.toBase⟩
              InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (ν ≫ F0s.map)).obj Hs))
            (fun w _ => hterm_nonneg w) (Finset.mem_univ w₀)
          exact hd_w0.trans hle
        omega
    let e : ℕ := 3 * d + n - 2
    have hformula : e + 2 = 3 * d + n := by omega
    have heq := stableMapPolarization_eulerDegree_eq n d e F0s.curve F0s.map F0s.w Hs hd_eq
      hformula hg0s
    rw [heq]
    omega

/-- Combined form of `forgotten_polarization_degrees` for a Grothendieck projective target
morphism `q : V ⟶ S`: supplies the fibrewise very ample sheaf `H` on `V` together with all four
geometric-fibre degree conclusions for the forgotten-mark polarization `L`. -/
theorem exists_forgotten_polarization_degrees {S V : Scheme.{u}} (q : V ⟶ S) (n : ℕ)
    [IsGrothendieckProjective q] (F : PrestableMap q (n + 1))
    (hF : PrestableMap.IsStableMap F) (hg : Stack.GenusZero F.curve.toBase)
    (hstableRange : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      3 ≤ n ∨ ¬ (Set.range (F.pullback s).map).Subsingleton) :
    ∃ H : InvertibleSheaf V,
      let F0 := F.reindex Fin.castSuccEmb
      let π := F0.curve.toBase
      let L := stableMapPolarization F0.curve F0.map H
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
        ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
          let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
          let ν := g.fromNormalization
          letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
          0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
            ((InvertibleSheaf.pullback (pullback.fst π s)).obj L))) ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
        ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
          (let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
           let ν := g.fromNormalization
           letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
           InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
             ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)) = 0) ↔
          ∃ (hE : (F.pullback s).IsContractedComponent v),
            {(F.pullback s).curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ v ∧
            specialPointCount (F.pullback s).curve
              hE.mem_irreducibleComponents.1.genericPoint = 3) ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
        ∀ (v₁ v₂ : Set ↥(pullback π s))
          (hE₁ : (F.pullback s).IsContractedComponent v₁)
          (hE₂ : (F.pullback s).IsContractedComponent v₂),
          {(F.pullback s).curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ v₁ →
          specialPointCount (F.pullback s).curve
            hE₁.mem_irreducibleComponents.1.genericPoint = 3 →
          {(F.pullback s).curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ v₂ →
          specialPointCount (F.pullback s).curve
            hE₂.mem_irreducibleComponents.1.genericPoint = 3 →
          v₁ = v₂) ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
        letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
        1 ≤ InvertibleSheaf.eulerDegree K
          ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)) := by
  obtain ⟨H, hH⟩ := exists_fibrewiseVeryAmple_of_isGrothendieckProjective q
  exact ⟨H, forgotten_polarization_degrees q n F hF hg hstableRange H
    (fun K _ _ s hne => hH K s hne)⟩

end HodgeAtoms
