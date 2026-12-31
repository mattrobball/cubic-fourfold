module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Order.SuccPred.Int
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.uniq_proj_space_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.free_bundle_fibre_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.sections_map_pulls_O1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.projective_evaluation_base_change

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The fibre embedding defined by a basis of the polarization lifts to the projective bundle. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.sigma_bridge"]
theorem boundedPolarizationEmbedding_sigma_bridge
    (S : Scheme)
    (K : Type) (hField : Field K) (hAlg : IsAlgClosed K) (s : Spec (.of K) ⟶ S)
    (C : Scheme) (Cs : Scheme) [Cs.Over (Spec (.of K))]
    (r : ℕ) (p : Cs ⟶ C) (π : C ⟶ S)
    (h_base : p ≫ π = (Cs ↘ Spec (.of K)) ≫ s)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf C)
    (hE : ((Scheme.Modules.pushforward π).obj A.obj).IsQuasicoherent)
    (hA : IsIso A.obj.projectiveBundleπ)
    (hEv : Epi ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app A.obj))
    (hBC : IsIso ((Scheme.Modules.pushforwardBaseChange (CommSq.mk h_base)).app A.obj))
    (b : Module.Basis (Fin r) K Γ(((InvertibleSheaf.pullback p).obj A).obj, ⊤))
    :
    let E := (Scheme.Modules.pushforward π).obj A.obj
    let ev := (Scheme.Modules.pullbackPushforwardAdjunction π).counit.app A.obj
    let j := inv A.obj.projectiveBundleπ ≫
      Scheme.Modules.projectiveBundleMap π E A.obj ev
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin r) K
    let q := Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap K (𝒜 0)))
    ∀ (j_s : Cs ⟶ Proj 𝒜), (j_s ≫ q = Cs ↘ Spec (.of K)) →
      (∃ α : (Scheme.Modules.pullback j_s).obj (Proj.twistingSheaf 𝒜 1) ≅
          ((InvertibleSheaf.pullback p).obj A).obj,
        ∀ a : Fin r, α.hom.app ⊤
          (j_s.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
            (Proj.toTwistingSheaf 𝒜 (n := 1) (j := 1) rfl ⊤
              ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) = b a) →
      ∃ (σ : Proj 𝒜 ⟶ E.projectiveBundle),
        IsPullback q σ s E.projectiveBundleπ ∧ j_s ≫ σ = p ≫ j := by
  intro E ev j 𝒜 q j_s hj_s hα
  let : E.IsQuasicoherent := hE
  let : Epi ev := hEv
  let : IsIso A.obj.projectiveBundleπ := hA
  let c : Cs ⟶ Spec (.of K) := Cs ↘ Spec (.of K)
  let F := (Scheme.Modules.pullback s).obj E
  let L := (InvertibleSheaf.pullback p).obj A
  let : F.IsQuasicoherent := inferInstance
  let β := @asIso _ _ _ _ ((Scheme.Modules.pushforwardBaseChange (CommSq.mk h_base)).app A.obj) hBC
  let ψ : (Scheme.Modules.pullback c).obj F ⟶ L.obj :=
    (Scheme.Modules.pullback c).map β.hom ≫
      (Scheme.Modules.pullbackPushforwardAdjunction c).counit.app L.obj
  obtain ⟨hL, hψ, hcomp⟩ := projectiveEvaluationBaseChange s c p π h_base A
  let : IsIso L.obj.projectiveBundleπ := hL
  let : Epi ψ := hψ
  let u := Scheme.Modules.projectiveBundleMap c F L.obj ψ
  let k := Scheme.Modules.projectiveBundleMap s E F (𝟙 F)
  let χ := Stack.projectiveBundleIsoRelativeProj ⟨F, inferInstance⟩
  let ρ := ProjectiveBundles.projectiveBundle.projection (Spec (.of K)) F
  have hχ : χ.hom ≫ ρ = F.projectiveBundleπ := by
    rw [show ρ = _ from ProjectiveBundles.projectiveBundle.projection_def (Spec (.of K)) F]
    exact Stack.projectiveBundleIsoRelativeProj_toBase ⟨F, inferInstance⟩
  obtain ⟨Φ, hΦ, τ, hτ⟩ := freeBundleFibreIso K r F L.obj β b
  -- Compare both maps in the polynomial Proj, where the coordinates determine them.
  let g := inv L.obj.projectiveBundleπ ≫ u ≫ χ.hom
  have hg : g ≫ ρ = c := by
    have hu : u ≫ F.projectiveBundleπ = L.obj.projectiveBundleπ ≫ c :=
      Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ c F L.obj ψ
    have huχ : (u ≫ χ.hom) ≫ ρ = L.obj.projectiveBundleπ ≫ c :=
      (Category.assoc u χ.hom ρ).trans ((congrArg (u ≫ ·) hχ).trans hu)
    exact (Category.assoc (inv L.obj.projectiveBundleπ) (u ≫ χ.hom) ρ).trans
      ((congrArg (inv L.obj.projectiveBundleπ ≫ ·) huχ).trans
        (IsIso.inv_hom_id_assoc L.obj.projectiveBundleπ c))
  have hq : Φ.inv ≫ q = ρ := (Iso.inv_comp_eq Φ).mpr hΦ.symm
  have hbase : (g ≫ Φ.inv) ≫ q = c :=
    (Category.assoc g Φ.inv q).trans ((congrArg (g ≫ ·) hq).trans hg)
  have heq : j_s = g ≫ Φ.inv := by
    refine uniqueProjSpaceMapOfCoordinates K r c L b j_s (g ≫ Φ.inv) hj_s hbase hα ?_
    obtain ⟨δ, hδ⟩ :=
      @sectionsMapPullsO1 Cs (Spec (.of K)) c F inferInstance L hL β hψ
    let x := fun a : Fin r => Proj.toTwistingSheaf 𝒜 (n := 1) (j := 1) rfl ⊤
      ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩
    let y := fun a : Fin r =>
      (ProjectiveBundles.projectiveBundle.universalQuotient (Spec (.of K)) F).app ⊤
        (ρ.pullbackSectionsLE F ⊤ ⊤ (by simp) (β.inv.app ⊤ (b a)))
    obtain ⟨e, he⟩ := Scheme.Hom.exists_pullbackIso_comp_of_pullback Φ.inv
      (Proj.twistingSheaf 𝒜 1) ⊤ g ⊤ (by simp) τ x y hτ (W := ⊤) (by simp)
    refine ⟨e ≪≫ δ, fun a => ?_⟩
    exact (congrArg (fun z => δ.hom.app ⊤ z) (he a)).trans (hδ (b a))
  -- Paste the two changes of presentation with the cartesian bundle map.
  have h₁ : IsPullback Φ.hom q ρ (𝟙 (Spec (.of K))) :=
    IsPullback.of_horiz_isIso ⟨hΦ.trans (Category.comp_id q).symm⟩
  have h₂ : IsPullback χ.inv ρ F.projectiveBundleπ (𝟙 (Spec (.of K))) :=
    IsPullback.of_horiz_isIso ⟨((Iso.inv_comp_eq χ).mpr hχ.symm).trans
      (Category.comp_id ρ).symm⟩
  have h₃ : IsPullback k F.projectiveBundleπ E.projectiveBundleπ s :=
    Stack.projectiveBundleMap_ofIso_isPullback s E F (Iso.refl F)
  have hpb := (h₁.paste_horiz h₂).paste_horiz h₃
  rw [Category.id_comp, Category.id_comp] at hpb
  refine ⟨(Φ.hom ≫ χ.inv) ≫ k, hpb.flip, ?_⟩
  have hgj : j_s ≫ Φ.hom = g := (Iso.eq_comp_inv Φ).mp heq
  have hcancel : g ≫ χ.inv = inv L.obj.projectiveBundleπ ≫ u := by
    exact (Iso.comp_inv_eq χ).mpr (Category.assoc _ _ _).symm
  have hroute : j_s ≫ Φ.hom ≫ χ.inv = inv L.obj.projectiveBundleπ ≫ u :=
    (Category.assoc j_s Φ.hom χ.inv).symm.trans
      ((congrArg (· ≫ χ.inv) hgj).trans hcancel)
  exact (Category.assoc j_s (Φ.hom ≫ χ.inv) k).symm.trans
    ((congrArg (· ≫ k) hroute).trans hcomp)

end HodgeAtoms
