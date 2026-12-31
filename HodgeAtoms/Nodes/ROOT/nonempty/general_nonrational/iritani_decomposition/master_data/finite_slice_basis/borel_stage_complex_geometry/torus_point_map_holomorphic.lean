module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.borelUnit
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The complex point of the rank-one split torus over a parameter is holomorphic
in the parameter away from zero: the coordinate parametrization of the torus is
algebraic on the principal open ℂ∖{0}. -/
@[blueprint "torus_point_map_holomorphic"]
theorem torus_point_map_holomorphic
    [SmoothOfRelativeDimension 1 (Grp.X T).hom] :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω
      (fun t : ℂ => show ComplexPoint (Grp.X T) from
        ClosedPointAction.pointsEquiv.symm (borelUnit t))
      ({t : ℂ | t ≠ 0} : Set ℂ) := by
  unfold ContMDiffOn
  intro t0 ht0
  set s : Set ℂ := {t : ℂ | t ≠ 0}
  set φ : ℂ → ComplexPoint (Grp.X T) := fun t =>
    ClosedPointAction.pointsEquiv.symm (borelUnit t)
  let G := TauCeti.SplitTorus.characterGroup (Fin 1)
  let A := MonoidAlgebra ℂ G
  let f (u : ℂˣ) : A →ₐ[ℂ] ℂ :=
    (ClosedPointAction.firstStage (ClosedPointAction.pointsEquiv.symm u)).ofConv
  have hEval (a : A) :
      ContDiffWithinAt ℂ ω (fun t : ℂ => f (borelUnit t) a) s t0 := by
    induction a using MonoidAlgebra.induction_on with
    | of m =>
      let e : Fin 1 →₀ ℤ := Multiplicative.toAdd m
      set n : ℤ := e 0
      have hpow : ContDiffWithinAt ℂ ω (fun t : ℂ => t ^ n) s t0 := by
        have hid : AnalyticOnNhd ℂ (fun t : ℂ => t) s :=
          analyticOnNhd_id.mono (subset_univ _)
        have hAn : AnalyticOnNhd ℂ (fun t : ℂ => t ^ n) s :=
          hid.zpow fun t ht => ht
        exact (hAn t0 ht0).contDiffAt.contDiffWithinAt
      have hEq (t : ℂ) (ht : t ≠ 0) :
          f (borelUnit t) ((MonoidAlgebra.of ℂ G) m) = t ^ n := by
        rw [MonoidAlgebra.of_apply]
        have hmono :=
          ClosedPointAction.monomial_pullback (borelUnit t) e
        unfold e at hmono
        simp only [ofAdd_toAdd] at hmono
        rw [hmono, Units.val_zpow_eq_zpow_val, borelUnit_val ht]
      exact hpow.congr (fun t ht => hEq t ht) (hEq t0 ht0)
    | add a b ha hb =>
      simpa [map_add] using ha.add hb
    | smul c a ha =>
      simpa [map_smul, smul_eq_mul] using ContDiffWithinAt.const_smul c ha
  have hcont : ContinuousOn φ s :=
    continuous_rankOneTorusPoint.comp_continuousOn continuousOn_borelUnit
  have hG : Grp.X T = Over.mk (ComplexPoint.affineSpecStructureMap A) := by
    change (TauCeti.DiagonalizableGroup.groupScheme ℂ G).X = _
    rw [TauCeti.DiagonalizableGroup.groupScheme_def, TauCeti.hopfSpec_obj_eq_asOver]
    rfl
  let e := eqToIso hG.symm
  let pt (t : ℂ) : ComplexPoint (Over.mk (ComplexPoint.affineSpecStructureMap A)) :=
    (ComplexPoint.affineSpecEquiv A).symm (f (borelUnit t))
  have hpoint (t : ℂ) : Point.map e.hom (pt t) = φ t := by
    apply Over.OverMorphism.ext
    let p := ClosedPointAction.pointsEquiv.symm (borelUnit t)
    change Spec.map (CommRingCat.ofHom (f (borelUnit t)).toRingHom) ≫ e.hom.left = p.left
    let E := TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := ℂ) (A := ℂ) G
    have he : E (ClosedPointAction.baseIso.hom ≫ p) = ClosedPointAction.firstStage p := rfl
    have hp := TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp
      G (ClosedPointAction.baseIso.hom ≫ p)
    rw [he, Over.comp_left,
      show ClosedPointAction.baseIso.hom.left = 𝟙 (Spec (CommRingCat.of ℂ)) from rfl] at hp
    let left : Spec (CommRingCat.of ℂ) ⟶ (Grp.X T).left := p.left
    change (𝟙 (Spec (CommRingCat.of ℂ)) ≫ left) ≫
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ G) =
      Spec.map (CommRingCat.ofHom (f (borelUnit t)).toRingHom) at hp
    rw [Category.id_comp] at hp
    have heLeft : e.hom.left =
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ G).symm := by
      change (Over.forget (Spec (CommRingCat.of ℂ))).map (eqToHom hG.symm) = _
      rw [eqToHom_map]
    rw [heLeft, ← hp, Category.assoc]
    simp only [eqToHom_trans, eqToHom_refl, Category.comp_id, left]
  rw [contMDiffWithinAt_iff]
  refine ⟨hcont.continuousWithinAt ht0, ?_⟩
  rw [extChartAt_model_space_eq_id]
  simp only [PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id, id_eq,
    modelWithCornersSelf_coe, Set.preimage_id, Set.range_id, Set.inter_univ]
  rw [contDiffWithinAt_pi]
  intro i
  let z0 : ComplexPoint (Grp.X T) := φ t0
  let D := ComplexPoint.localEtaleCoordinates (Grp.X T) 1 z0
  let U : (Grp.X T).left.Opens := D.ambientCoordinateOpen
  let sec := D.ambientCoordinateSection i
  have hU0 : φ t0 ∈ Point.overOpen U := by
    have hmem := ComplexPoint.mem_coordinateNeighborhood_of_mem_localChart_source
      (Grp.X T) 1 z0 z0 (ComplexPoint.mem_localChart_source (Grp.X T) 1 z0)
    simpa only [D, U, LocalEtaleCoordinates.ambientCoordinateOpen,
      Scheme.Opens.ι_image_top] using hmem
  let Xaff := Over.mk (ComplexPoint.affineSpecStructureMap A)
  have : IsAffine Xaff.left := inferInstanceAs (IsAffine (Spec ↧A))
  let W : Xaff.left.Opens := e.hom.left ⁻¹ᵁ U
  have hW : (pt t0).underlying ∈ W := by
    have hmap : Point.map e.hom (pt t0) ∈ Point.overOpen U := by
      rw [hpoint t0]
      exact hU0
    have hset : pt t0 ∈ Point.overOpen W :=
      (Point.mem_overOpen_map_iff e.hom (pt t0) U).mp hmap
    rw [Point.overOpen, Set.mem_ofPred_eq] at hset
    exact hset
  obtain ⟨g, hg_le, hg_mem⟩ :=
    (isAffineOpen_top Xaff.left).exists_basicOpen_le ⟨(pt t0).underlying, hW⟩ trivial
  let σ := e.hom.left.app U sec
  let σg := Xaff.left.presheaf.map (homOfLE hg_le).op σ
  obtain ⟨k, a, hdiv⟩ :=
    ComplexPoint.exists_evaluate_affine_basicOpen_eq_div (X := Xaff) g σg
  let num : ℂ → ℂ := fun t => f (borelUnit t) ((Scheme.ΓSpecIso ↧A).hom a)
  let den : ℂ → ℂ := fun t => f (borelUnit t) ((Scheme.ΓSpecIso ↧A).hom g)
  have hnum : ContDiffWithinAt ℂ ω num s t0 := hEval ((Scheme.ΓSpecIso ↧A).hom a)
  have hden : ContDiffWithinAt ℂ ω den s t0 := hEval ((Scheme.ΓSpecIso ↧A).hom g)
  have hden0 : den t0 ≠ 0 := by
    have htop : pt t0 ∈ Point.overOpen (⊤ : Xaff.left.Opens) := by
      simp [Point.overOpen]
    have hin : pt t0 ∈ Point.overOpen (Xaff.left.basicOpen g) := by
      have hg_pt : Point.underlying (pt t0) ∈ Xaff.left.basicOpen g := by
        simpa using hg_mem
      rw [Point.overOpen, Set.mem_ofPred_eq]
      exact hg_pt
    have hne : Point.evaluate ⊤ g (pt t0) ≠ 0 :=
      (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero g (pt t0) htop).mp hin
    unfold pt at hne
    rw [ComplexPoint.evaluate_affineSpecEquiv_symm_top A g (f (borelUnit t0))] at hne
    simpa [den] using hne
  have hq : ContDiffWithinAt ℂ ω (fun t => num t / den t ^ k) s t0 :=
    hnum.div (hden.pow k) (pow_ne_zero k hden0)
  have hden_ev : ∀ᶠ t in nhdsWithin t0 s, den t ≠ 0 :=
    hden.continuousWithinAt.eventually (isOpen_compl_singleton.mem_nhds hden0)
  have hbasic : ∀ᶠ t in nhdsWithin t0 s,
      pt t ∈ Point.overOpen (Xaff.left.basicOpen g) := by
    filter_upwards [hden_ev] with t ht
    have htop : pt t ∈ Point.overOpen (⊤ : Xaff.left.Opens) := by
      simp [Point.overOpen]
    rw [Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero g (pt t) htop]
    unfold pt
    rw [ComplexPoint.evaluate_affineSpecEquiv_symm_top A g (f (borelUnit t))]
    simpa [den] using ht
  have hsrc : ∀ᶠ t in nhdsWithin t0 s,
      φ t ∈ (ComplexPoint.localChart (Grp.X T) 1 z0).source :=
    (hcont.continuousWithinAt ht0).eventually
      ((ComplexPoint.localChart (Grp.X T) 1 z0).open_source.mem_nhds
        (ComplexPoint.mem_localChart_source (Grp.X T) 1 z0))
  refine hq.congr_of_eventuallyEq_of_mem ?_ ht0
  filter_upwards [hsrc, hbasic] with t htS htB
  have hchart : chartAt (Fin 1 → ℂ) (φ t0) =
      ComplexPoint.localChart (Grp.X T) 1 (φ t0) := rfl
  simp only [extChartAt_coe, Function.comp_apply, modelWithCornersSelf_coe, id_eq]
  rw [hchart]
  rw [ComplexPoint.localChart_apply_component_eq_evaluate (Grp.X T) 1 z0 (φ t) htS i]
  rw [← hpoint t, Point.evaluate_map]
  rw [Point.evaluate_res hg_le σ (pt t) htB]
  rw [hdiv (pt t) htB]
  rw [ComplexPoint.evaluate_affineSpecEquiv_symm_top A a (f (borelUnit t)),
    ComplexPoint.evaluate_affineSpecEquiv_symm_top A g (f (borelUnit t))]

end HodgeAtoms
