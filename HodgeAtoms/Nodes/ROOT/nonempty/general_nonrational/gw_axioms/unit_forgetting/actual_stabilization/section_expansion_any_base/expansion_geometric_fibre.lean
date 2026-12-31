module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_projection_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.iso_over_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.marking_ideal_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_nodal_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_unit_bundle
import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

/-- The section over a geometric point is the base change of the section. -/
theorem section_isPullback_geometric {C S : Scheme.{u}} {f : C ⟶ S} {δ : S ⟶ C} (hδ : δ ≫ f = 𝟙 S)
    {T Y : Scheme.{u}} {z : T ⟶ S} {u : Y ⟶ C} {g : Y ⟶ T} (hu : IsPullback u g f z)
    {d : T ⟶ Y} (hd : d ≫ u = z ≫ δ) (hg : d ≫ g = 𝟙 _) : IsPullback d z u δ := by
  have outer : IsPullback (d ≫ g) z z (δ ≫ f) := by
    rw [hg, hδ]
    exact IsPullback.of_id_fst
  exact outer.of_right hd hu.flip

/-- The geometric fibres of the projection of the expansion: an isomorphism where the section is a
smooth unmarked point, and otherwise a projective line over the point of the section and an
isomorphism off it. -/
theorem expansionSheaf_geometricFibre {S : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S n)
    {δ : S ⟶ P.total} (hδ : δ ≫ P.toBase = 𝟙 S) [δ.ker.sheaf.IsFinitePresentation]
    [(∏ j, (P.marking j).ker).sheaf.IsFinitePresentation]
    {K : Type u} [Field K] [IsAlgClosed K] (z : Spec (.of K) ⟶ S)
    {X Y : Scheme.{u}} {u : Y ⟶ P.total} {g : Y ⟶ Spec (.of K)} (hu : IsPullback u g P.toBase z)
    {d : Spec (.of K) ⟶ Y} (hd : d ≫ u = z ≫ δ) (hg : d ≫ g = 𝟙 _)
    {v : X ⟶ projectiveBundle P.total (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker))}
    {r : X ⟶ Y} (sq : IsPullback v r (projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker))) u) :
    let k := IsLocalRing.closedPoint K
    (δ (z k) ∈ P.toBase.smoothLocus ∧ (¬ ∃ i, δ (z k) = P.marking i (z k)) → IsIso r) ∧
    ∃ hp : IsClosed ({d k} : Set Y),
      IsIso (pullback.snd r (Scheme.Opens.ι (⟨{d k}ᶜ, hp.isOpen_compl⟩ : Y.Opens))) ∧
      (δ (z k) ∉ P.toBase.smoothLocus ∨ (∃ i, δ (z k) = P.marking i (z k)) →
        ∃ l : projectiveLine K ⟶ X, IsPullback l (projectiveLine K ↘ Spec (.of K)) r d) := by
  intro k
  have : PrestableFamily P.toBase := P.prestableFamily
  have : PrestableFamily g := PrestableFamily.of_isPullback hu
  have : IsClosedImmersion δ := δ.isClosedImmersion_of_comp_eq_id hδ
  have : IsClosedImmersion d := d.isClosedImmersion_of_comp_eq_id hg
  obtain ⟨U₀, U₁, h₀, h₁, m₀, m₁⟩ := expansionProjection_isIso_opens P hδ
  have hb (y : Y) : P.toBase (u y) = z k := by
    rw [← Scheme.Hom.comp_apply, hu.w, Scheme.Hom.comp_apply]
    exact congrArg z (Subsingleton.elim _ _)
  have hr : Set.range d = {d k} := Set.range_eq_singleton fun y => congrArg d (Subsingleton.elim y _)
  have hc : IsClosed ({d k} : Set Y) := by
    rw [← hr]
    exact d.isClosedEmbedding.isClosed_range
  have hpre : ({d k} : Set Y) = u ⁻¹' Set.range δ := by
    rw [← hr]
    exact Scheme.Pullback.range_fst_of_isPullback (section_isPullback_geometric hδ hu hd hg)
  refine ⟨fun ⟨hs, hm⟩ => ?_, hc, ?_, fun hbad => ?_⟩
  · refine isIso_of_isPullback_of_opens (fun b : Bool => bif b then U₀ else U₁)
      (fun b => by cases b <;> assumption) (fun y => ?_) sq
    by_cases hy : u y ∈ Set.range δ
    · refine ⟨false, (m₁ _).mpr ?_⟩
      rw [hb]
      refine ⟨hs, ?_⟩
      obtain ⟨s, hs'⟩ := hy
      have he : s = z k := by
        rw [← hb y, ← hs', ← Scheme.Hom.comp_apply, hδ]
        rfl
      rw [← hs', he, mem_markingIdeal_support_iff P hδ]
      exact hm
    · exact ⟨true, (m₀ _).mpr hy⟩
  · refine isIso_of_isPullback_of_opens (fun _ : Unit => U₀) (fun _ => h₀) (fun y => ⟨(), (m₀ _).mpr ?_⟩)
      ((IsPullback.of_hasPullback r _).paste_horiz sq)
    intro hy
    have hy' : y.1 ∈ ({d k} : Set Y) := hpre.symm.subset hy
    exact y.2 hy'
  · by_cases hm : ∃ i, δ (z k) = P.marking i (z k)
    · obtain ⟨i, hi⟩ := hm
      exact expansionSheaf_collisionBaseChange P hδ z i hi r u d hd v sq
    · have hn := hbad.resolve_right hm
      have hk : (default : Spec (.of K)) = k := Subsingleton.elim _ _
      obtain ⟨e⟩ := expansionSheaf_nodalFibre (f := P.toBase)
        PrestableFamily.atWorstNodalOfRelativeDimensionOne hδ (∏ j, (P.marking j).ker) z
        (by rw [hk]; exact hn)
        (by rw [hk, mem_markingIdeal_support_iff P hδ]; exact hm)
      let E : QuasicoherentSheaf P.total :=
        ⟨expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker), inferInstance⟩
      have h1 := projectiveBundle.isPullback (z ≫ δ) E
      have he : ((QuasicoherentSheaf.pullback (z ≫ δ)).obj E).obj =
          (Scheme.Modules.pullback (z ≫ δ)).obj E.obj := QuasicoherentSheaf.pullback_obj_obj _ _
      obtain ⟨c, hc⟩ := projectiveBundle_twoUnits ((QuasicoherentSheaf.pullback (z ≫ δ)).obj E).obj
        (eqToIso he ≪≫ e)
      have h2 : ∃ j, IsPullback j
          (projectiveLine K ↘ Spec (.of K)) (projectiveBundle.projection P.total E.obj) (z ≫ δ) := by
        refine ⟨c.inv ≫ projectiveBundle.pullbackHom (z ≫ δ) E, ?_⟩
        refine h1.flip.of_iso c (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
        · simp
        · simpa using hc.symm
        · simp
        · simp
      rw [← hd] at h2
      obtain ⟨j, hj⟩ := h2
      exact ⟨_, hj.of_right' sq⟩

end HodgeAtoms.Stack
