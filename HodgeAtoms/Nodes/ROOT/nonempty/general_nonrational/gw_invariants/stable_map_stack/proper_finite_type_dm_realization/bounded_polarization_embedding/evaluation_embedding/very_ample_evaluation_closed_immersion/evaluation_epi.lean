module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import Oka.Algebra.Category.ModuleCat.Sheaf.LocallySurjective
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import Mathlib.Topology.Sheaves.LocallySurjective

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- For a very ample invertible sheaf in the complete-linear-system sense, the evaluation
counit `p^* p_* L ⟶ L` is an epimorphism: on the standard chart preimage where a basis
section trivializes `L`, that section is hit by evaluation and generates the stalk. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.evaluation_epi"]
theorem veryAmple_evaluation_epi
    {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [QuasiCompact (X ↘ Spec (.of K))] [QuasiSeparated (X ↘ Spec (.of K))]
    (L : InvertibleSheaf X) (hL : IsVeryAmple K X L) :
    let p := X ↘ Spec (.of K)
    let E := (Scheme.Modules.pushforward p).obj L.obj
    let ev := (Scheme.Modules.pullbackPushforwardAdjunction p).counit.app L.obj
    Epi ev := by
  obtain ⟨r, s, j, -, -, hchart⟩ := hL
  dsimp only
  set p : X ⟶ Spec (.of K) := X ↘ Spec (.of K) with hp_def
  set E : (Spec (.of K)).Modules := (Scheme.Modules.pushforward p).obj L.obj with hE_def
  set ev : (Scheme.Modules.pullback p).obj E ⟶ L.obj :=
    (Scheme.Modules.pullbackPushforwardAdjunction p).counit.app L.obj with hev_def
  have htop : (⨆ i, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
      (MvPolynomial.X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top _ MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin (r + 1)) K).le
  have hcover : (⨆ i, j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
      (MvPolynomial.X i)) = ⊤ :=
    j.iSup_preimage_eq_top htop
  have hDle : ∀ i : Fin (r + 1),
      (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
        (MvPolynomial.X i)) ≤ L.obj.nonvanishingLocus (s i) := by
    intro i
    obtain ⟨t, htgen, -⟩ := hchart i
    have h1 := Scheme.Modules.nonvanishingLocus_trivializationGenerator (M := L.obj) t
    have h2 := Scheme.Modules.nonvanishingLocus_map
      ((j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
        (MvPolynomial.X i)).leTop) (s i)
    rw [htgen, h1] at h2
    exact inf_eq_left.mp h2.symm
  refine (SheafOfModules.isLocallySurjective_toSheaf_map_iff_epi ev).mp ?_
  refine (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mpr ?_
  intro x
  obtain ⟨i, hi⟩ : ∃ i : Fin (r + 1), x ∈ j ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
        (MvPolynomial.X i) := by
    have hx : x ∈ ⨆ i, j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
        (MvPolynomial.X i) := by rw [hcover]; trivial
    rwa [TopologicalSpace.Opens.mem_iSup] at hx
  have hspan : Submodule.span (X.presheaf.stalk x)
      {L.obj.presheaf.germ ⊤ x (by trivial) (s i)} = ⊤ := by
    have hmem := (Scheme.Modules.mem_nonvanishingLocus_iff).mp (hDle i hi)
    obtain ⟨hxU, hU⟩ := hmem
    exact hU
  have hev : ev.app ⊤ (p.pullbackSections E ⊤ (s i)) = s i := by
    have h1 := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply p ev ⊤ (s i)
    rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components] at h1
    exact h1.symm
  have hsurj : Function.Surjective (ev.stalkₗ x) := by
    rw [← LinearMap.range_eq_top]
    apply eq_top_iff.mpr
    rw [← hspan]
    apply Submodule.span_le.mpr
    rw [Set.singleton_subset_iff]
    exact ⟨((Scheme.Modules.pullback p).obj E).presheaf.germ ⊤ x (by trivial)
      (p.pullbackSections E ⊤ (s i)),
      (Scheme.Modules.Hom.stalkₗ_germ ev ⊤ x (by trivial) _).trans (congrArg _ hev)⟩
  have hhom : ((SheafOfModules.toSheaf X.ringCatSheaf).map ev).hom = ev.mapPresheaf :=
    Scheme.Modules.toSheaf_map_hom ev
  have hfun : ⇑(ev.stalkₗ x) =
      ⇑((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map ev.mapPresheaf) :=
    Scheme.Modules.Hom.coe_stalkₗ ev x
  rw [hhom]
  exact hfun ▸ hsurj

end HodgeAtoms
