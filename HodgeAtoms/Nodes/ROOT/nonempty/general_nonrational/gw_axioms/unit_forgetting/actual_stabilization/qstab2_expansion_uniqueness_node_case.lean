module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_step1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_relations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_relations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_rigid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_sectioned
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_geom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_common
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_contraction
import StacksFrontier.Deformation.Examples.Geometric.SchemeMorphismSourceLift
import Mathlib.RingTheory.Flat.Basic

public section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- **Existence at a node of the target which lies on the section.** Two forgotten-first-mark
contractions of genus-zero prestable maps to the same target, with the same image `δ` of the
first marking, are isomorphic over a neighbourhood of a non-smooth point of the section,
compatibly with the first marking. -/
theorem exists_iso_over_of_node {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F F' : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total} {r' : F'.curve.total ⟶ G.curve.total}
    {hr : r ≫ G.curve.toBase = F.curve.toBase}
    {hr' : r' ≫ G.curve.toBase = F'.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hfib' : IsForgottenMarkFiberContraction F' G 0 r' hr')
    (hmarks : ∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i)
    (hmarks' : ∀ i : Fin n, F'.curve.marking i.succ ≫ r' = G.curve.marking i)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S)
    (h0 : F.curve.marking 0 ≫ r = δ) (h0' : F'.curve.marking 0 ≫ r' = δ)
    (hF : Stack.GenusZero F.curve.toBase) (hF' : Stack.GenusZero F'.curve.toBase)
    (hG : Stack.GenusZero G.curve.toBase) (s : S) (hs : δ s ∉ G.curve.toBase.smoothLocus) :
    ∃ W : G.curve.total.Opens, δ s ∈ W ∧
      ∃ e : (r ⁻¹ᵁ W).toScheme ≅ (r' ⁻¹ᵁ W).toScheme,
        e.hom ≫ (r' ∣_ W) = (r ∣_ W) ∧
        ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
          a ≫ (r ⁻¹ᵁ W).ι = z ≫ F.curve.marking 0 →
            a ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι = z ≫ F'.curve.marking 0 := by
  subst h0
  have : IsProper G.curve.toBase := G.curve.prestableFamily.toIsProper
  have : PrestableFamily G.curve.toBase := G.curve.prestableFamily
  have : LocallyOfFinitePresentation G.curve.toBase := inferInstance
  have hsec : ∀ {m : ℕ} (H : PrestableMap q m) [IsProper H.curve.toBase] (j : Fin m),
      IsClosedImmersion (H.curve.marking j) := by
    intro m H _ j
    have : IsClosedImmersion (H.curve.marking j ≫ H.curve.toBase) := by
      rw [H.curve.marking_comp_toBase j]
      infer_instance
    exact IsClosedImmersion.of_comp (H.curve.marking j) H.curve.toBase
  have : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
  have : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
  have : IsProper (r ≫ G.curve.toBase) := by rw [hr]; infer_instance
  have : IsProper r := IsProper.of_comp r G.curve.toBase
  have : IsClosedImmersion (F.curve.marking 0) := hsec F 0
  have : IsClosedImmersion (F.curve.marking 0 ≫ r) := by
    have : IsClosedImmersion ((F.curve.marking 0 ≫ r) ≫ G.curve.toBase) := by
      rw [Category.assoc, hr, F.curve.marking_comp_toBase 0]
      infer_instance
    exact IsClosedImmersion.of_comp (F.curve.marking 0 ≫ r) G.curve.toBase
  have : IsProper F'.curve.toBase := F'.curve.prestableFamily.toIsProper
  have : IsProper (r' ≫ G.curve.toBase) := by rw [hr']; infer_instance
  have : IsProper r' := IsProper.of_comp r' G.curve.toBase
  have : IsClosedImmersion (F'.curve.marking 0) := hsec F' 0
  have : IsClosedImmersion (F'.curve.marking 0 ≫ r') := by
    have : IsClosedImmersion ((F'.curve.marking 0 ≫ r') ≫ G.curve.toBase) := by
      rw [Category.assoc, hr', F'.curve.marking_comp_toBase 0]
      infer_instance
    exact IsClosedImmersion.of_comp (F'.curve.marking 0 ≫ r') G.curve.toBase
  let Um : F.curve.total.Opens := ⟨(Set.range (F.curve.marking 0))ᶜ,
    (F.curve.marking 0).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking 0) := fun _ => Iff.rfl
  have : IsAffineHom (Um.ι ≫ r) := isAffineHom_compl_marking_of_contraction hfib hF Um hUm
  have hrW : ∀ W : G.curve.total.Opens, IsIso (r.app W) :=
    Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit r
      (isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfib hF hG)
  let Um' : F'.curve.total.Opens := ⟨(Set.range (F'.curve.marking 0))ᶜ,
    (F'.curve.marking 0).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hUm' : ∀ x, x ∈ Um' ↔ x ∉ Set.range (F'.curve.marking 0) := fun _ => Iff.rfl
  have : IsAffineHom (Um'.ι ≫ r') := isAffineHom_compl_marking_of_contraction hfib' hF' Um' hUm'
  have hrW' : ∀ W : G.curve.total.Opens, IsIso (r'.app W) :=
    Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit r'
      (isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfib' hF' hG)
  obtain ⟨B, hB, hsB, -⟩ := (Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens)
    (show s ∈ (⊤ : S.Opens) from trivial)
  have hyB : G.curve.toBase ((F.curve.marking 0 ≫ r) s) ∈ B := by
    have : G.curve.toBase ((F.curve.marking 0 ≫ r) s) = s := congrArg (fun g => g s) hδ
    rw [this]
    exact hsB
  obtain ⟨V₀, hV₀, hyV₀, hV₀B, ⟨D⟩, ⟨D'⟩⟩ := exists_affine_poleData_pair hfib hfib' hF hF' Um Um'
    hUm hUm' ((F.curve.marking 0 ≫ r) s) hyB
  obtain ⟨g, hyg, -, hT, hVT⟩ := exists_basicOpen_sectioned G.curve.toBase (F.curve.marking 0 ≫ r)
    hδ s hV₀ hyV₀ hB hV₀B ⊤ trivial
  have hV : IsAffineOpen (G.curve.total.basicOpen g) := hV₀.basicOpen g
  obtain ⟨E, -⟩ := D.exists_restrict_basicOpen g
  obtain ⟨E', -⟩ := D'.exists_restrict_basicOpen g
  obtain ⟨A', _, _, _, _, hQ, hmax, hfg, φ₀, hgen, hex⟩ := exists_node_chart_of_section
    G.curve.toBase (F.curve.marking 0 ≫ r) hδ G.curve.prestableFamily.atWorstNodalOfRelativeDimensionOne s hV hT hVT hyg
  obtain ⟨W, -, -, hyW, e, he, hmk⟩ := PoleData.exists_iso_of_nondegenerate E E' hV hUm hUm' hrW
    hrW' h0'.symm ((F.curve.marking 0 ≫ r) s) hyg s rfl hQ hfg φ₀ hgen hex
    (fun l m hlm => isUnit_of_contraction hfib hmarks (F.curve.marking 0 ≫ r) hδ rfl hF hG s hs Um hUm E hV
      hT hVT hyg hQ hmax φ₀ l m hlm)
    (fun l m hlm => isUnit_of_contraction hfib' hmarks' (F.curve.marking 0 ≫ r) hδ h0' hF' hG s hs Um' hUm' E' hV
      hT hVT hyg hQ hmax φ₀ l m hlm)
  exact ⟨W, hyW, e, he, hmk⟩

/-- **Rigidity at a node of the target which lies on the section.** An automorphism, over a
neighbourhood of a non-smooth point of the section, of the preimage over the target which fixes
the first marking is the identity near that point. -/
theorem exists_rigid_of_node {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total}
    {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hmarks : ∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S)
    (h0 : F.curve.marking 0 ≫ r = δ)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (s : S) (hs : δ s ∉ G.curve.toBase.smoothLocus)
    (W₀ : G.curve.total.Opens) (hW₀ : δ s ∈ W₀)
    (σ : (r ⁻¹ᵁ W₀).toScheme ≅ (r ⁻¹ᵁ W₀).toScheme) (hσ : σ.hom ≫ (r ∣_ W₀) = (r ∣_ W₀))
    (hσp : ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W₀).toScheme),
      a ≫ (r ⁻¹ᵁ W₀).ι = z ≫ F.curve.marking 0 →
        a ≫ σ.hom ≫ (r ⁻¹ᵁ W₀).ι = z ≫ F.curve.marking 0) :
    ∃ (W : G.curve.total.Opens) (h : W ≤ W₀), δ s ∈ W ∧
      F.curve.total.homOfLE (r.preimage_mono h) ≫ σ.hom =
        F.curve.total.homOfLE (r.preimage_mono h) := by
  subst h0
  have : IsProper G.curve.toBase := G.curve.prestableFamily.toIsProper
  have : PrestableFamily G.curve.toBase := G.curve.prestableFamily
  have : LocallyOfFinitePresentation G.curve.toBase := inferInstance
  have hsec : ∀ {m : ℕ} (H : PrestableMap q m) [IsProper H.curve.toBase] (j : Fin m),
      IsClosedImmersion (H.curve.marking j) := by
    intro m H _ j
    have : IsClosedImmersion (H.curve.marking j ≫ H.curve.toBase) := by
      rw [H.curve.marking_comp_toBase j]
      infer_instance
    exact IsClosedImmersion.of_comp (H.curve.marking j) H.curve.toBase
  have : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
  have : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
  have : IsProper (r ≫ G.curve.toBase) := by rw [hr]; infer_instance
  have : IsProper r := IsProper.of_comp r G.curve.toBase
  have : IsClosedImmersion (F.curve.marking 0) := hsec F 0
  have : IsClosedImmersion (F.curve.marking 0 ≫ r) := by
    have : IsClosedImmersion ((F.curve.marking 0 ≫ r) ≫ G.curve.toBase) := by
      rw [Category.assoc, hr, F.curve.marking_comp_toBase 0]
      infer_instance
    exact IsClosedImmersion.of_comp (F.curve.marking 0 ≫ r) G.curve.toBase
  let Um : F.curve.total.Opens := ⟨(Set.range (F.curve.marking 0))ᶜ,
    (F.curve.marking 0).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking 0) := fun _ => Iff.rfl
  have : IsAffineHom (Um.ι ≫ r) := isAffineHom_compl_marking_of_contraction hfib hF Um hUm
  have hrW : ∀ W : G.curve.total.Opens, IsIso (r.app W) :=
    Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit r
      (isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfib hF hG)
  obtain ⟨B, hB, hsB, -⟩ := (Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens)
    (show s ∈ (⊤ : S.Opens) from trivial)
  have hyB : G.curve.toBase ((F.curve.marking 0 ≫ r) s) ∈ B := by
    have : G.curve.toBase ((F.curve.marking 0 ≫ r) s) = s := congrArg (fun g => g s) hδ
    rw [this]
    exact hsB
  obtain ⟨V₀, hV₀, hyV₀, hV₀B, ⟨D⟩, -⟩ := exists_affine_poleData_pair hfib hfib hF hF Um Um
    hUm hUm ((F.curve.marking 0 ≫ r) s) hyB
  obtain ⟨g, hyg, hgW, hT, hVT⟩ := exists_basicOpen_sectioned G.curve.toBase (F.curve.marking 0 ≫ r)
    hδ s hV₀ hyV₀ hB hV₀B W₀ hW₀
  have hV : IsAffineOpen (G.curve.total.basicOpen g) := hV₀.basicOpen g
  obtain ⟨E, -⟩ := D.exists_restrict_basicOpen g
  obtain ⟨A', _, _, _, _, hQ, hmax, hfg, φ₀, hgen, hex⟩ := exists_node_chart_of_section
    G.curve.toBase (F.curve.marking 0 ≫ r) hδ G.curve.prestableFamily.atWorstNodalOfRelativeDimensionOne s hV hT hVT hyg
  obtain ⟨e', he', hcomp⟩ := exists_iso_over_restrict hgW σ hσ
  obtain ⟨W, hWV, hyW, hid⟩ := E.exists_rigid_of_nondegenerate hV hUm hrW ((F.curve.marking 0 ≫ r) s)
    hyg hQ φ₀ hgen hex
    (fun l m hlm => isUnit_of_contraction hfib hmarks (F.curve.marking 0 ≫ r) hδ rfl hF hG s hs Um hUm E hV
      hT hVT hyg hQ hmax φ₀ l m hlm)
    e' he' (fun Z z a ha => preserve_restrict hgW σ e' hcomp hσp z a ha)
  refine ⟨W, hWV.trans hgW, hyW, ?_⟩
  have h2 : F.curve.total.homOfLE (r.preimage_mono hWV) ≫ F.curve.total.homOfLE (r.preimage_mono hgW) =
      F.curve.total.homOfLE (r.preimage_mono (hWV.trans hgW)) := by
    rw [← cancel_mono (r ⁻¹ᵁ W₀).ι, Category.assoc, F.curve.total.homOfLE_ι, F.curve.total.homOfLE_ι,
      F.curve.total.homOfLE_ι]
  have k1 : F.curve.total.homOfLE (r.preimage_mono hWV) ≫ e'.hom ≫ (r ⁻¹ᵁ G.curve.total.basicOpen g).ι =
      F.curve.total.homOfLE (r.preimage_mono hWV) ≫ (r ⁻¹ᵁ G.curve.total.basicOpen g).ι := by
    rw [← Category.assoc, hid]
  have k2 : F.curve.total.homOfLE (r.preimage_mono hgW) ≫ (r ⁻¹ᵁ W₀).ι =
      (r ⁻¹ᵁ G.curve.total.basicOpen g).ι := F.curve.total.homOfLE_ι _
  rw [← cancel_mono (r ⁻¹ᵁ W₀).ι, ← h2]
  simp only [Category.assoc]
  rw [← hcomp, k1, k2]

end HodgeAtoms
