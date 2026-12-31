module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.second_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.polarization_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.fine_moduli_scheme_of_framed_stable_maps_data
public import Mathlib.AlgebraicGeometry.QuasiAffine
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.family_quasi_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.data_leaf3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_embedding_degree.positive_degree.standard_projective_o1_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack HodgeAtoms.HilbertGraph
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor
namespace HodgeAtoms
local notation "Base" => Spec (CommRingCat.of ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- For the canonical polarization of numerically stable genus-zero maps there is a fine scheme of polarized frames and a choice of two graph exponents such that every affine map to that scheme trivializing the pullback of the second bundle has quasi-affine source. -/
theorem frameCanonicalQuasiAffine (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left]
    (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
      IsVeryAmple K (pullback Y.over.hom s)
        ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2))) :
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    let pol := hilbertGraphPolarizationData Y N j n d hd hH
    ∃ (D : FineModuliSchemeOfFramedStableMapsData Y.over H hH n d hd pol) (s r : ℕ),
      ∀ (V : Over Base) (p : V ⟶ D.P), IsAffineHom p.left →
        Nonempty (SheafOfModules.free (R := V.left.ringCatSheaf)
          (ULift.{0} (Fin (r * (s * (3 * d + n - 2 + d)) + 1 + n))) ≅
            (Scheme.Modules.pullback p.left).obj ((secondBundle pol s r).obj D.P D.u_univ)) →
        V.left.IsQuasiAffine := by
  have hY : IsGrothendieckProjective Y.over.hom := by
    have : IsProjective Y.over.hom := Y.projective
    exact HodgeAtoms.projectiveToGrothendieckProjective _
  have hA : (LineBundleClass.mk
      ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)).IsAmple := by
    have h := (HodgeAtoms.standardProjectiveO1_isAmple N).pullback j.left
    rwa [LineBundleClass.pullback_mk] at h
  have key := exists_fine_exponents_isQuasiAffine_of_family
    (hlfp := (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd).unmarked.locallyOfFinitePresentation)
    Y N j hd rfl hH
    (hilbertGraphPolarizationData Y N j n d hd hH) (IsPullback.of_hasPullback _ _)
    (@hilbertGraphRigidifiedCut Y.over hY _ N j.left j.w _ hA n d hd)
    (@frameTorsor _ _ _ _ _ _ _ _ _ _
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd)
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd).unmarked.locallyOfFinitePresentation
      _ _ _ _ (@hilbertGraphRigidifiedCut Y.over hY _ N j.left j.w _ hA n d hd)).choose
    (fun T v => hilbertGraphPolarizationData_sheaf Y N j n d hd hH T v)
    (@frameTorsor _ _ _ _ _ _ _ _ _ _
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd)
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd).unmarked.locallyOfFinitePresentation
      _ _ _ _ (@hilbertGraphRigidifiedCut Y.over hY _ N j.left j.w _ hA n d hd)).choose_spec.2.2.2.choose_spec.choose
    ⟨(@frameTorsor _ _ _ _ _ _ _ _ _ _
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd)
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd).unmarked.locallyOfFinitePresentation
      _ _ _ _ (@hilbertGraphRigidifiedCut Y.over hY _ N j.left j.w _ hA n d hd)).choose_spec.1,
    (@frameTorsor _ _ _ _ _ _ _ _ _ _
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd)
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd).unmarked.locallyOfFinitePresentation
      _ _ _ _ (@hilbertGraphRigidifiedCut Y.over hY _ N j.left j.w _ hA n d hd)).choose_spec.2.1,
    (@frameTorsor _ _ _ _ _ _ _ _ _ _
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd)
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd).unmarked.locallyOfFinitePresentation
      _ _ _ _ (@hilbertGraphRigidifiedCut Y.over hY _ N j.left j.w _ hA n d hd)).choose_spec.2.2.1,
    (@frameTorsor _ _ _ _ _ _ _ _ _ _
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd)
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd).unmarked.locallyOfFinitePresentation
      _ _ _ _ (@hilbertGraphRigidifiedCut Y.over hY _ N j.left j.w _ hA n d hd)).choose_spec.2.2.2.choose,
    (@frameTorsor _ _ _ _ _ _ _ _ _ _
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd)
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd).unmarked.locallyOfFinitePresentation
      _ _ _ _ (@hilbertGraphRigidifiedCut Y.over hY _ N j.left j.w _ hA n d hd)).choose_spec.2.2.2.choose_spec.choose_spec⟩
  obtain ⟨fine, s, r, main⟩ := key
  exact ⟨fine, s, r, fun V p hp h => main p hp _ h⟩

end HodgeAtoms
