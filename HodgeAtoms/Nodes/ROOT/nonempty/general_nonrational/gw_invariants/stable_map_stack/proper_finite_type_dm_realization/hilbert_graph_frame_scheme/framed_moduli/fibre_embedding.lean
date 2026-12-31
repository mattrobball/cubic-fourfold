module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.basis_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.coordinate_property
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.UniversalProperty

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.HilbertGraph

local notation "Poly(" K "," n ")" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K

variable {K : Type} [Field K] {X : Scheme.{0}} [X.Over (Spec (.of K))] (L : InvertibleSheaf X)
  (e : ℕ) (hRank : Module.finrank K Γ(L.obj, ⊤) = e + 1) (hVery : IsVeryAmple K X L)
  (b : Module.Basis (Fin (e + 1)) K Γ(L.obj, ⊤))

include hRank hVery

/-- A basis of the sections of a very ample line bundle has no common zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.fibre_basis_cover"]
theorem iSup_nonvanishingLocus_basis : ⨆ a, L.obj.nonvanishingLocus (b a) = ⊤ := by
  obtain ⟨j, -, -, α, hα⟩ := veryAmple_basisCompleteLinearSeries L e hRank hVery b
  refine L.iSup_nonvanishingLocus_eq_top_of_pullback (R := K) (fun a => b a) j α fun a => ?_
  rw [Proj.polynomialCoordinateSection_def]
  exact hα a

/-- A map over a field which pulls generating sections of a line bundle back to a basis of the
sections of a very ample line bundle is a closed immersion. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.fibre_embedding"]
theorem isClosedImmersion_of_basis {X' : Scheme.{0}} (q : X' ⟶ Spec (.of K)) [IsSeparated q]
    (x : X ⟶ X') (hx : x ≫ q = X ↘ Spec (.of K)) (M : InvertibleSheaf X')
    (t : Fin (e + 1) → Γ(M.obj, ⊤)) (ht : ⨆ a, M.obj.nonvanishingLocus (t a) = ⊤)
    (θ : (Scheme.Modules.pullback x).obj M.obj ≅ L.obj)
    (hθ : ∀ a, θ.hom.app ⊤ (x.pullbackSectionsLE M.obj ⊤ ⊤ x.preimage_top.ge (t a)) = b a) :
    IsClosedImmersion x := by
  obtain ⟨j, hj, hjb, α, hα⟩ := veryAmple_basisCompleteLinearSeries L e hRank hVery b
  let O : InvertibleSheaf (Proj (Poly(K, e))) :=
    ⟨Proj.twistingSheaf (Poly(K, e)) 1, Proj.isInvertible_twistingSheaf_polynomial 1⟩
  let co : Fin (e + 1) → Γ(O.obj, ⊤) := Proj.polynomialCoordinateSection (R := K) ⊤
  have hco : ∀ a, ((Scheme.Modules.pullbackId _).app O.obj).hom.app ⊤
      ((𝟙 (Proj (Poly(K, e)))).pullbackSectionsLE O.obj ⊤ ⊤ (Scheme.Hom.preimage_top _).ge
        (co a)) = Proj.polynomialCoordinateSection ⊤ a := fun a => by
    rw [Scheme.Hom.pullbackSectionsLE_top]
    exact Scheme.Hom.pullbackSections_id O.obj ⊤ (co a)
  obtain ⟨h, hh, ψ, hψ⟩ := exists_map_of_chart (𝟙 (Proj (Poly(K, e))))
    (Proj.toSpecCoeff (Poly(K, e))) (Iso.refl _) (by simp) O
    ((Scheme.Modules.pullbackId _).app O.obj) co hco q M t ht
  obtain ⟨d, hd⟩ := h.exists_pullbackIso_comp_of_pullback O.obj ⊤ x ⊤ h.preimage_top.ge ψ co t hψ
    (W := ⊤) x.preimage_top.ge
  have hjb' : j ≫ Proj.toSpecCoeff (Poly(K, e)) = X ↘ Spec (.of K) := by
    rw [Proj.toSpecCoeff_def]
    exact hjb
  have hxj : x ≫ h = j := by
    refine map_eq_of_chart (𝟙 (Proj (Poly(K, e)))) (Proj.toSpecCoeff (Poly(K, e))) (Iso.refl _)
      (by simp) O ((Scheme.Modules.pullbackId _).app O.obj) co hco L (fun a => b a) (x ≫ h) j
      (by rw [Category.assoc, hh, hx, hjb']) (d ≪≫ θ) α (fun a => ?_) fun a => ?_
    · rw [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      exact (congrArg (θ.hom.app ⊤) (hd a)).trans (hθ a)
    · exact (congrArg (fun z => α.hom.app ⊤ (j.pullbackSectionsLE O.obj ⊤ ⊤ j.preimage_top.ge z))
        (Proj.polynomialCoordinateSection_def ⊤ a)).trans (hα a)
  have : IsSeparated h := by
    have : IsSeparated (h ≫ Proj.toSpecCoeff (Poly(K, e))) := by rw [hh]; infer_instance
    exact IsSeparated.of_comp h (Proj.toSpecCoeff (Poly(K, e)))
  have : IsClosedImmersion (x ≫ h) := by rw [hxj]; exact hj
  exact IsClosedImmersion.of_comp x h

end HodgeAtoms.HilbertGraph
