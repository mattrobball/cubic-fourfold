module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.is_closed_immersion_of_is_proper_of_geometric_fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.fibre_embedding
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

variable {C S : Scheme.{0}} (π : C ⟶ S) (A : InvertibleSheaf C) (e : ℕ)
  (s : Fin (e + 1) → Γ(A.obj, ⊤))
  (hfib : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (.of K) ⟶ S),
    letI : (pullback π y).Over (Spec (.of K)) := ⟨pullback.snd π y⟩
    let A' := (InvertibleSheaf.pullback (pullback.fst π y)).obj A
    Module.finrank K Γ(A'.obj, ⊤) = e + 1 ∧ IsVeryAmple K (pullback π y) A' ∧
      ∃ b : Module.Basis (Fin (e + 1)) K Γ(A'.obj, ⊤), ∀ a, b a =
        (pullback.fst π y).pullbackSectionsLE A.obj ⊤ ⊤ (Scheme.Hom.preimage_top _).ge (s a))

include hfib

/-- Sections of a line bundle on a family which restrict to a basis of the sections of a very
ample line bundle on every geometric fibre have no common zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.family_basis_cover"]
theorem iSup_nonvanishingLocus_of_fibres : ⨆ a, A.obj.nonvanishingLocus (s a) = ⊤ := by
  apply eq_top_iff.mpr
  intro c _
  let K := AlgebraicClosure (C.residueField c)
  let t : Spec (.of K) ⟶ C :=
    Spec.map (CommRingCat.ofHom (algebraMap (C.residueField c) K)) ≫ C.fromSpecResidueField c
  let y := t ≫ π
  letI : (pullback π y).Over (Spec (.of K)) := ⟨pullback.snd π y⟩
  obtain ⟨hr, hv, b, hb⟩ := hfib K y
  have hcov := iSup_nonvanishingLocus_basis _ e hr hv b
  let z₀ : Spec (.of K) := IsLocalRing.closedPoint K
  let ζ : Spec (.of K) ⟶ pullback π y := pullback.lift t (𝟙 _) (Category.id_comp y).symm
  let z : (pullback π y : Scheme.{0}) := ζ z₀
  have hz : pullback.fst π y z = c := by
    have h1 : pullback.fst π y z = t z₀ := by
      have h0 : ζ ≫ pullback.fst π y = t := pullback.lift_fst _ _ _
      rw [← h0]
      exact (Scheme.Hom.comp_apply ζ (pullback.fst π y) z₀).symm
    rw [h1, Scheme.Hom.comp_apply]
    exact C.fromSpecResidueField_apply c _
  have hzt : z ∈ ⨆ a, (((InvertibleSheaf.pullback (pullback.fst π y)).obj A).obj).nonvanishingLocus
      (b a) := by rw [hcov]; trivial
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hzt
  rw [hb a] at ha
  have ha' : z ∈ (pullback.fst π y) ⁻¹ᵁ A.obj.nonvanishingLocus (s a) := by
    have h2 := (pullback.fst π y).nonvanishingLocus_pullbackSectionsLE (M := A.obj)
      (Scheme.Hom.preimage_top (pullback.fst π y)).ge (s a)
    rw [top_inf_eq] at h2
    exact h2.le ha
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨a, ?_⟩
  rw [← hz]
  exact ha'

/-- A map of a proper family to a separated family which pulls generating sections of a line
bundle back to sections restricting to a basis on every geometric fibre is a closed immersion. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.family_embedding"]
theorem isClosedImmersion_of_fibres [IsProper π] {Z : Scheme.{0}} (z : Z ⟶ S) [IsSeparated z]
    (g : C ⟶ Z) (hg : g ≫ z = π) (M : InvertibleSheaf Z) (t : Fin (e + 1) → Γ(M.obj, ⊤))
    (ht : ⨆ a, M.obj.nonvanishingLocus (t a) = ⊤)
    (θ : (Scheme.Modules.pullback g).obj M.obj ≅ A.obj)
    (hθ : ∀ a, θ.hom.app ⊤ (g.pullbackSectionsLE M.obj ⊤ ⊤ g.preimage_top.ge (t a)) = s a) :
    IsClosedImmersion g := by
  have : IsProper (g ≫ z) := by rw [hg]; infer_instance
  have : IsProper g := IsProper.of_comp g z
  refine isClosedImmersion_of_isProper_of_geometricFiber π z g hg fun K _ _ y => ?_
  letI : (pullback π y).Over (Spec (.of K)) := ⟨pullback.snd π y⟩
  obtain ⟨hr, hv, b, hb⟩ := hfib K y
  let x : pullback π y ⟶ pullback z y := pullback.map π y z y g (𝟙 _) (𝟙 S)
    (by rw [Category.comp_id, hg]) (Category.comp_id y)
  have sq : CommSq x (pullback.fst π y) (pullback.fst z y) g := ⟨pullback.lift_fst _ _ _⟩
  let M' := (InvertibleSheaf.pullback (pullback.fst z y)).obj M
  let t' : Fin (e + 1) → Γ(M'.obj, ⊤) := fun a =>
    (pullback.fst z y).pullbackSectionsLE M.obj ⊤ ⊤ (Scheme.Hom.preimage_top _).ge (t a)
  let θ' : (Scheme.Modules.pullback x).obj M'.obj ≅
      ((InvertibleSheaf.pullback (pullback.fst π y)).obj A).obj :=
    (Scheme.Modules.pullbackCompIsoOfCommSq sq).app M.obj ≪≫
      (Scheme.Modules.pullback (pullback.fst π y)).mapIso θ
  refine isClosedImmersion_of_basis _ e hr hv b (pullback.snd z y) x
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) M' t'
    (M.iSup_nonvanishingLocus_pullbackSectionsLE_eq_top t ht (pullback.fst z y)) θ' fun a => ?_
  have h1 := Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE sq M.obj ⊤ ⊤
    (Scheme.Hom.preimage_top _).ge ⊤ g.preimage_top.ge ⊤ x.preimage_top.ge
    (Scheme.Hom.preimage_top _).ge (t a)
  have h2 := (pullback.fst π y).pullbackSectionsLE_naturality
    ((Scheme.Modules.pullback g).obj M.obj) ⊤ ⊤ (Scheme.Hom.preimage_top _).ge θ.hom
    (g.pullbackSectionsLE M.obj ⊤ ⊤ g.preimage_top.ge (t a))
  have h3 : θ'.hom.app ⊤ (x.pullbackSectionsLE M'.obj ⊤ ⊤ x.preimage_top.ge (t' a)) =
      ((Scheme.Modules.pullback (pullback.fst π y)).map θ.hom).app ⊤
        (((Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app M.obj).app ⊤
          (x.pullbackSectionsLE M'.obj ⊤ ⊤ x.preimage_top.ge (t' a))) := rfl
  rw [h3]
  refine ((congrArg _ h1).trans (h2.trans ?_)).trans (hb a).symm
  exact congrArg _ (hθ a)

end HodgeAtoms.HilbertGraph
