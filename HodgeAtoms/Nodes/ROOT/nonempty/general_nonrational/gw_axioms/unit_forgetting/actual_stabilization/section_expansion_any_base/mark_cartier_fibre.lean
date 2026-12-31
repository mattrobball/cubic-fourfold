module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_unit_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_collision_module
import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import StacksFrontier.AlgebraicGeometry.Meromorphic.RegularSectionExistence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.euler

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- Above any local test scheme mapping to the intersection of the two Cartier
divisors, the expansion is the projective line. -/
theorem expansionSheaf_cartierFibre {X : Scheme.{u}} {R : Type u} [CommRing R] [IsLocalRing R]
    (s : Spec (.of R) ⟶ X) (I J : X.IdealSheafData)
    [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hi : I ≤ s.ker) (hj : J ≤ s.ker) :
    ∃ l : projectiveLine R ⟶ projectiveBundle X (expansionSheaf X I J),
      IsPullback l (projectiveLine R ↘ Spec (.of R))
        (projectiveBundle.projection X (expansionSheaf X I J)) s := by
  let F : QuasicoherentSheaf X := ⟨expansionSheaf X I J, inferInstance⟩
  let G := (QuasicoherentSheaf.pullback s).obj F
  let O := Scheme.Modules.unit (Spec (.of R))
  have triv (L : InvertibleSheaf X) : Nonempty ((Scheme.Modules.pullback s).obj L.obj ≅ O) := by
    rw [← InvertibleSheaf.pullback_obj_obj]
    exact Stacks.AlgebraicGeometry.nonempty_iso_unit_of_isInvertible_spec_isLocalRing R
      ((InvertibleSheaf.pullback s).obj L).obj
  obtain ⟨a⟩ := triv hI.toInvertibleSheaf.dual
  obtain ⟨b⟩ := triv hJ.toInvertibleSheaf.dual
  obtain ⟨c⟩ := expansionSheaf_pullback_collision s I J hI hJ hi hj
  have join {A B : (Spec (.of R)).Modules} (i : A ≅ O) (j : B ≅ O) :
      A ⊞ B ≅ O ⊞ O := biprod.mapIso i j
  let e : G.obj ≅ O ⊞ O := eqToIso (QuasicoherentSheaf.pullback_obj_obj s F) ≪≫
    c ≪≫ join a b
  have : G.obj.IsQuasicoherent := G.property
  obtain ⟨k, hk⟩ := projectiveBundle_twoUnits G.obj e
  refine ⟨k.inv ≫ projectiveBundle.pullbackHom s F, ?_⟩
  apply (projectiveBundle.isPullback s F).flip.of_iso k (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
  · rw [Iso.refl_hom, Category.comp_id, hk]
  · simp [F]
  · simp

end HodgeAtoms.Stack
