module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.family_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_comparison
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- A map of a proper family to a separated family is a closed immersion when a further projection
pulls generating sections of a line bundle back to sections restricting to a basis on every
geometric fibre. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.coordinate_embedding"]
theorem isClosedImmersion_of_projection {C S Z Q : Scheme.{0}} (π : C ⟶ S) [IsProper π]
    (A : InvertibleSheaf C) (e : ℕ) (s : Fin (e + 1) → Γ(A.obj, ⊤))
    (hfib : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (.of K) ⟶ S),
      letI : (pullback π y).Over (Spec (.of K)) := ⟨pullback.snd π y⟩
      let A' := (InvertibleSheaf.pullback (pullback.fst π y)).obj A
      Module.finrank K Γ(A'.obj, ⊤) = e + 1 ∧ IsVeryAmple K (pullback π y) A' ∧
        ∃ b : Module.Basis (Fin (e + 1)) K Γ(A'.obj, ⊤), ∀ a, b a =
          (pullback.fst π y).pullbackSectionsLE A.obj ⊤ ⊤ (Scheme.Hom.preimage_top _).ge (s a))
    (z : Z ⟶ S) [IsSeparated z] (g : C ⟶ Z) (hg : g ≫ z = π) (k : Z ⟶ Q) (p : C ⟶ Q)
    (hk : g ≫ k = p) (O : InvertibleSheaf Q) (x : Fin (e + 1) → Γ(O.obj, ⊤))
    (hx : ⨆ a, O.obj.nonvanishingLocus (x a) = ⊤)
    (ψ : (Scheme.Modules.pullback p).obj O.obj ≅ A.obj)
    (hψ : ∀ a, ψ.hom.app ⊤ (p.pullbackSectionsLE O.obj ⊤ ⊤ p.preimage_top.ge (x a)) = s a) :
    IsClosedImmersion g := by
  let θ : (Scheme.Modules.pullback g).obj ((InvertibleSheaf.pullback k).obj O).obj ≅ A.obj :=
    (Scheme.Modules.pullbackComp g k).app O.obj ≪≫ (Scheme.Modules.pullbackCongr hk).app O.obj ≪≫ ψ
  refine isClosedImmersion_of_fibres π A e s hfib z g hg ((InvertibleSheaf.pullback k).obj O)
    (fun a => k.pullbackSectionsLE O.obj ⊤ ⊤ k.preimage_top.ge (x a))
    (O.iSup_nonvanishingLocus_pullbackSectionsLE_eq_top x hx k) θ fun a => ?_
  have h1 := pullback_comparison_section g k p hk O.obj (x a)
  exact (congrArg (ψ.hom.app ⊤) h1).trans (hψ a)

end HodgeAtoms.HilbertGraph
