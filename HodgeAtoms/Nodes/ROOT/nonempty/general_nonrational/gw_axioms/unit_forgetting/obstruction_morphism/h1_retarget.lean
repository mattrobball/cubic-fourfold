module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Retarget an extra-mark expansion by composing its contraction with a map
from the contracted curve to the new target. -/
theorem extraMarkFiberDescription_retarget {S V W : Scheme.{u}} {q : V ⟶ S} {p : W ⟶ S}
    {n : ℕ} (F : PrestableMap p (n + 1)) (G : PrestableMap p n)
    (r : F.curve.total ⟶ G.curve.total) (hb : r ≫ G.curve.toBase = F.curve.toBase)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S)
    (hx : extraMarkFiberDescription (Nat.succ_pos n) F G (Iso.refl W) r hb δ hδ)
    (m : G.curve.total ⟶ V) (hm : m ≫ q = G.curve.toBase) :
    let B : PrestableMap q n := ⟨G.curve, m, hm⟩
    let A : PrestableMap q (n + 1) := ⟨F.curve, r ≫ m, by rw [Category.assoc, hm, hb]⟩
    extraMarkFiberDescription (Nat.succ_pos n) A B (Iso.refl V) r hb δ hδ := by
  intro B A
  have h := (extraMarkFiberDescription_iff (Nat.succ_pos n) F G (Iso.refl W) r hb δ hδ).mp hx
  refine (extraMarkFiberDescription_iff (Nat.succ_pos n) A B (Iso.refl V) r hb δ hδ).mpr
    ⟨Category.id_comp q, ?_, h.2.2⟩
  rw [Iso.refl_hom, Category.comp_id]

end HodgeAtoms.Stack
