module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalClosed C] [MonoidalClosed D] (G : C ⥤ D) [G.Monoidal] {P O : C} {P' O' : D}

/-- The transported dual comparison is the internal-Hom comparison followed by the map on
targets and precomposition with the inverse identification of the sources. -/
theorem dualityTargetTransport_def (p : G.obj P ≅ P') (u : G.obj O ⟶ O') :
    dualityTargetTransport G p u =
      (G.ihomComparison P).app O ≫ (ihom (G.obj P)).map u ≫ (pre p.inv).app O' := by
  rfl

/-- The transported dual comparison is characterized by its evaluation. -/
theorem uncurry_dualityTargetTransport (p : G.obj P ≅ P') (u : G.obj O ⟶ O') :
    p.hom ▷ _ ≫ uncurry (dualityTargetTransport G p u) =
      Functor.LaxMonoidal.μ G P ((ihom P).obj O) ≫ G.map ((ihom.ev P).app O) ≫ u := by
  rw [dualityTargetTransport_def, ← Category.assoc, uncurry_pre_app, ← comp_whiskerRight_assoc,
    p.hom_inv_id, id_whiskerRight, Category.id_comp, uncurry_natural_right,
    Functor.uncurry_ihomComparison, Category.assoc]

end HodgeAtoms
