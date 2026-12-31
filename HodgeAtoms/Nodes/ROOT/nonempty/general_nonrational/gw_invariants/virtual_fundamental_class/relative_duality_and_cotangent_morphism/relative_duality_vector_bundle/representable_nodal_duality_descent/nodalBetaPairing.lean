module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport.api

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace HodgeAtoms

variable {A A' : Type*} [Category* A] [Category* A'] [MonoidalCategory A]
  [MonoidalCategory A'] [MonoidalClosed A] [MonoidalClosed A']
  (K : A ⥤ A') [K.Monoidal]

/-- Transport of a coefficient built by transposing a pairing. -/
theorem dualTensorTransport_pairing
    {T D ω V : A} {T' D' ω' V' : A'} (s : T ⟶ D ⊗ ω) (q : V ⊗ D ⟶ 𝟙_ A)
    (s' : T' ⟶ D' ⊗ ω') (q' : V' ⊗ D' ⟶ 𝟙_ A')
    (t : K.obj T ⟶ T') (d : K.obj D ⟶ D') (e : K.obj ω ⟶ ω') (x : K.obj V ≅ V')
    (hs : K.map s ≫ δ K D ω ≫ (d ⊗ₘ e) = t ≫ s')
    (hq : δ K V D ≫ (x.hom ⊗ₘ d) ≫ q' = K.map q ≫ η K) :
    K.map (s ≫ (curry q ⊗ₘ 𝟙 ω)) ≫ dualTensorTransport K x e =
      t ≫ s' ≫ (curry q' ⊗ₘ 𝟙 ω') := by
  have hd : K.map (curry q) ≫ dualityTargetTransport K x (η K) = d ≫ curry q' := by
    apply uncurry_injective
    apply (cancel_epi (x.hom ▷ K.obj D)).mp
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry,
      ← tensorHom_def_assoc, ← tensorHom_def_assoc,
      tensorHom_def'_assoc, uncurry_dualityTargetTransport,
      μ_natural_right_assoc, ← K.map_comp_assoc, ← uncurry_eq, uncurry_curry,
      ← hq, Functor.Monoidal.μ_δ_assoc]
  rw [dualTensorTransport_def, K.map_comp, Category.assoc, ← δ_natural_assoc,
    K.map_id, tensorHom_comp_tensorHom, hd, Category.id_comp,
    ← Category.assoc t, ← hs, Category.assoc, Category.assoc,
    tensorHom_comp_tensorHom, Category.comp_id]

/-- Changing the target identification acts contravariantly on the dual. -/
theorem dualTensorTransport_trans_iso {V ω : A} {V' V'' ω' : A'}
    (x : K.obj V ≅ V') (y : V' ≅ V'') (e : K.obj ω ⟶ ω') :
    dualTensorTransport K (x ≪≫ y) e =
      dualTensorTransport K x e ≫ ((pre y.inv).app (𝟙_ A') ⊗ₘ 𝟙 ω') := by
  rw [dualTensorTransport_def, dualTensorTransport_def, Category.assoc,
    tensorHom_comp_tensorHom, Category.comp_id, dualityTargetTransport_def,
    dualityTargetTransport_def, Iso.trans_inv, pre_map, NatTrans.comp_app,
    Category.assoc, Category.assoc]

end HodgeAtoms
