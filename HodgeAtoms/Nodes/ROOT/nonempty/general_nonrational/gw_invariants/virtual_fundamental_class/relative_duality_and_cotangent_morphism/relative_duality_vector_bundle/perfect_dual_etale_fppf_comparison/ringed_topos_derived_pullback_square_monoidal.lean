module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward

public section

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

attribute [local instance] _root_.Child1

/-- The derived pullback comparison induced by an invertible ringed-topos square is monoidal. -/
@[blueprint "ringed_topos_derived_pullback_square_monoidal"]
theorem ringedToposDerivedPullbackSquareIso_isMonoidal
    (e : RingedToposMorphism.Iso (f.comp g) (h.comp f')) :
    letI := derived_monoidal_structure R
    letI := derived_monoidal_structure R'
    letI := derived_monoidal_structure S
    letI := derived_monoidal_structure S'
    letI := derived_symmetric_monoidal_tensor R
    letI := derived_symmetric_monoidal_tensor R'
    letI := derived_symmetric_monoidal_tensor S
    letI := derived_symmetric_monoidal_tensor S'
    letI := pullback_symmetric_monoidal R S f
    letI := pullback_symmetric_monoidal R' S' f'
    letI := pullback_symmetric_monoidal R R' h
    letI := pullback_symmetric_monoidal S S' g
    NatTrans.IsMonoidal (ringedToposDerivedPullbackSquareIso f f' h g e).hom := by
  let := derived_monoidal_structure R
  let := derived_monoidal_structure R'
  let := derived_monoidal_structure S
  let := derived_monoidal_structure S'
  let := derived_symmetric_monoidal_tensor R
  let := derived_symmetric_monoidal_tensor R'
  let := derived_symmetric_monoidal_tensor S
  let := derived_symmetric_monoidal_tensor S'
  let := pullback_symmetric_monoidal R S f
  let := pullback_symmetric_monoidal R' S' f'
  let := pullback_symmetric_monoidal R R' h
  let := pullback_symmetric_monoidal S S' g
  let := pullback_symmetric_monoidal R S' (f.comp g)
  let := pullback_symmetric_monoidal R S' (h.comp f')
  have hf := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := S) f
  have hf' := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R') (S := S') f'
  have hh := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := R') h
  have hg := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := S) (S := S') g
  have hfg := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := S') (f.comp g)
  have hhf' := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := S') (h.comp f')
  let := hf.choose
  let := hf'.choose
  let := hh.choose
  let := hg.choose
  let := hfg.choose
  let := hhf'.choose
  let := hf.choose_spec
  let := hf'.choose_spec
  let := hh.choose_spec
  let := hg.choose_spec
  let := hfg.choose_spec
  let := hhf'.choose_spec
  let e1 : ringedToposTotalLeftPullback R S' (h.comp f') ≅
      ringedToposTotalLeftPullback R R' h ⋙ ringedToposTotalLeftPullback R' S' f' :=
    totalPullbackCompositionComparison.{w} h f'
  let e2 : ringedToposTotalLeftPullback R S' (f.comp g) ≅
      ringedToposTotalLeftPullback R S' (h.comp f') :=
    totalPullbackTwoMorphismComparison.{w} e
  let e3 : ringedToposTotalLeftPullback R S' (f.comp g) ≅
      ringedToposTotalLeftPullback R S f ⋙ ringedToposTotalLeftPullback S S' g :=
    totalPullbackCompositionComparison.{w} f g
  have : NatTrans.IsMonoidal e1.hom := pullback_monoidal_coherence.{w}.2.1 h f'
  have : NatTrans.IsMonoidal e2.hom := pullback_monoidal_coherence.{w}.2.2 e
  have : NatTrans.IsMonoidal e3.hom := pullback_monoidal_coherence.{w}.2.1 f g
  change NatTrans.IsMonoidal (e1.symm ≪≫ e2.symm ≪≫ e3).hom
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  infer_instance

end HodgeAtoms.Stack
