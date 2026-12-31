module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
import all HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap

/-!
# The map of mixed spaces as the relative morphism of an induced diagram
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

/-- The maps of mixed spaces given by an equivariant map `f : Z ⟶ X` are the relative morphisms of the
diagram induced by the map of action quotients `[Z/T] ⟶ [X/T]` over the classifying stack. -/
theorem exists_inducedDiagram_stage_eq_mixedMap (Z X : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ X.action.action) :
    ∃ θ : ((stackActionQuotientMap Tgrp Z.stack X.stack Z.action X.action f).left ≫
          (stackActionQuotientForget Tgrp X.stack X.action).left :
        (stackActionQuotient Tgrp Z.stack Z.action).X.toSchPseudofunctor ⟶
          (quotientStackOver (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of k))))).X.toSchPseudofunctor) ≅
        (stackActionQuotientForget Tgrp Z.stack Z.action).left,
      ∀ {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d),
        ((⟨stackActionQuotient Tgrp X.stack X.action, stackActionQuotientForget Tgrp X.stack X.action,
            stackActionQuotientMap Tgrp Z.stack X.stack Z.action X.action f, θ⟩ :
          EdidinGrahamRelativeMixedSpaces (stackActionQuotientForget Tgrp Z.stack Z.action)).inducedDiagram
            v d).stage a = a.mixedMap Z X f :=
  ⟨_, fun _ => by rfl⟩

end HodgeAtoms.Stack
