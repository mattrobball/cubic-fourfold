module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.detection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.integral_lift
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.to_point

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.unit_chart.api
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- A closed substack of an action quotient induces a replete property on the labelled action. On unit labels this is a closed substack that is the inverse image along the target unit map of a locally lifting Cartesian quotient square for each equivariant map into the action. -/
theorem equivariantClosedSubstack_unit_criteria
    (U : AffineEquivariantDMStack k r)
    (J : ClosedSubstack (stackActionQuotient Tgrp U.stack U.action).X) :
    ∃ (P : U.action.action.ObjectProperty) (C : ClosedSubstack U.toStackOver.X),
      P.IsClosedUnderMapObj ∧ P.IsClosedUnderIsomorphisms ∧
      (∀ (T : Over (Spec (CommRingCat.of k))) (x : U.stack.val.obj ⟨op T⟩),
      P.prop ((yonedaGrp.obj Tgrp).singleObjSection.toFunctor.toPseudofunctor.obj ⟨op T⟩)
        (cast (congrArg (fun F : Pseudofunctor (LocallyDiscrete
          (Over (Spec (CommRingCat.of k)))ᵒᵖ) Cat.{u, u + 1} => ↥(F.obj ⟨op T⟩))
          U.action.restrict.symm) x) ↔
      C.objects.prop ⟨op T.left⟩ ((inclFibre (F := U.stack.val) T.left T.hom).obj x)) ∧
      ∀ (V : AffineEquivariantDMStack k r) (j : V.action.action ⟶ U.action.action),
        ∃ (a : StackInGroupoids.Hom V.toStackOver.X (stackActionQuotient Tgrp V.stack V.action).X)
          (t : StackInGroupoids.Hom U.toStackOver.X (stackActionQuotient Tgrp U.stack U.action).X),
          IsTwoCartesian a (coherentActionUnderlyingMap Tgrp V.stack V.action U.stack U.action j).left
            (equivariantQuotientMap V U j) t ∧ C = J.inverseImage t ∧
          (∀ (T : Scheme.{u}) (b : (stackActionQuotient Tgrp U.stack U.action).X.toSchPseudofunctor.obj ⟨op T⟩),
        ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
          ∃ y : U.toStackOver.X.toSchPseudofunctor.obj ⟨op W⟩,
            Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅
              ((stackActionQuotient Tgrp U.stack U.action).X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj b)) := by
  have hd : SmoothOfRelativeDimension r (Grp.X Tgrp).hom :=
    splitTorusGroup_smoothOfRelativeDimension (k := k) r
  have hsm : Smooth (Grp.X Tgrp).hom :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hd).1
  obtain ⟨Φ, mark, sq⟩ := exists_markedUnitSquares Tgrp U.stack U.action
  obtain ⟨P, hm, hi, agree⟩ := exists_unitLabelChart Tgrp U.stack U.action J Φ mark
  obtain ⟨_, t₀, _, e₀, _⟩ := sq U.stack U.action (𝟙 _)
  refine ⟨P, J.inverseImage t₀, hm, hi, ?_, ?_⟩
  · intro T x
    exact agree t₀ e₀ ⟨T.left, (inclFibre (F := U.stack.val) T.left T.hom).obj x⟩
  · intro V j
    obtain ⟨a, t, cart, et, lift⟩ := sq V.stack V.action j
    refine ⟨a, t, cart, ?_, lift⟩
    apply (J.existsUnique_inverseImage t).unique _ (J.mem_inverseImage_iff t)
    intro T x
    exact (agree t₀ e₀ ⟨T.as.unop, x⟩).symm.trans
      ((agree t et ⟨T.as.unop, x⟩).trans (J.mem_inverseImage_iff t T x))

end HodgeAtoms.Stack
