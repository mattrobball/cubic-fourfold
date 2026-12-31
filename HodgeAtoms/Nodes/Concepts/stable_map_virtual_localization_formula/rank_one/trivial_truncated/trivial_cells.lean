module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.trivial_action_mixed_stage_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.def.chow.trivial_action_mixed_stage_projection.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.atlas_section
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.atlas
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.def.stack_layer.trivial_coherent_action_restrict_group
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition

/-!
# The projections of a mixed stage for a trivial action

For a trivial torus action on `F` the quotient `[F/T]` projects to `F`, and the atlas is a section
of this projection. So the principal cover of a mixed stage maps to `F` through the projection of
the stage, and the projections of two stages agree on their common space.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- A map which lifts through a section agrees with the composite through the projection. -/
private def cellOfSection {P Z Q F : StackInGroupoids.{u}} {c : StackInGroupoids.Hom P Z}
    {t : StackInGroupoids.Hom Z Q} {p : StackInGroupoids.Hom P F} {a : StackInGroupoids.Hom F Q}
    {π : StackInGroupoids.Hom Q F} (e : Cell(P, Q; c.vcomp t, p.vcomp a))
    (i : Cell(F, F; a.vcomp π, Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)) :
    Cell(P, F; p, c.vcomp (t.vcomp π)) :=
  (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) p).symm ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) p i.symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) p a π).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e.symm π ≪≫
    Bicategory.associator (B := SchPseudofunctor.{u}) c t π

/-- A 2-cell followed by a map, with the composites bracketed to the right. -/
private def cellOfCommon {W Z Z' Q F : StackInGroupoids.{u}} {c : StackInGroupoids.Hom W Z}
    {t : StackInGroupoids.Hom Z Q} {c' : StackInGroupoids.Hom W Z'} {t' : StackInGroupoids.Hom Z' Q}
    (π : StackInGroupoids.Hom Q F) (e : Cell(W, Q; c.vcomp t, c'.vcomp t')) :
    Cell(W, F; c.vcomp (t.vcomp π), c'.vcomp (t'.vcomp π)) :=
  (Bicategory.associator (B := SchPseudofunctor.{u}) c t π).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e π ≪≫
    Bicategory.associator (B := SchPseudofunctor.{u}) c' t' π

/-- For a trivial action the atlas `F ⟶ [F/G]` followed by the projection `[F/G] ⟶ F` is
isomorphic to the identity. -/
theorem atlas_trivialActionQuotientProjection_iso {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) {d : _}
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F
      (trivialCoherentAction (yonedaGrp.obj G) F.val) (𝟙 _) d) :
    Nonempty (@Iso ((OnBase F).X.toSchPseudofunctor ⟶ (OnBase F).X.toSchPseudofunctor) _
      ((stackActionQuotientAtlasMap G F (trivialCoherentAction (yonedaGrp.obj G) F.val)).left ≫
        (trivialActionQuotientProjection G F d hd).left)
      (𝟙 (OnBase F).X.toSchPseudofunctor)) := by
  let A := trivialCoherentAction (yonedaGrp.obj G) F.val
  have hA : A.restrictGroup (yonedaGrp.map (𝟙 G)) = A :=
    trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 G)) F.val
  obtain ⟨d₁, hd₁⟩ : ∃ d₁ : (stackActionQuotientSlicePresentation G F A).1 ⟶ F.val, HEq d d₁ :=
    ⟨hA ▸ d, (eqRec_heq (φ := fun A' =>
      (stackActionQuotientSlicePresentation G F A').1 ⟶ F.val) hA d).symm⟩
  have hev : IsTorsorQuotientCoconeEvaluationId G F F A (𝟙 _) d₁ :=
    (IsTorsorQuotientCoconeEvaluationId.iff_evaluation (G := G) hd₁).mpr hd
  obtain ⟨i⟩ := quotientEvaluation_atlas_comp G F (𝟙 _) d₁ hev
  obtain ⟨j⟩ := coherentActionUnderlyingMap_id_iso G F A
  have hproj : trivialActionQuotientProjection G F d hd =
      StackOver.ofSliceMap
        (stackActionQuotient_isStack G F A (stackActionQuotientSlicePresentation G F A).1
          (stackActionQuotientSlicePresentation G F A).2.val
          (stackActionQuotientSlicePresentation G F A).2.property).1 F.property.1
        (stackActionQuotient_isStack G F A (stackActionQuotientSlicePresentation G F A).1
          (stackActionQuotientSlicePresentation G F A).2.val
          (stackActionQuotientSlicePresentation G F A).2.property).2 F.property.2 d₁ := by
    have aux : ∀ {A' B : CoherentGroupPresheafAction (yonedaGrp.obj G) F.val} (h : A' = B)
        (d' : (stackActionQuotientSlicePresentation G F A').1 ⟶ F.val)
        (d'' : (stackActionQuotientSlicePresentation G F B).1 ⟶ F.val), HEq d' d'' →
        (congrArg (fun B => StackOver.Hom (stackActionQuotient G F B) (OnBase F)) h).mp
          (StackOver.ofSliceMap
            (stackActionQuotient_isStack G F A' (stackActionQuotientSlicePresentation G F A').1
              (stackActionQuotientSlicePresentation G F A').2.val
              (stackActionQuotientSlicePresentation G F A').2.property).1 F.property.1
            (stackActionQuotient_isStack G F A' (stackActionQuotientSlicePresentation G F A').1
              (stackActionQuotientSlicePresentation G F A').2.val
              (stackActionQuotientSlicePresentation G F A').2.property).2 F.property.2 d') =
          StackOver.ofSliceMap
            (stackActionQuotient_isStack G F B (stackActionQuotientSlicePresentation G F B).1
              (stackActionQuotientSlicePresentation G F B).2.val
              (stackActionQuotientSlicePresentation G F B).2.property).1 F.property.1
            (stackActionQuotient_isStack G F B (stackActionQuotientSlicePresentation G F B).1
              (stackActionQuotientSlicePresentation G F B).2.val
              (stackActionQuotientSlicePresentation G F B).2.property).2 F.property.2 d'' := by
      intro A' B h d' d'' hdd
      subst h
      cases eq_of_heq hdd
      rfl
    exact aux hA d d₁ hd₁
  rw [hproj]
  exact ⟨i ≪≫ j⟩

variable {k : Type u} [Field k] (r : ℕ)

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "qtriv(" F ")" => stackActionQuotientForget Tgrp F
  (trivialCoherentAction (yonedaGrp.obj Tgrp) (Subtype.val F))

/-- The principal cover of a mixed stage maps to `F` through the projection of the stage. -/
theorem principalCover_trivialProjection_iso (F : FppfSliceStack (Spec (CommRingCat.of k))) {v d : ℤ}
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (a : EdidinGrahamStablePair (K := k) r v d)
    (p : StackInGroupoids.Hom (a.principalCover qtriv(F)).X (OnBase F).X)
    (h : IsTwoCartesian (a.principalProjection qtriv(F)).left p (a.toQuotient qtriv(F)).left
      (stackActionQuotientAtlasMap Tgrp F (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)).left) :
    Nonempty (@Iso ((a.principalCover qtriv(F)).X.toSchPseudofunctor ⟶
        (OnBase F).X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory p
      ((a.principalProjection qtriv(F)).left.vcomp (trivialActionMixedProjection r F hdesc a).left)) := by
  obtain ⟨c⟩ := h.twoCell
  obtain ⟨i⟩ := atlas_trivialActionQuotientProjection_iso Tgrp F hdesc
  rw [trivialActionMixedProjection_left]
  exact ⟨cellOfSection c i⟩

/-- On the common space of two mixed stages the two projections to `F` agree. -/
theorem common_trivialProjection_iso (F : FppfSliceStack (Spec (CommRingCat.of k))) {v d : ℤ}
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (a b : EdidinGrahamStablePair (K := k) r v d) :
    Nonempty (@Iso ((a.common b qtriv(F)).X.toSchPseudofunctor ⟶ (OnBase F).X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((a.commonFst b qtriv(F)).left.vcomp (trivialActionMixedProjection r F hdesc a).left)
      ((a.commonSnd b qtriv(F)).left.vcomp (trivialActionMixedProjection r F hdesc b).left)) := by
  rw [trivialActionMixedProjection_left r F hdesc a, trivialActionMixedProjection_left r F hdesc b]
  exact ⟨cellOfCommon (trivialActionQuotientProjection Tgrp F desc hdesc).left
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (a.toQuotient qtriv(F)).left
      (b.toQuotient qtriv(F)).left)⟩

end HodgeAtoms.Stack
