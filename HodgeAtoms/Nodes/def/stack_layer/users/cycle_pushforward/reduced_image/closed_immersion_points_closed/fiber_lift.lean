module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.closed_inclusion_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_immersion_points_closed.fiber_lift.point_lemmas
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.points_map_unique
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A point of a closed immersion lying over a scheme point lifts to the 2-fibre product. -/
@[blueprint "reduced_image.closed_immersion_points_closed.fiber_lift"]
theorem IsClosedImmersion.fiberPointFactorization
    {X Y : StackInGroupoids.{u}} (i : StackInGroupoids.Hom X Y)
    (hi : IsClosedImmersion i) (U : Scheme.{u})
    (q : StackInGroupoids.Hom (schemeStack U) Y)
    (f : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hf : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      f (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T
          (Pseudofunctor.StrongTrans.vcomp t i) s) :
    let W := twoFibreProductStack i q
    let π₁ : StackInGroupoids.Hom W X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i q
    let π₂ : StackInGroupoids.Hom W (schemeStack U) := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i q
    let g : StackPoints W → StackPoints X :=
      Classical.choose (points_map_continuous (X := W) (Y := X) π₁)
    let g₂ : StackPoints W → StackPoints (schemeStack U) :=
      Classical.choose (points_map_continuous (X := W) (Y := schemeStack U) π₂)
    ∃ (Z : Scheme.{u}) (j : Z ⟶ U) (ψ : Z ≃ₜ StackPoints W),
      AlgebraicGeometry.IsClosedImmersion j ∧
      (∀ z : Z, f (g (ψ z)) =
        dmFiniteTypeProperStacks.pointOfScheme Y U q (j z)) ∧
      (∀ z : Z, g₂ (ψ z) = StackPoints.ofScheme (𝟙 (schemeStack U)) (j z)) ∧
      (∀ (x : StackPoints X) (u : U),
        f x = dmFiniteTypeProperStacks.pointOfScheme Y U q u →
          ∃ z : Z, g (ψ z) = x ∧ j z = u) := by
  classical
  let W := twoFibreProductStack i q
  let π₁ : StackInGroupoids.Hom W X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i q
  let π₂ : StackInGroupoids.Hom W (schemeStack U) := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i q
  let g : StackPoints W → StackPoints X :=
    Classical.choose (points_map_continuous (X := W) (Y := X) π₁)
  let g₂ : StackPoints W → StackPoints (schemeStack U) :=
    Classical.choose (points_map_continuous (X := W) (Y := schemeStack U) π₂)
  have hstackPointsMap_ofScheme : ∀ {Y' : StackInGroupoids.{u}}
      (π : StackInGroupoids.Hom W Y') (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) W) (s : T),
      stackPointsMap π (dmFiniteTypeProperStacks.pointOfScheme W T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y' T (t.vcomp π) s := by
    intro Y' π T t s
    show stackPointsMap π (StackPoints.ofScheme t s) = StackPoints.ofScheme (t.vcomp π) s
    have hL : stackPointsMap π (StackPoints.ofScheme t s) =
        (Quot.mk _
          ⟨Spec (T.residueField s),
            ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (π.app (.mk (op (Spec (T.residueField s))))).toFunctor.obj
              ((W.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
                ((t.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))⟩ : StackPoints Y') := by
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
      exact stackPointsMap_mk π _ _ _
    rw [hL, StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
    refine Quot.sound ⟨Spec (T.residueField s),
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso
        (Y'.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
      (Cat.Hom.toNatIso
        (π.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
      (Cat.Hom.toNatIso
        (Y'.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField s)))))).symm.app _
  have hg_eq : g = stackPointsMap π₁ :=
    points_map_unique π₁
      (Classical.choose_spec (points_map_continuous (X := W) (Y := X) π₁)).2
      (hstackPointsMap_ofScheme π₁)
  have hg₂_eq : g₂ = stackPointsMap π₂ :=
    points_map_unique π₂
      (Classical.choose_spec (points_map_continuous (X := W) (Y := schemeStack U) π₂)).2
      (hstackPointsMap_ofScheme π₂)
  obtain ⟨Z, j, ψ, hj, hfactor, hsecond⟩ :=
    IsClosedImmersion.fiberPointFactorization_projections i hi U q f hf
  refine ⟨Z, j, ψ, hj, ?_, ?_, ?_⟩
  · intro z
    show f (g (ψ z)) = dmFiniteTypeProperStacks.pointOfScheme Y U q (j z)
    rw [hg_eq]
    exact hfactor z
  · intro z
    show g₂ (ψ z) = StackPoints.ofScheme (𝟙 (schemeStack U)) (j z)
    rw [hg₂_eq]
    exact hsecond z
  · intro x u hxu
    obtain ⟨w, hw₁, hw₂⟩ :=
      IsClosedImmersion.fiberPointCompatibleLift i hi U q f hf x u hxu
    refine ⟨ψ.symm w, ?_, ?_⟩
    · show g (ψ (ψ.symm w)) = x
      rw [hg_eq]
      simpa using hw₁
    · have hψ : ψ (ψ.symm w) = w := ψ.apply_symm_apply w
      have hpoint : StackPoints.ofScheme (𝟙 (schemeStack U)) u =
          StackPoints.ofScheme (𝟙 (schemeStack U)) (j (ψ.symm w)) :=
        hw₂.symm.trans ((congrArg (stackPointsMap π₂) hψ.symm).trans (hsecond (ψ.symm w)))
      obtain ⟨e, he, _⟩ := closedInclusion_schemeHomeo U
      apply e.injective
      rw [he, he]
      exact hpoint.symm

end HodgeAtoms.Stack
