module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward
public import Mathlib.Analysis.Normed.Order.Lattice
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_flat_pullback_eq_pushforward_inv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.cycle_pushforward_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Cycle-level cancellation for the proper pushforward and flat pullback of a fiberwise
equivalence. -/
@[blueprint "relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel.cycle_quotient"]
theorem equivPushforwardPullbackCycleQuotient
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (e : StackOver.Hom X Y)
    (heEquiv : ∀ S : Scheme.{u}, (e.left.app ⟨op S⟩).toFunctor.IsEquivalence)
    (heProper : IsProperMorphismDMStacks hX hY e)
    (heFlat : IsFlatMorphismDMStacks e.left)
    (hePure : IsPureRelativeDimensionDMStacks e.left 0)
    (k : ℤ)
    (α : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
      rationalEquivalenceSubspace K X hX k) :
    LinearEquiv.cast (R := ℚ)
      (M := fun d : ℤ => rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
        rationalEquivalenceSubspace K X hX d)
      (Int.add_zero k)
      (FlatPullback K hX hY e heFlat 0 hePure k
        ((rationalEquivalenceSubspace K X hX k).mapQ
          (rationalEquivalenceSubspace K Y hY k)
          (cyclePushforward hX hY e heProper k)
          (by
            rw [rationalEquivalenceSubspace_eq K X hX k]
            apply Submodule.span_le.mpr
            rintro _ ⟨W, hW, ν, f, rfl⟩
            exact principal_divisor_pushforward hX hY e heProper k W hW ν f) α)) = α := by
  classical
  have heFib : e.left.IsFiberwiseEquiv :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mpr heEquiv
  haveI : ∀ a : CategoryTheory.LocallyDiscrete (Scheme.{u})ᵒᵖ,
      (e.left.app a).toFunctor.IsEquivalence := by
    intro a
    cases a with
    | mk b =>
      cases b with
      | op T => exact heEquiv T
  obtain ⟨E, hEhom⟩ : ∃ E : Bicategory.Equivalence X.X.toSchPseudofunctor
      Y.X.toSchPseudofunctor, E.hom = e.left :=
    ⟨e.left.equivalenceOfIsEquivalence,
      CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom (η := e.left)⟩
  -- The inverse equivalence over the base, by pointwise preservation of
  -- structure maps.
  let ē : StackOver.Hom Y X := StackOver.Hom.mk' E.inv (fun T x => by
    have h1 : Y.str ((e.left.app (.mk (Opposite.op T))).toFunctor.obj
        ((E.inv.app (.mk (Opposite.op T))).toFunctor.obj x)) =
        X.str ((E.inv.app (.mk (Opposite.op T))).toFunctor.obj x) :=
      e.str_app T _
    have hiso : Nonempty (((e.left.app (.mk (Opposite.op T))).toFunctor.obj
        ((E.inv.app (.mk (Opposite.op T))).toFunctor.obj x)) ≅ x) := by
      let ηc : (E.inv ≫ E.hom).app (.mk (Opposite.op T)) ≅
          (𝟙 Y.X.toSchPseudofunctor :
            Y.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor).app
              (.mk (Opposite.op T)) :=
        Iso.mk (E.counit.hom.as.app (.mk (Opposite.op T)))
          (E.counit.inv.as.app (.mk (Opposite.op T)))
          (congrArg (fun z => z.as.app (.mk (Opposite.op T))) E.counit.hom_inv_id)
          (congrArg (fun z => z.as.app (.mk (Opposite.op T))) E.counit.inv_hom_id)
      have h := (Cat.Hom.toNatIso ηc).app x
      rw [hEhom] at h
      exact ⟨h⟩
    obtain ⟨i⟩ := hiso
    have h2 : Y.str ((e.left.app (.mk (Opposite.op T))).toFunctor.obj
        ((E.inv.app (.mk (Opposite.op T))).toFunctor.obj x)) = Y.str x := by
      unfold StackOver.str
      congr 1
      exact ULift.ext (Discrete.ext (Discrete.eq_of_hom
        (((Y.toBase.app (.mk (Opposite.op T))).toFunctor.mapIso i).hom)))
    exact h1.symm.trans h2)
  have hēleft : ē.left = E.inv := rfl
  have hēApp : ∀ T : Scheme.{u},
      (ē.left.app (.mk (Opposite.op T))).toFunctor.IsEquivalence := by
    intro T
    rw [hēleft]
    let η := Iso.mk (E.unit.hom.as.app (.mk (Opposite.op T)))
      (E.unit.inv.as.app (.mk (Opposite.op T)))
      (congrArg (fun z => z.as.app (.mk (Opposite.op T))) E.unit.hom_inv_id)
      (congrArg (fun z => z.as.app (.mk (Opposite.op T))) E.unit.inv_hom_id)
    let ε := Iso.mk (E.counit.hom.as.app (.mk (Opposite.op T)))
      (E.counit.inv.as.app (.mk (Opposite.op T)))
      (congrArg (fun z => z.as.app (.mk (Opposite.op T))) E.counit.hom_inv_id)
      (congrArg (fun z => z.as.app (.mk (Opposite.op T))) E.counit.inv_hom_id)
    exact Functor.IsEquivalence.mk' (E.hom.app (.mk (Opposite.op T))).toFunctor
      (by exact (CategoryTheory.Cat.Hom.toNatIso ε).symm)
      (by exact (CategoryTheory.Cat.Hom.toNatIso η).symm)
  have hēEquiv : ē.left.IsFiberwiseEquiv :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff ē.left).mpr hēApp
  have hcompY : Nonempty (((show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        ē.left) ≫ (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        e.left)) ≅ 𝟙 Y.X.toSchPseudofunctor) := by
    rw [hēleft, ← hEhom]
    exact ⟨E.counit⟩
  have hcompX : Nonempty (((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        e.left) ≫ (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        ē.left)) ≅ 𝟙 X.X.toSchPseudofunctor) := by
    rw [hēleft, ← hEhom]
    exact ⟨E.unit.symm⟩
  have hēProper : IsProperMorphismDMStacks hY hX ē :=
    (equiv_isProper_flat_pureDimensionZero hY hX ē hēEquiv).1
  have hidProper : IsProperMorphismDMStacks hX hX (𝟙 X.toOver) :=
    dmStackProperIdentity X hX
  -- Cycle-level cancellation: flat pullback after proper pushforward is the identity.
  have hcyc : ∀ x : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k,
      cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2)
          (show k + ((0 : ℕ) : ℤ) = k by simp))
        ((flatPullbackCycleMap hX hY e heFlat 0 hePure
            (flat_pullback_dimension_over_field K hX hY e heFlat 0 hePure) k)
          ((cyclePushforward hX hY e heProper k) x)) = x := by
    intro x
    have hbridge := flatPullbackCycleMap_eq_cyclePushforward_inv_of_isEquivalence
      hX hY e heFib heProper heFlat hePure ē hēEquiv hcompY hēProper k
      ((cyclePushforward hX hY e heProper k) x)
    rw [hbridge]
    have hiso : Nonempty (((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          e.left) ≫ (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          ē.left)) ≅
      ((show X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (𝟙 X.toOver : StackOver.Hom X X).left) ≫
        (show X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (𝟙 X.toOver : StackOver.Hom X X).left))) := by
      obtain ⟨hc⟩ := hcompX
      exact ⟨hc ≪≫ (Bicategory.rightUnitor (𝟙 X.X.toSchPseudofunctor)).symm⟩
    have hcompEq := cyclePushforward_comp_eq_of_iso hX hY hX hX e ē
      (𝟙 X.toOver) (𝟙 X.toOver) heProper hēProper hidProper hidProper hiso k
    have hidpush : cyclePushforward hX hX (𝟙 X.toOver) hidProper k = LinearMap.id :=
      (properCyclePushforwardFunctoriality X hX k).1 hidProper
    have hx := LinearMap.congr_fun hcompEq x
    simp only [LinearMap.comp_apply, hidpush, LinearMap.id_apply] at hx
    exact hx
  -- Pass to the quotient.
  have hcast : ∀ {a b : ℤ} (h : a = b)
      (y : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 a),
      LinearEquiv.cast (R := ℚ)
          (M := fun d : ℤ => rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
            rationalEquivalenceSubspace K X hX d) h
          (Submodule.Quotient.mk y) =
        Submodule.Quotient.mk
          (cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) h) y) := by
    intro a b h y
    subst h
    rfl
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (rationalEquivalenceSubspace K X hX k) α
  rw [← hx]
  rw [FlatPullback_mkQ]
  rw [Submodule.mapQ_apply, Submodule.mapQ_apply]
  rw [hcast, hcyc]

end HodgeAtoms.Stack
