module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import Mathlib.NumberTheory.NumberField.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_flat_pullback_eq_pushforward_inv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.cycle_pushforward_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Cycle-level cancellation for a fibrewise equivalence: proper pushforward
along `e` after flat pullback along `e` (of pure relative dimension zero) is the
identity on rational cycles, up to the `m + 0 = m` reindexing. The Chow-level
statement `rationalChowFlatPullback_comp_pushforward_of_isEquivalence` only
gives this modulo rational equivalence, which is not enough here; at cycle
level the inverse-image components along an equivalence correspond bijectively
with generic length one, and the reduced image of each component under `e` is
the original substack with coarse degree one. This is a missing lemma for the
transport child `cyclePushforward_flatPullback_equiv_transport`; see its node. -/
@[blueprint "equiv_cycle_pushforward_comp_flat_pullback"]
theorem cyclePushforward_comp_flatPullback_of_isEquivalence
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (e : StackOver.Hom X Y) (heEquiv : e.left.IsFiberwiseEquiv)
    (heProper : IsProperMorphismDMStacks hX hY e)
    (heFlat : IsFlatMorphismDMStacks e.left)
    (heDim : IsPureRelativeDimensionDMStacks e.left 0)
    (m : ℤ) (β : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 m) :
    cast (congrArg (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2)
        (show m + ((0 : ℕ) : ℤ) = m by simp))
      ((cyclePushforward hX hY e heProper (m + ((0 : ℕ) : ℤ)))
        ((flatPullbackCycleMap hX hY e heFlat 0 heDim
            (flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim) m) β)) = β := by
  classical
  have heApp : ∀ T : Scheme.{u},
      (e.left.app (.mk (Opposite.op T))).toFunctor.IsEquivalence :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp heEquiv
  haveI : ∀ a : CategoryTheory.LocallyDiscrete (Scheme.{u})ᵒᵖ,
      (e.left.app a).toFunctor.IsEquivalence := by
    intro a
    cases a with
    | mk b =>
      cases b with
      | op T => exact heApp T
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
  have hcomp : Nonempty (((show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        ē.left) ≫ (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        e.left)) ≅ 𝟙 Y.X.toSchPseudofunctor) := by
    rw [hēleft, ← hEhom]
    exact ⟨E.counit⟩
  have hēProper : IsProperMorphismDMStacks hY hX ē :=
    (equiv_isProper_flat_pureDimensionZero hY hX ē hēEquiv).1
  have hidProper : IsProperMorphismDMStacks hY hY (𝟙 Y.toOver) :=
    dmStackProperIdentity Y hY
  have hbridge := flatPullbackCycleMap_eq_cyclePushforward_inv_of_isEquivalence
    hX hY e heEquiv heProper heFlat heDim ē hēEquiv hcomp hēProper m β
  have hgen : ∀ {a b : ℤ} (h : a = b)
      (x : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 a),
      cast (congrArg (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2) h)
          ((cyclePushforward hX hY e heProper a) x) =
        (cyclePushforward hX hY e heProper b)
          (cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) h) x) := by
    intro a b h x
    subst h
    rfl
  rw [hgen (show m + ((0 : ℕ) : ℤ) = m by simp), hbridge]
  have hiso : Nonempty (((show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from ē.left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from e.left)) ≅
      ((show Y.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (𝟙 Y.toOver : StackOver.Hom Y Y).left) ≫
        (show Y.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (𝟙 Y.toOver : StackOver.Hom Y Y).left))) := by
    obtain ⟨hc⟩ := hcomp
    exact ⟨hc ≪≫ (Bicategory.rightUnitor (𝟙 Y.X.toSchPseudofunctor)).symm⟩
  have hcompEq := cyclePushforward_comp_eq_of_iso hY hX hY hY ē e (𝟙 Y.toOver) (𝟙 Y.toOver)
    hēProper heProper hidProper hidProper hiso m
  have hidpush : cyclePushforward hY hY (𝟙 Y.toOver) hidProper m = LinearMap.id :=
    (properCyclePushforwardFunctoriality Y hY m).1 hidProper
  have hβ := LinearMap.congr_fun hcompEq β
  simp only [LinearMap.comp_apply, hidpush] at hβ
  exact hβ

end HodgeAtoms.Stack
