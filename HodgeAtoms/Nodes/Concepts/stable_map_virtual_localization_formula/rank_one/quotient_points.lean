module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.quotient_preimage_irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

/-!
# The points of an action quotient and equivariant maps

The points of the stack map onto the points of its quotient, and one such map on the target commutes
with the maps of quotients of all equivariant maps into it.
-/

public section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- Maps of stacks with isomorphic values on objects induce the same map on points. -/
theorem stackPointsMap_eq_of_obj_iso {X Y : StackInGroupoids.{u}} (φ ψ : StackInGroupoids.Hom X Y)
    (h : ∀ (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op T⟩),
      Nonempty ((φ.app ⟨op T⟩).toFunctor.obj x ≅ (ψ.app ⟨op T⟩).toFunctor.obj x)) :
    stackPointsMap φ = stackPointsMap ψ := by
  funext p
  induction p using Quot.ind with
  | mk a =>
    obtain ⟨e⟩ := h a.S a.x
    have hm := StackPoints.mk_eq_of_pullback_iso (X := Y) a.isSpecOfField a.isSpecOfField
      a.isSpecOfField (𝟙 a.S) (𝟙 a.S)
      ((Y.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso e)
    rw [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk] at hm
    exact (stackPointsMap_mk φ a.S a.isSpecOfField a.x).trans
      (hm.trans (stackPointsMap_mk ψ a.S a.isSpecOfField a.x).symm)

variable {S : Scheme.{u}}

/-- Objects of an action quotient over `T` are isomorphic if their images in the total category of
the quotient are isomorphic over `T`. -/
private theorem nonempty_iso_of_total (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (T : Scheme.{u}) (a b : (stackActionQuotient G X A).X.toSchPseudofunctor.obj ⟨op T⟩)
    (e : (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
        (stackActionQuotientSlicePresentation G X A).2.val.functor).obj ⟨T, a⟩ ≅
      (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
        (stackActionQuotientSlicePresentation G X A).2.val.functor).obj ⟨T, b⟩)
    (he : ∃ h, (stackActionQuotientProjection G A ⋙ Over.forget S).map e.hom = eqToHom h) :
    Nonempty (a ≅ b) := by
  have := sliceExtensionTotalComparison_isEquivalence (stackActionQuotientSlicePresentation G X A).1
  let cP := sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
    (stackActionQuotientSlicePresentation G X A).2.val.functor
  let x : (sliceExtension (stackActionQuotientSlicePresentation G X A).1).CoGrothendieck := ⟨T, a⟩
  let z : (sliceExtension (stackActionQuotientSlicePresentation G X A).1).CoGrothendieck := ⟨T, b⟩
  let φ : x ≅ z := cP.preimageIso e
  have hcP : cP ⋙ stackActionQuotientProjection G A ⋙ Over.forget S =
      Pseudofunctor.CoGrothendieck.forget
        (sliceExtension (stackActionQuotientSlicePresentation G X A).1) :=
    (congrArg (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
      · ⋙ Over.forget S) (stackActionQuotientSlicePresentation G X A).2.property).trans
        (totalComparison_forget _)
  have hφ : φ.hom.base = 𝟙 T := by
    have h := Functor.congr_hom hcP φ.hom
    have hmap : (cP ⋙ stackActionQuotientProjection G A ⋙ Over.forget S).map φ.hom =
        (stackActionQuotientProjection G A ⋙ Over.forget S).map e.hom :=
      congrArg (stackActionQuotientProjection G A ⋙ Over.forget S).map (cP.map_preimage _)
    obtain ⟨a₁, h₁⟩ := he
    rw [hmap, h₁] at h
    apply (cancel_epi (eqToHom (Functor.congr_obj hcP x))).1
    apply (cancel_mono (eqToHom (Functor.congr_obj hcP z).symm)).1
    refine (Category.assoc _ _ _).trans (h.symm.trans ?_)
    exact ((congrArg (· ≫ eqToHom _) (Category.comp_id _)).trans (eqToHom_trans _ _)).symm
  have := (stackActionQuotient G X A).X.isGroupoid T
  have key : ∀ m : x ⟶ z, m.base = 𝟙 T → Nonempty (a ≅ b) := by
    rintro ⟨b', m⟩ hb
    change b' = 𝟙 T at hb
    subst hb
    exact ⟨asIso (C := (stackActionQuotient G X A).X.toSchPseudofunctor.obj ⟨op T⟩)
      (m ≫ ((sliceExtension (stackActionQuotientSlicePresentation G X A).1).mapId
        ⟨op T⟩).hom.toNatTrans.app b)⟩
  exact key φ.hom hφ

/-- The quotient map on points may be chosen surjective for a Deligne–Mumford target, with a Cartesian square for every equivariant morphism into it. -/
theorem exists_quotient_points_cartesian (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] [Smooth G.X.hom]
    [QuasiCompact G.X.hom] (Y : FppfSliceStack S)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val) :
    ∃ t : dmFiniteTypeProperStacks.points (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X →
        dmFiniteTypeProperStacks.points (stackActionQuotient G Y D).X,
      (IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X → Function.Surjective t) ∧
      ∀ (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
        (_ : IsDeligneMumford (StackOver.ofSlice X.val X.property.1 X.property.2).X)
        (f : A.action ⟶ D.action),
        ∃ k : dmFiniteTypeProperStacks.points
              (StackOver.ofSlice X.val X.property.1 X.property.2).X →
            dmFiniteTypeProperStacks.points (stackActionQuotient G X A).X,
          Function.Surjective k ∧
          (∃ (u : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
              (stackActionQuotient G X A).X)
            (v : StackInGroupoids.Hom (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
              (stackActionQuotient G Y D).X),
            IsTwoCartesian u (coherentActionUnderlyingMap G X A Y D f).left
              (stackActionQuotientMap G X Y A D f).left v ∧ stackPointsMap v = t) ∧
          ∀ x, stackPointsMap (stackActionQuotientMap G X Y A D f).left (k x) =
            t (stackPointsMap (coherentActionUnderlyingMap G X A Y D f).left x) := by
  obtain ⟨Φ', hΦ', full', ess', H⟩ :=
    exists_equivariantUnitFunctor_natural_of_target D Y.property.1
  obtain ⟨kY, tY, sqY, htY, hkY⟩ :=
    stackActionQuotient_unit_isTwoCartesian_of_unitFunctor G Y D Φ' hΦ' full' ess'
  refine ⟨stackPointsMap kY, fun hY =>
    (stackActionQuotient_unit_points_continuous_open_surjective G Y D hY kY tY sqY htY).2.2, fun X A hX f => ?_⟩
  obtain ⟨Φ, hΦ, N, hN, full, ess⟩ := H A X.property.1 f
  obtain ⟨k, t, eK, et, sq, heK, het⟩ := stackActionQuotientMap_isTwoCartesian_of_unitFunctors G X Y
    A D f Φ Φ' hΦ hΦ' N hN full ess full'
  obtain ⟨kX, t₀, sq', ht', hkX⟩ :=
    stackActionQuotient_unit_isTwoCartesian_of_unitFunctor G X A Φ hΦ full ess
  have inv : ∀ {E B : Type _} [Category E] [Category B] (p : E ⥤ B) {x y : E} (i : x ≅ y),
      (∃ e, p.map i.hom = eqToHom e) → ∃ e, p.map i.inv = eqToHom e := fun p _ _ i ⟨e, h⟩ =>
    ⟨e.symm, congrArg Iso.inv (show p.mapIso i = eqToIso e from Iso.ext h)⟩
  have comp : ∀ {E B : Type _} [Category E] [Category B] (p : E ⥤ B) {x y z : E} (i : x ≅ y)
      (j : z ≅ y), (∃ e, p.map i.hom = eqToHom e) → (∃ e, p.map j.hom = eqToHom e) →
      ∃ e, p.map (i ≪≫ j.symm).hom = eqToHom e := fun p _ _ _ i j ⟨e, h⟩ hj => by
    obtain ⟨e', h'⟩ := inv p j hj
    exact ⟨e.trans e', (p.map_comp _ _).trans ((congrArg₂ (fun a b => a ≫ b) h h').trans
      (eqToHom_trans _ _))⟩
  have hk : stackPointsMap k = stackPointsMap kX := stackPointsMap_eq_of_obj_iso _ _ fun T x => by
    obtain ⟨e₁, h₁⟩ := hkX T x
    exact nonempty_iso_of_total G X A T _ _ (eK.app ⟨T, x⟩ ≪≫ e₁.symm)
      (comp _ _ _ (heK ⟨T, x⟩) h₁)
  have ht : stackPointsMap t = stackPointsMap kY := stackPointsMap_eq_of_obj_iso _ _ fun T y => by
    obtain ⟨e₁, h₁⟩ := hkY T y
    exact nonempty_iso_of_total G Y D T _ _ (et.app ⟨T, y⟩ ≪≫ e₁.symm)
      (comp _ _ _ (het ⟨T, y⟩) h₁)
  obtain ⟨cell, -⟩ := sq.exists_lift_isEquivalence
  refine ⟨stackPointsMap k, ?_, ⟨k, t, sq, ht⟩, fun x => ?_⟩
  · rw [hk]
    exact (stackActionQuotient_unit_points_continuous_open_surjective G X A hX kX t₀ sq' ht').2.2
  · have h₁ := congrFun (stackPointsMap_comp_of_iso k (stackActionQuotientMap G X Y A D f).left _
      cell) x
    have h₂ := congrFun (stackPointsMap_comp_of_iso
      (coherentActionUnderlyingMap G X A Y D f).left t _ (Iso.refl _)) x
    exact h₁.trans (h₂.symm.trans (congrFun ht _))

/-- For a stack `Y` with an action of a smooth affine group scheme there is a map from the points of
`Y` to those of the quotient such that, for every equivariant map `f` from a Deligne-Mumford stack
`X`, a surjective map from the points of `X` to those of its quotient commutes with it. -/
theorem exists_quotient_points_map (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] [Smooth G.X.hom]
    [QuasiCompact G.X.hom] (Y : FppfSliceStack S)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val) :
    ∃ t : dmFiniteTypeProperStacks.points (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X →
        dmFiniteTypeProperStacks.points (stackActionQuotient G Y D).X,
      ∀ (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
        (_ : IsDeligneMumford (StackOver.ofSlice X.val X.property.1 X.property.2).X)
        (f : A.action ⟶ D.action),
        ∃ k : dmFiniteTypeProperStacks.points
              (StackOver.ofSlice X.val X.property.1 X.property.2).X →
            dmFiniteTypeProperStacks.points (stackActionQuotient G X A).X,
          Function.Surjective k ∧
          ∀ x, stackPointsMap (stackActionQuotientMap G X Y A D f).left (k x) =
            t (stackPointsMap (coherentActionUnderlyingMap G X A Y D f).left x) := by
  obtain ⟨t, -, h⟩ := exists_quotient_points_cartesian G Y D
  refine ⟨t, fun X A hX f => ?_⟩
  obtain ⟨k, hk, -, hcomm⟩ := h X A hX f
  exact ⟨k, hk, hcomm⟩

end HodgeAtoms.Stack
