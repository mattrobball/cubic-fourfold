module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».chow.stack_points.api
public import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- A point of a 2-fibre product over a scheme chart from compatible
points: for `f : X ⟶ Y`, `t : h_T ⟶ Y`, a point `ξ` of `T` and a point `x`
of `X` with `f(x)` equal to the point of `Y` given by `t` at `ξ`, there is
a field spectrum `L` with a point `s₀`, a scheme map `θ : L ⟶ T` with
`θ s₀ = ξ`, an object of `X ×_Y h_T` over `L` mapping to `x` under the
first projection, and a morphism `τ : h_L ⟶ X ×_Y h_T` inducing `θ` after
the second projection whose scheme point at `s₀` is the class of that
object. Step of `dm_stack_base_change_atlas_point`. -/
@[blueprint "dm_stack_base_change_field_point"]
theorem dm_stack_base_change_field_point {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) Y) (ξ : T)
    (x : dmFiniteTypeProperStacks.points X)
    (hx : stackPointsMap f x =
      dmFiniteTypeProperStacks.pointOfScheme Y T t ξ) :
    ∃ (L : Scheme.{u}) (hL : IsSpecOfField L)
      (yL : (StackInGroupoids.twoFiberProduct f t).toSchPseudofunctor.obj (.mk (op L)))
      (θ : L ⟶ T) (s₀ : L)
      (τ : StackInGroupoids.Hom (schemeStack L) (StackInGroupoids.twoFiberProduct f t)),
      stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t)
          (StackPoints.mk ⟨L, hL, yL⟩) = x ∧
      homOfStrongTrans (τ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)) =
        yoneda.map θ ∧
      θ s₀ = ξ ∧
      dmFiniteTypeProperStacks.pointOfScheme (StackInGroupoids.twoFiberProduct f t) L τ s₀ =
        StackPoints.mk ⟨L, hL, yL⟩ := by
  classical
  -- Agreement over a common field, extracted from equality of stack points.
  have heqv : ∀ {A : StackInGroupoids.{u}} {a b : StackFieldPoint A.toSchPseudofunctor},
      Relation.EqvGen StackPoints.Rel a b → StackPoints.Rel a b := by
    intro A a b h
    induction h with
    | rel a b hab => exact hab
    | refl a =>
      exact StackPoints.rel_iff.mpr ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨Iso.refl _⟩⟩
    | symm a b _ ih =>
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp ih
      exact StackPoints.rel_iff.mpr ⟨L, hL, j, i, ⟨e.symm⟩⟩
    | trans a b c _ _ ihab ihbc =>
      exact StackPoints.rel_iff.mpr
        (StackPoints.rel_trans (StackPoints.rel_iff.mp ihab) (StackPoints.rel_iff.mp ihbc))
  have hfield : ∀ {L : Scheme.{u}}, IsSpecOfField L → Subsingleton L ∧ Nonempty L := by
    intro L hL
    obtain ⟨K, hK, ⟨eK⟩⟩ := hL
    let _ := hK.toField
    let e : L ≅ Spec (CommRingCat.of K) := eK
    refine ⟨⟨fun x y => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e x, ← Scheme.hom_inv_apply e y,
      Subsingleton.elim (e.hom x) (e.hom y)]
  -- A field-valued representative of `x`.
  obtain ⟨a, ha⟩ := StackPoints.exists_rep (show StackPoints X from x)
  obtain ⟨S, hS, xobj⟩ := a
  have hxrep : (show StackPoints X from x) = StackPoints.mk ⟨S, hS, xobj⟩ := ha.symm
  -- The two representatives in `Y` of the same point.
  have hRHS : dmFiniteTypeProperStacks.pointOfScheme Y T t ξ =
      StackPoints.mk ⟨Spec (T.residueField ξ),
        ⟨T.residueField ξ, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (Y.toSchPseudofunctor.map (T.fromSpecResidueField ξ).op.toLoc).toFunctor.obj
          ((t.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))⟩ := by
    rw [dmFiniteTypeProperStacks_pointOfScheme]
    rfl
  have hLHS : stackPointsMap f x =
      StackPoints.mk ⟨S, hS, (f.app (.mk (op S))).toFunctor.obj xobj⟩ := by
    rw [hxrep, StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk]
    exact stackPointsMap_mk f S hS xobj
  have hmk2 : StackPoints.mk ⟨Spec (T.residueField ξ),
        ⟨T.residueField ξ, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (Y.toSchPseudofunctor.map (T.fromSpecResidueField ξ).op.toLoc).toFunctor.obj
          ((t.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))⟩ =
      StackPoints.mk ⟨S, hS, (f.app (.mk (op S))).toFunctor.obj xobj⟩ := by
    rw [← hRHS, ← hLHS]
    exact hx.symm
  obtain ⟨L, hL, i, j, ⟨e⟩⟩ :=
    StackPoints.rel_iff.mp (heqv (StackPoints.mk_eq_mk.mp hmk2))
  obtain ⟨hsubL, hneL⟩ := hfield hL
  letI := hsubL
  letI := hneL
  let θ : L ⟶ T := i ≫ T.fromSpecResidueField ξ
  let zL : (schemeStack T).toSchPseudofunctor.obj (.mk (op L)) :=
    show ULift.{u + 1} (Discrete (L ⟶ T)) from ⟨⟨θ⟩⟩
  let xL := (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj xobj
  have hpull : ∀ {S₁ S₂ : Scheme.{u}} (i' : S₁ ⟶ S₂) (t' : S₂ ⟶ T),
      ((schemeStack T).toSchPseudofunctor.map i'.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S₂ ⟶ T)) from ⟨⟨t'⟩⟩) =
        (show ULift.{u + 1} (Discrete (S₁ ⟶ T)) from ⟨⟨i' ≫ t'⟩⟩) := by
    intro S₁ S₂ i' t'
    rfl
  have hpull_id : ∀ {S' : Scheme.{u}} (t' : S' ⟶ T),
      ((schemeStack T).toSchPseudofunctor.map t'.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) =
        (show ULift.{u + 1} (Discrete (S' ⟶ T)) from ⟨⟨t'⟩⟩) := by
    intro S' t'
    rw [hpull t' (𝟙 T), Category.comp_id]
  -- The identification of the two images in `Y` over `L`.
  have eW : (f.app (.mk (op L))).toFunctor.obj xL ≅
      (t.app (.mk (op L))).toFunctor.obj zL :=
    (Cat.Hom.toNatIso (f.naturality j.op.toLoc)).app xobj ≪≫
    e.symm ≪≫
    (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapComp (T.fromSpecResidueField ξ).op.toLoc
      i.op.toLoc)).symm.app _ ≪≫
    (Cat.Hom.toNatIso (t.naturality θ.op.toLoc)).symm.app
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) ≪≫
    (t.app (.mk (op L))).toFunctor.mapIso (eqToIso (hpull_id θ))
  let yL : (StackInGroupoids.twoFiberProduct f t).toSchPseudofunctor.obj (.mk (op L)) :=
    Limits.CategoricalPullback.mk xL zL eW
  let τ : StackInGroupoids.Hom (schemeStack L) (StackInGroupoids.twoFiberProduct f t) :=
    pointTrans (StackInGroupoids.twoFiberProduct f t).toSchPseudofunctor L yL
  -- The first projection of the class of `yL` is `x`.
  have hfst : stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t)
        (StackPoints.mk ⟨L, hL, yL⟩) = x := by
    have h1 : stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t)
          (StackPoints.mk ⟨L, hL, yL⟩) =
        StackPoints.mk ⟨L, hL, xL⟩ := by
      rw [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk]
      exact stackPointsMap_mk _ L hL yL
    rw [h1, StackPoints.mk_eq_of_pullback_iso hL hS hL (𝟙 L) j
      ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId (.mk (op L)))).app xL)]
    exact ha
  -- The second projection of `τ` is induced by `θ`.
  have hτθ : homOfStrongTrans
      (τ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)) = yoneda.map θ := by
    ext b x
    have hiso := (Cat.Hom.toNatIso
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).naturality
        (pt (yoneda.obj L) ⟨⟨x⟩⟩).op.toLoc)).app yL
    have heq := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom hiso.hom
    change (homOfStrongTrans (τ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))).app b x =
      (yoneda.map θ).app b x
    exact (homOfStrongTrans_app (τ.vcomp
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)) b x).trans heq
  -- The scheme point of `τ` at the chosen point of `L` is the class of `yL`.
  have hτid : (τ.app (.mk (op L))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (L ⟶ L)) from ⟨⟨𝟙 L⟩⟩) =
      ((StackInGroupoids.twoFiberProduct f t).toSchPseudofunctor.map
        (𝟙 L).op.toLoc).toFunctor.obj yL := rfl
  have hτpt : dmFiniteTypeProperStacks.pointOfScheme
        (StackInGroupoids.twoFiberProduct f t) L τ (Classical.arbitrary L) =
      StackPoints.mk ⟨L, hL, yL⟩ := by
    rw [dmFiniteTypeProperStacks_pointOfScheme, StackPoints.ofScheme_eq_ofObj,
      StackPoints.ofObj_eq_quot_mk, StackPoints.mk_eq_quot_mk]
    apply StackPoints.sound
    apply StackPoints.rel_iff.mpr
    refine ⟨Spec (L.residueField (Classical.arbitrary L)),
      ⟨L.residueField (Classical.arbitrary L), Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, L.fromSpecResidueField (Classical.arbitrary L), ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso
        ((StackInGroupoids.twoFiberProduct f t).toSchPseudofunctor.mapId
          (.mk (op (Spec (L.residueField (Classical.arbitrary L))))))).app _ ≪≫
      ((StackInGroupoids.twoFiberProduct f t).toSchPseudofunctor.map
        (L.fromSpecResidueField (Classical.arbitrary L)).op.toLoc).toFunctor.mapIso
        (eqToIso hτid) ≪≫
      (Cat.Hom.toNatIso
        ((StackInGroupoids.twoFiberProduct f t).toSchPseudofunctor.mapComp
          (𝟙 L).op.toLoc (L.fromSpecResidueField (Classical.arbitrary L)).op.toLoc)).symm.app
        yL ≪≫
      eqToIso (congrArg (fun u => ((StackInGroupoids.twoFiberProduct f t).toSchPseudofunctor.map
        u.op.toLoc).toFunctor.obj yL) (Category.comp_id _))
  refine ⟨L, hL, yL, θ, Classical.arbitrary L, τ, hfst, hτθ, ?_, hτpt⟩
  show T.fromSpecResidueField ξ (i (Classical.arbitrary L)) = ξ
  exact T.fromSpecResidueField_apply ξ _

end HodgeAtoms.Stack
