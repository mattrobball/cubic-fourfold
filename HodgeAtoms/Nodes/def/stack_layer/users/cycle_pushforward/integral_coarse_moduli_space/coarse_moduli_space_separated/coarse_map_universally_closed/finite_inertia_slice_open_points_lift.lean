module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Points of the open substack are hit by `a`: a field point of `W` maps to `W0`, where
`a0` is surjective on points, and the defining factorisation property of `W` moves the
`U0`-lift through `o` to `U`. A field-spectrum map to `U` likewise satisfies the lifting
property by saturation, hence lifts to `W`. -/
@[blueprint "finite_inertia_slice_open_points_lift"]
theorem finiteInertia_sliceOpenPointsLift (W0 : StackInGroupoids.{u})
    (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (ha0surj : ∀ y : dmFiniteTypeProperStacks.points W0,
      y ∈ Set.range (Classical.choose (stackPoints_map_continuous a0)))
    (U : Scheme.{u}) (o : U ⟶ U0) (ho : AlgebraicGeometry.IsOpenImmersion o)
    (hsat : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ U0),
      Nonempty ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp a0).app
          ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp a0).app
          ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ U, w ≫ o = u₁) ↔ ∃ w : T ⟶ U, w ≫ o = u₂))
    (W : StackInGroupoids.{u}) (ι : StackInGroupoids.Hom W W0)
    (a : StackInGroupoids.Hom (schemeStack U) W)
    (hcart : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack U0) a
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)) ι a0)
    (haι : ∀ (T : Scheme.{u}) (w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
      Nonempty (((ι.app ⟨op T⟩).toFunctor.obj
          ((a.app ⟨op T⟩).toFunctor.obj w)) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
          ⟨op T⟩).toFunctor.obj w))
    (hfac : ∀ (T : Scheme.{u}) (y : W.toSchPseudofunctor.obj ⟨op T⟩)
      (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ U0),
      Nonempty (((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((ι.app ⟨op T⟩).toFunctor.obj y)) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
          ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
      ∃ w : S ⟶ U, w ≫ o = u)
    (hlift : ∀ (T : Scheme.{u}) (x : W0.toSchPseudofunctor.obj ⟨op T⟩),
      (∀ (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ U0),
        Nonempty (((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
            ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
        ∃ w : S ⟶ U, w ≫ o = u) →
      ∃ y : W.toSchPseudofunctor.obj ⟨op T⟩,
        Nonempty (((ι.app ⟨op T⟩).toFunctor.obj y) ≅ x))
    (hff : ∀ T : Scheme.{u}, Nonempty (((ι.app ⟨op T⟩).toFunctor).FullyFaithful)) :
    (∀ y : dmFiniteTypeProperStacks.points W,
      y ∈ Set.range (Classical.choose (stackPoints_map_continuous a))) ∧
    (∀ (Sy : Scheme.{u}) (_hSy : IsSpecOfField Sy) (v : Sy ⟶ U),
      ∃ ow : W.toSchPseudofunctor.obj ⟨op Sy⟩, Nonempty
        ((ι.app ⟨op Sy⟩).toFunctor.obj ow ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (v ≫ o))).vcomp a0).app
            ⟨op Sy⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Sy))))) := by
  have ha_spec := (Classical.choose_spec (stackPoints_map_continuous a)).2
  have ha0_spec := (Classical.choose_spec (stackPoints_map_continuous a0)).2
  constructor
  · intro y
    obtain ⟨ow, how⟩ := StackPoints.exists_rep y
    obtain ⟨q, hq⟩ := ha0surj (show dmFiniteTypeProperStacks.points W0 from
      StackPoints.mk (⟨ow.S, ow.isSpecOfField,
        (ι.app ⟨op ow.S⟩).toFunctor.obj ow.x⟩ : StackFieldPoint W0.toSchPseudofunctor))
    obtain ⟨⟨S0, hS0, ⟨⟨u0⟩⟩⟩, hb⟩ := StackPoints.exists_rep q
    have hmk : StackPoints.mk (⟨S0, hS0,
          (a0.app ⟨op S0⟩).toFunctor.obj (ULift.up (Discrete.mk u0))⟩ :
          StackFieldPoint W0.toSchPseudofunctor) =
        StackPoints.mk (⟨ow.S, ow.isSpecOfField,
          (ι.app ⟨op ow.S⟩).toFunctor.obj ow.x⟩ :
          StackFieldPoint W0.toSchPseudofunctor) := by
      have step1 : StackPoints.mk (⟨S0, hS0,
            (a0.app ⟨op S0⟩).toFunctor.obj (ULift.up (Discrete.mk u0))⟩ :
            StackFieldPoint W0.toSchPseudofunctor) =
          Classical.choose (stackPoints_map_continuous a0) q := by
        rw [← hb]
        simp only [StackPoints.mk_eq_quot_mk]
        exact (ha0_spec ⟨S0, hS0, ULift.up (Discrete.mk u0)⟩).symm
      have step2 : Classical.choose (stackPoints_map_continuous a0) q =
          StackPoints.mk (⟨ow.S, ow.isSpecOfField,
            (ι.app ⟨op ow.S⟩).toFunctor.obj ow.x⟩ :
            StackFieldPoint W0.toSchPseudofunctor) := hq
      exact step1.trans step2
    have hrel : ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ S0) (j : L ⟶ ow.S),
        Nonempty ((W0.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
            ((a0.app ⟨op S0⟩).toFunctor.obj (ULift.up (Discrete.mk u0))) ≅
          (W0.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
            ((ι.app ⟨op ow.S⟩).toFunctor.obj ow.x)) := by
      have key : ∀ {p q' : StackFieldPoint W0.toSchPseudofunctor},
          Relation.EqvGen StackPoints.Rel p q' →
          ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ p.S) (j : L ⟶ q'.S),
            Nonempty ((W0.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj p.x ≅
              (W0.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj q'.x) := by
        intro p q' heqv
        induction heqv with
        | rel x y h => exact StackPoints.rel_iff.mp h
        | refl x => exact ⟨x.S, x.isSpecOfField, 𝟙 x.S, 𝟙 x.S, ⟨Iso.refl _⟩⟩
        | symm x y _ ih =>
            obtain ⟨L, hL, i, j, ⟨e⟩⟩ := ih
            exact ⟨L, hL, j, i, ⟨e.symm⟩⟩
        | trans x y z _ _ ih1 ih2 => exact StackPoints.rel_trans ih1 ih2
      exact key (StackPoints.mk_eq_mk.mp hmk)
    obtain ⟨L, hL, i, j, ⟨e⟩⟩ := hrel
    obtain ⟨w, hw⟩ := hfac ow.S ow.x L j (i ≫ u0) ⟨e.symm ≪≫
      ((Cat.Hom.toNatIso (a0.naturality i.op.toLoc)).app
        (ULift.up (Discrete.mk u0))).symm⟩
    obtain ⟨ea⟩ := haι L (ULift.up (Discrete.mk w))
    have eW0 : ((ι.app ⟨op L⟩).toFunctor.obj
          ((a.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk w)))) ≅
        ((ι.app ⟨op L⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj ow.x)) := by
      have e1 : (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
            ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk w)) ≅
          (a0.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (w ≫ o))) :=
        Iso.refl _
      have e2 : (a0.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (w ≫ o))) ≅
          (a0.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (i ≫ u0))) :=
        eqToIso (congrArg (fun t : L ⟶ U0 =>
          (a0.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk t))) hw)
      have e3 : (a0.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (i ≫ u0))) ≅
          (W0.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
            ((a0.app ⟨op S0⟩).toFunctor.obj (ULift.up (Discrete.mk u0))) :=
        (Cat.Hom.toNatIso (a0.naturality i.op.toLoc)).app (ULift.up (Discrete.mk u0))
      exact ea ≪≫ e1 ≪≫ e2 ≪≫ e3 ≪≫ e ≪≫
        ((Cat.Hom.toNatIso (ι.naturality j.op.toLoc)).app ow.x).symm
    have eW := (hff L).some.preimageIso eW0
    have hpull : ((W.toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj
          ((a.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk w)))) ≅
        ((W.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj ow.x) :=
      (Cat.Hom.toNatIso (W.toSchPseudofunctor.mapId ⟨op L⟩)).app _ ≪≫ eW
    have hpt_eq : StackPoints.mk (⟨L, hL,
          (a.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk w))⟩ :
          StackFieldPoint W.toSchPseudofunctor) =
        StackPoints.mk ow :=
      StackPoints.mk_eq_of_pullback_iso hL ow.isSpecOfField hL (𝟙 L) j hpull
    refine ⟨show dmFiniteTypeProperStacks.points (schemeStack U) from
      StackPoints.mk (⟨L, hL, ULift.up (Discrete.mk w)⟩ :
        StackFieldPoint (schemeStack U).toSchPseudofunctor), ?_⟩
    rw [← how, ← hpt_eq]
    simp only [StackPoints.mk_eq_quot_mk]
    exact ha_spec ⟨L, hL, ULift.up (Discrete.mk w)⟩
  · intro Sy hSy v
    refine hlift Sy ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (v ≫ o))).vcomp a0).app
      ⟨op Sy⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Sy)))) ?_
    intro S g u hu
    obtain ⟨e⟩ := hu
    have e2 : (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (g ≫ v ≫ o))).vcomp a0).app
          ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S))) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
          ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S))) :=
      (eqToIso (congrArg (fun t : S ⟶ U0 =>
          (a0.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk t)))
        (Category.id_comp (g ≫ v ≫ o)))) ≪≫
      ((Cat.Hom.toNatIso (a0.naturality g.op.toLoc)).app
        (ULift.up (Discrete.mk (v ≫ o)))) ≪≫
      (eqToIso (congrArg (fun t : Sy ⟶ U0 =>
          (W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            ((a0.app ⟨op Sy⟩).toFunctor.obj (ULift.up (Discrete.mk t))))
        (Category.id_comp (v ≫ o)).symm)) ≪≫ e
    exact (hsat S (g ≫ v ≫ o) u ⟨e2⟩).mp ⟨g ≫ v, Category.assoc g v o⟩

end HodgeAtoms.Stack
