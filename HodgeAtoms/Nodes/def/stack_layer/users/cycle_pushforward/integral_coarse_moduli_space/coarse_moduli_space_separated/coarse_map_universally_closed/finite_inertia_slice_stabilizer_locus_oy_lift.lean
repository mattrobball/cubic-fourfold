module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans

/-!
# The field point lifts to the stabilizer-preserving locus on the atlas

Step of `finite_inertia_slice_stabilizer_locus_open`: given a scheme `U` and a morphism
`o : U ⟶ U0` characterised by the automorphism-group condition (see
`finite_inertia_slice_stabilizer_locus_characterization`), the field point `oy` of `W0` at which
`f0` induces a bijection on automorphism groups after every base change `Sy' ⟶ Sy` lifts to `U`
after an extension of its field. Surjectivity of `a0` on point spaces gives a lift to `U0` only
after such an extension; its object agrees with `oy` over a common field, so it has bijective
automorphism map after every base change to that field, and the characterisation puts the lift
in `U`. Only surjectivity on points, the field hypothesis on `Sy`, the after-every-base-change
bijectivity at `oy` and the criterion for `o` are used.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Given stacks `X` and `W0`, a morphism `a0` from the stack of a scheme `U0` to `W0`
surjective on point spaces, a morphism `f0 : W0 ⟶ X`, a field point `oy` of `W0` at which `f0`
is bijective on automorphism groups after every base change, and a morphism `o : U ⟶ U0`
characterised by that automorphism-group condition for objects obtained via `a0`, the field
point `oy` lifts to `U` after a field extension: there is a field `spectrum` `Sy'`, a map
`Sy' ⟶ Sy`, and a map `Sy' ⟶ U` whose image in `W0` is isomorphic to the pullback of `oy` along
`Sy' ⟶ Sy`. -/
@[blueprint "finite_inertia_slice_stabilizer_locus_oy_lift"]
theorem finiteInertia_sliceStabilizerLocusOpen_oyLift (X W0 : StackInGroupoids.{u})
    (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (f0 : StackInGroupoids.Hom W0 X)
    (ha0surj : ∀ y : dmFiniteTypeProperStacks.points W0,
      y ∈ Set.range (Classical.choose (stackPoints_map_continuous a0)))
    (Sy : Scheme.{u}) (hSy : IsSpecOfField Sy)
    (oy : W0.toSchPseudofunctor.obj ⟨op Sy⟩)
    (hstabgeo : ∀ {T : Scheme.{u}} (v : T ⟶ Sy), Function.Bijective
      (fun (α : ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj oy) ⟶
          ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj oy)) =>
        (f0.app ⟨op T⟩).toFunctor.map α))
    (U : Scheme.{u}) (o : U ⟶ U0)
    (hchar : ∀ (T : Scheme.{u}) (u : T ⟶ U0),
      (∃ w : T ⟶ U, w ≫ o = u) ↔
      ∀ (S : Scheme.{u}) (g : S ⟶ T),
        Function.Bijective
          (fun (α : ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
              ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
                ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) ⟶
            ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
              ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
                ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))))) =>
            (f0.app ⟨op S⟩).toFunctor.map α)) :
    ∃ (Sy' : Scheme.{u}) (_hSy' : IsSpecOfField Sy') (g : Sy' ⟶ Sy) (v : Sy' ⟶ U),
      Nonempty
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (v ≫ o))).vcomp a0).app
            ⟨op Sy'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Sy'))) ≅
          ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj oy)) := by
  classical
  -- Transport of bijectivity on automorphism groups along an isomorphism.
  have htrans : ∀ {T : Scheme.{u}} {a b : W0.toSchPseudofunctor.obj ⟨op T⟩} (e : a ≅ b),
      Function.Bijective (fun (α : b ⟶ b) => (f0.app ⟨op T⟩).toFunctor.map α) →
      Function.Bijective (fun (α : a ⟶ a) => (f0.app ⟨op T⟩).toFunctor.map α) := by
    intro T a b e h
    constructor
    · intro α β hαβ
      have hc : e.inv ≫ α ≫ e.hom = e.inv ≫ β ≫ e.hom := by
        apply h.injective
        simp only [Functor.map_comp]
        exact congrArg (fun δ => (f0.app ⟨op T⟩).toFunctor.map e.inv ≫ δ ≫
          (f0.app ⟨op T⟩).toFunctor.map e.hom) hαβ
      calc α = e.hom ≫ (e.inv ≫ α ≫ e.hom) ≫ e.inv := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc,
              Iso.hom_inv_id, Category.comp_id]
        _ = e.hom ≫ (e.inv ≫ β ≫ e.hom) ≫ e.inv := by rw [hc]
        _ = β := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc,
              Iso.hom_inv_id, Category.comp_id]
    · intro δ
      obtain ⟨γ, hγ⟩ := h.surjective
        ((f0.app ⟨op T⟩).toFunctor.map e.inv ≫ δ ≫ (f0.app ⟨op T⟩).toFunctor.map e.hom)
      have hγ' : (f0.app ⟨op T⟩).toFunctor.map γ =
          (f0.app ⟨op T⟩).toFunctor.map e.inv ≫ δ ≫
            (f0.app ⟨op T⟩).toFunctor.map e.hom := hγ
      refine ⟨e.hom ≫ γ ≫ e.inv, ?_⟩
      simp only [Functor.map_comp, hγ', ← Functor.mapIso_hom, ← Functor.mapIso_inv,
        Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  -- Surjectivity on points: a preimage of the class of `oy`, with a field representative.
  obtain ⟨p, hp⟩ := ha0surj (show dmFiniteTypeProperStacks.points W0 from
    (Quot.mk _ ⟨Sy, hSy, oy⟩ : StackPoints W0))
  obtain ⟨a, ha⟩ := StackPoints.exists_rep (X := schemeStack U0) p
  have hspec := (Classical.choose_spec (stackPoints_map_continuous a0)).2 a
  have heq : (Quot.mk _ ⟨a.S, a.isSpecOfField,
        (a0.app ⟨op a.S⟩).toFunctor.obj a.x⟩ : StackPoints W0) =
      Quot.mk _ ⟨Sy, hSy, oy⟩ :=
    hspec.symm.trans
      ((congrArg (Classical.choose (stackPoints_map_continuous a0)) ha).trans hp)
  -- The two representatives agree over one common field spectrum.
  have hrel : StackPoints.Rel (X := W0)
      ⟨a.S, a.isSpecOfField, (a0.app ⟨op a.S⟩).toFunctor.obj a.x⟩ ⟨Sy, hSy, oy⟩ := by
    have hEqv : Equivalence (StackPoints.Rel (X := W0)) :=
      ⟨fun z => StackPoints.rel_iff.mpr ⟨z.S, z.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩,
       fun {a b} h => by
         obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp h
         exact StackPoints.rel_iff.mpr ⟨L, hL, j, i, ⟨e.symm⟩⟩,
       fun {_ _ _} h₁ h₂ => StackPoints.rel_iff.mpr
         (StackPoints.rel_trans (StackPoints.rel_iff.mp h₁) (StackPoints.rel_iff.mp h₂))⟩
    exact hEqv.eqvGen_iff.mp
      (Relation.EqvGen.mono (fun c d hab => StackPoints.rel_iff.mpr hab) _ _
        (Quot.eqvGen_exact heq))
  obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp hrel
  -- The morphism `L ⟶ U0` underlying the preimage, and its image in `W0`.
  let va : a.S ⟶ U0 := a.x.down.as
  let v0 : L ⟶ U0 := i ≫ va
  have hiso : ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map v0)).vcomp a0).app
        ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 L)))) ≅
      ((W0.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj oy) :=
    (Cat.Hom.toNatIso (a0.naturality i.op.toLoc)).app a.x ≪≫ e
  -- The criterion for `o` at `v0`: after every `S ⟶ L`, the automorphism map is bijective.
  have hfact : ∃ w : L ⟶ U, w ≫ o = v0 := by
    refine (hchar L v0).mpr ?_
    intro S k
    have hisoS : ((W0.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map v0)).vcomp a0).app
            ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 L))))) ≅
        ((W0.toSchPseudofunctor.map (k ≫ j).op.toLoc).toFunctor.obj oy) :=
      (W0.toSchPseudofunctor.map k.op.toLoc).toFunctor.mapIso hiso ≪≫
        (Cat.Hom.toNatIso (W0.toSchPseudofunctor.mapComp j.op.toLoc k.op.toLoc)).symm.app oy
    exact htrans hisoS (hstabgeo (k ≫ j))
  obtain ⟨w, hw⟩ := hfact
  refine ⟨L, hL, j, w, ⟨?_⟩⟩
  rw [hw]
  exact hiso

end HodgeAtoms.Stack
