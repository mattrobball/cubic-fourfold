module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.OpenImmersion

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_stabilizer_locus_bijective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_stabilizer_locus_characterization
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_stabilizer_locus_oy_lift

/-!
# The stabilizer-preserving locus, cut out on the presenting atlas (Stacks 0DUA)

Stacks Project, Morphisms of Stacks, Lemma 101.45.4 (Tag 0DUA): for a representable,
unramified morphism `f0 : W0 ⟶ X` of algebraic stacks with `X` of finite (hence proper)
inertia, the locus of points of `W0` at which `f0` induces an isomorphism on automorphism
groups is open.  Pulled back along the presenting atlas `a0 : h_U0 ⟶ W0` it is a saturated
open subscheme `U` of `U0`: factorisation of a lift of a point of `W0` through `U` depends
only on the point represented, and a point of `W0 ⊂ locus` whose lifts to `U0` all factor
through `U` has `f0` bijective on automorphisms.  The field point `oy`, at which `f0` induces
an isomorphism of automorphism group algebraic spaces (Stacks, Tag 0DTV), lies in the locus;
after a field extension `Sy' ⟶ Sy` it lifts to `U` (surjectivity on point spaces gives a lift
only after such an extension, not necessarily over `Sy` itself).
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Given `W0` presented by a finite groupoid `R0 ⇒ U0` with atlas `a0` and a representable,
etale morphism `f0 : W0 ⟶ X` to an algebraic stack `X` with finite inertia, together with a
field point `oy` of `W0` at which `f0` induces an isomorphism of automorphism group algebraic
spaces (bijective on automorphism groups at `oy` and after every base change `T ⟶ Sy`), there
is a saturated open subscheme `U` of `U0`, still open in an affine scheme, such that every
object of `W0` all of whose lifts to `U0` factor through `U` is a point at which `f0` induces a
bijection on automorphism groups, and the pullback of `oy` along some field extension
`Sy' ⟶ Sy` lifts to `U` (Stacks Project, Tags 0DUA and 0DTV, pulled back along the atlas). -/
@[blueprint "finite_inertia_slice_stabilizer_locus_open"]
theorem finiteInertia_sliceStabilizerLocusOpen (X W0 : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (hI : ∀ (S : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack S) X)
      (R : SpaceRep a a), MorphismProperty.presheaf @IsFinite R.isomToBase)
    (hW0 : IsAlgebraicStack W0)
    (U0 : Scheme.{u})
    (hU0open : ∃ (A : Scheme.{u}) (i : U0 ⟶ A), IsAffine A ∧ IsOpenImmersion i)
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (ha0flat : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (R0rep : SpaceRep a0 a0) (R0 : Scheme.{u})
    (ε : yoneda.obj R0 ≅ R0rep.space) (s t : R0 ⟶ U0)
    (hs : ε.hom ≫ R0rep.toSource = yoneda.map s)
    (ht : ε.hom ≫ R0rep.toBase = yoneda.map t)
    (hsfin : IsFinite s) (htfin : IsFinite t)
    (hsflat : Flat s) (htflat : Flat t)
    (hslfp : LocallyOfFinitePresentation s) (htlfp : LocallyOfFinitePresentation t)
    (f0 : StackInGroupoids.Hom W0 X)
    (hf0et : IsRepresentableWith (HoldsViaSome @Etale) f0)
    (ha0surj : ∀ y : dmFiniteTypeProperStacks.points W0,
      y ∈ Set.range (Classical.choose (stackPoints_map_continuous a0)))
    (Sy : Scheme.{u}) (hSy : IsSpecOfField Sy)
    (oy : W0.toSchPseudofunctor.obj ⟨op Sy⟩)
    (hstab : Function.Bijective
      (fun (α : oy ⟶ oy) => (f0.app ⟨op Sy⟩).toFunctor.map α))
    (hstabgeo : ∀ {T : Scheme.{u}} (v : T ⟶ Sy), Function.Bijective
      (fun (α : ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj oy) ⟶
          ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj oy)) =>
        (f0.app ⟨op T⟩).toFunctor.map α))
    (x : dmFiniteTypeProperStacks.points X)
    (hyx : (Classical.choose (stackPoints_map_continuous f0))
      (show dmFiniteTypeProperStacks.points W0 from
        (Quot.mk _ ⟨Sy, hSy, oy⟩ : StackPoints W0)) = x) :
    ∃ (U : Scheme.{u}) (o : U ⟶ U0) (A : Scheme.{u}) (i : U ⟶ A),
      IsOpenImmersion o ∧ IsAffine A ∧ IsOpenImmersion i ∧
      (∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ U0),
        Nonempty ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp a0).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp a0).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
        ((∃ w : T ⟶ U, w ≫ o = u₁) ↔ ∃ w : T ⟶ U, w ≫ o = u₂)) ∧
      (∃ (Sy' : Scheme.{u}) (_hSy' : IsSpecOfField Sy') (g : Sy' ⟶ Sy) (v : Sy' ⟶ U),
        Nonempty
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (v ≫ o))).vcomp a0).app
              ⟨op Sy'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Sy'))) ≅
            ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj oy))) ∧
      (∀ (T : Scheme.{u}) (y : W0.toSchPseudofunctor.obj ⟨op T⟩),
        (∀ (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ U0),
          Nonempty (((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) ≅
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
              ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
          ∃ w : S ⟶ U, w ≫ o = u) →
        Function.Bijective
          (fun (α : y ⟶ y) => (f0.app ⟨op T⟩).toFunctor.map α)) := by
  obtain ⟨U, o, A, i, ho, hA, hi, hchar⟩ :=
    finiteInertia_sliceStabilizerLocus_characterization X W0 hX hI hW0 U0 hU0open a0
      f0 hf0et
  have htrans : ∀ {T : Scheme.{u}}
      {a b : W0.toSchPseudofunctor.obj ⟨op T⟩} (e : a ≅ b),
      Function.Bijective (fun (α : a ⟶ a) => (f0.app ⟨op T⟩).toFunctor.map α) ↔
      Function.Bijective (fun (α : b ⟶ b) => (f0.app ⟨op T⟩).toFunctor.map α) := by
    intro T a b e
    have aux : ∀ {a b : W0.toSchPseudofunctor.obj ⟨op T⟩} (e : a ≅ b),
        Function.Bijective (fun (α : b ⟶ b) => (f0.app ⟨op T⟩).toFunctor.map α) →
        Function.Bijective (fun (α : a ⟶ a) => (f0.app ⟨op T⟩).toFunctor.map α) := by
      intro a b e h
      constructor
      · intro α β hαβ
        have hc : e.inv ≫ α ≫ e.hom = e.inv ≫ β ≫ e.hom := by
          apply h.injective
          simp only [Functor.map_comp]
          exact congrArg (fun δ => (f0.app ⟨op T⟩).toFunctor.map e.inv ≫ δ ≫
            (f0.app ⟨op T⟩).toFunctor.map e.hom) hαβ
        calc α = e.hom ≫ (e.inv ≫ α ≫ e.hom) ≫ e.inv := by
              simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
                Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
          _ = e.hom ≫ (e.inv ≫ β ≫ e.hom) ≫ e.inv := by rw [hc]
          _ = β := by
              simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
                Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
      · intro δ
        obtain ⟨γ, hγ⟩ := h.surjective
          ((f0.app ⟨op T⟩).toFunctor.map e.inv ≫ δ ≫ (f0.app ⟨op T⟩).toFunctor.map e.hom)
        have hγ' : (f0.app ⟨op T⟩).toFunctor.map γ =
            (f0.app ⟨op T⟩).toFunctor.map e.inv ≫ δ ≫
              (f0.app ⟨op T⟩).toFunctor.map e.hom := hγ
        refine ⟨e.hom ≫ γ ≫ e.inv, ?_⟩
        simp only [Functor.map_comp, hγ', ← Functor.mapIso_hom, ← Functor.mapIso_inv,
          Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
          Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    exact ⟨aux e.symm, aux e⟩
  refine ⟨U, o, A, i, ho, hA, hi, ?_, ?_, ?_⟩
  · intro T u₁ u₂ ⟨e⟩
    rw [hchar T u₁, hchar T u₂]
    constructor
    · intro h S g
      exact (htrans ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso e)).mp (h S g)
    · intro h S g
      exact (htrans ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso e)).mpr (h S g)
  · exact finiteInertia_sliceStabilizerLocusOpen_oyLift X W0 U0 a0 f0 ha0surj
      Sy hSy oy hstabgeo U o hchar
  · exact finiteInertia_sliceStabilizerLocusOpen_bijective X W0 hW0 U0 a0 ha0flat ha0surj
      f0 U o (fun T u hu => (hchar T u).mp hu)

end HodgeAtoms.Stack
