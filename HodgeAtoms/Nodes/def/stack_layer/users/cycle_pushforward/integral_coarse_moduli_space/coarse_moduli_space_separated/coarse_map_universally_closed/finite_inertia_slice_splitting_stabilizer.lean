module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff

/-!
# Finite fibres of the scheme-theoretic stabilizer

Step of `finite_inertia_slice_splitting`. Finite inertia says that the structure map of
the self-isomorphism space is representable by a finite morphism. That space is the
equalizer of the two projections of the representation, so after transport along the
representing isomorphism the scheme equalizer of `s` and `t` is finite over `U`.
Local quasi-finiteness of `s` gives quasi-finiteness at the image of each equalizer point.
The underlying points of `R` with both projections equal to a given point of `U` need not
be finite (a free translation action fixes the generic point on every component).
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Finite inertia makes the scheme equalizer of the two projections finite over `U`,
so each fibre over a point of an arbitrary test scheme is a finite set, and a locally
quasi-finite source is quasi-finite at the image of each such equalizer point. -/
@[blueprint "finite_inertia_slice_splitting_stabilizer"]
theorem finiteInertia_sliceSplittingStabilizer (X : StackInGroupoids.{u})
    (hI : ∀ (S : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack S) X)
      (R : SpaceRep a a), MorphismProperty.presheaf @IsFinite R.isomToBase)
    (U : Scheme.{u})
    (a : StackInGroupoids.Hom (schemeStack U) X)
    (Rrep : SpaceRep a a) (R : Scheme.{u}) (ε : yoneda.obj R ≅ Rrep.space)
    (s t : R ⟶ U)
    (hεs : ε.hom ≫ Rrep.toSource = yoneda.map s)
    (hεt : ε.hom ≫ Rrep.toBase = yoneda.map t)
    (hslqf : LocallyQuasiFinite s)
    (Sy : Scheme.{u}) (uy : Sy ⟶ U) :
    (∀ pt : ↥Sy, Set.Finite {r : ↥(equalizer s t) |
        (equalizer.ι s t ≫ t).base r = uy.base pt}) ∧
    (∀ (pt : ↥Sy) (r : ↥(equalizer s t)),
      (equalizer.ι s t ≫ t).base r = uy.base pt →
      Scheme.Hom.QuasiFiniteAt s ((equalizer.ι s t).base r)) := by
  have hSchemeFinite : IsFinite (equalizer.ι s t ≫ t) := by
    have hFinRep : MorphismProperty.presheaf @IsFinite Rrep.isomToBase := hI U a Rrep
    have precomp {A B : SchemePresheaf.{u}} (e : A ≅ B) (q : B ⟶ yoneda.obj U)
        (hq : MorphismProperty.presheaf @IsFinite q) :
        MorphismProperty.presheaf @IsFinite (e.hom ≫ q) := by
      obtain ⟨T, i, hi⟩ := (IntegralSubstack.finite_presheaf_iff q).mp hq
      refine (IntegralSubstack.finite_presheaf_iff _).mpr ⟨T, i ≪≫ e.symm, ?_⟩
      simpa [Category.assoc] using hi
    have hcondY :
        (equalizer.ι (yoneda.map s) (yoneda.map t) ≫ ε.hom) ≫ Rrep.toSource =
          (equalizer.ι (yoneda.map s) (yoneda.map t) ≫ ε.hom) ≫ Rrep.toBase := by
      rw [Category.assoc, Category.assoc, hεs, hεt, equalizer.condition]
    have hsinv : ε.inv ≫ yoneda.map s = Rrep.toSource := by
      rw [← hεs, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have htinv : ε.inv ≫ yoneda.map t = Rrep.toBase := by
      rw [← hεt, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hcondR :
        (equalizer.ι Rrep.toSource Rrep.toBase ≫ ε.inv) ≫ yoneda.map s =
          (equalizer.ι Rrep.toSource Rrep.toBase ≫ ε.inv) ≫ yoneda.map t := by
      rw [Category.assoc, Category.assoc, hsinv, htinv, equalizer.condition]
    let α : equalizer (yoneda.map s) (yoneda.map t) ⟶
        equalizer Rrep.toSource Rrep.toBase :=
      equalizer.lift (equalizer.ι (yoneda.map s) (yoneda.map t) ≫ ε.hom) hcondY
    let β : equalizer Rrep.toSource Rrep.toBase ⟶
        equalizer (yoneda.map s) (yoneda.map t) :=
      equalizer.lift (equalizer.ι Rrep.toSource Rrep.toBase ≫ ε.inv) hcondR
    have hαβ : α ≫ β = 𝟙 _ := by
      apply equalizer.hom_ext
      calc
        (α ≫ β) ≫ equalizer.ι (yoneda.map s) (yoneda.map t)
            = α ≫ (β ≫ equalizer.ι (yoneda.map s) (yoneda.map t)) := Category.assoc _ _ _
        _ = α ≫ (equalizer.ι Rrep.toSource Rrep.toBase ≫ ε.inv) := by
            rw [equalizer.lift_ι]
        _ = (α ≫ equalizer.ι Rrep.toSource Rrep.toBase) ≫ ε.inv :=
            (Category.assoc _ _ _).symm
        _ = (equalizer.ι (yoneda.map s) (yoneda.map t) ≫ ε.hom) ≫ ε.inv := by
            rw [equalizer.lift_ι]
        _ = equalizer.ι (yoneda.map s) (yoneda.map t) ≫ (ε.hom ≫ ε.inv) :=
            Category.assoc _ _ _
        _ = equalizer.ι (yoneda.map s) (yoneda.map t) ≫ 𝟙 _ := by rw [Iso.hom_inv_id]
        _ = equalizer.ι (yoneda.map s) (yoneda.map t) := Category.comp_id _
        _ = 𝟙 _ ≫ equalizer.ι (yoneda.map s) (yoneda.map t) := (Category.id_comp _).symm
    have hβα : β ≫ α = 𝟙 _ := by
      apply equalizer.hom_ext
      calc
        (β ≫ α) ≫ equalizer.ι Rrep.toSource Rrep.toBase
            = β ≫ (α ≫ equalizer.ι Rrep.toSource Rrep.toBase) := Category.assoc _ _ _
        _ = β ≫ (equalizer.ι (yoneda.map s) (yoneda.map t) ≫ ε.hom) := by
            rw [equalizer.lift_ι]
        _ = (β ≫ equalizer.ι (yoneda.map s) (yoneda.map t)) ≫ ε.hom :=
            (Category.assoc _ _ _).symm
        _ = (equalizer.ι Rrep.toSource Rrep.toBase ≫ ε.inv) ≫ ε.hom := by
            rw [equalizer.lift_ι]
        _ = equalizer.ι Rrep.toSource Rrep.toBase ≫ (ε.inv ≫ ε.hom) :=
            Category.assoc _ _ _
        _ = equalizer.ι Rrep.toSource Rrep.toBase ≫ 𝟙 _ := by rw [Iso.inv_hom_id]
        _ = equalizer.ι Rrep.toSource Rrep.toBase := Category.comp_id _
        _ = 𝟙 _ ≫ equalizer.ι Rrep.toSource Rrep.toBase := (Category.id_comp _).symm
    let eEq : equalizer (yoneda.map s) (yoneda.map t) ≅
        equalizer Rrep.toSource Rrep.toBase :=
      ⟨α, β, hαβ, hβα⟩
    have hq : eEq.hom ≫ (equalizer.ι Rrep.toSource Rrep.toBase ≫ Rrep.toBase) =
        equalizer.ι (yoneda.map s) (yoneda.map t) ≫ yoneda.map t := by
      calc
        eEq.hom ≫ (equalizer.ι Rrep.toSource Rrep.toBase ≫ Rrep.toBase)
            = (eEq.hom ≫ equalizer.ι Rrep.toSource Rrep.toBase) ≫ Rrep.toBase :=
              (Category.assoc _ _ _).symm
        _ = (equalizer.ι (yoneda.map s) (yoneda.map t) ≫ ε.hom) ≫ Rrep.toBase := by
            rw [show eEq.hom = α from rfl, equalizer.lift_ι]
        _ = equalizer.ι (yoneda.map s) (yoneda.map t) ≫ (ε.hom ≫ Rrep.toBase) :=
            Category.assoc _ _ _
        _ = equalizer.ι (yoneda.map s) (yoneda.map t) ≫ yoneda.map t := by rw [hεt]
    have hspace : Rrep.isomSpace = equalizer Rrep.toSource Rrep.toBase :=
      SpaceRep.isomSpace_eq Rrep
    let eSpace : equalizer (yoneda.map s) (yoneda.map t) ≅ Rrep.isomSpace :=
      eEq ≪≫ (eqToIso hspace).symm
    have hcast : eqToHom hspace.symm ≫ Rrep.isomToBase =
        equalizer.ι Rrep.toSource Rrep.toBase ≫ Rrep.toBase := by
      exact (Category.id_comp Rrep.isomToBase).trans (SpaceRep.isomToBase_eq Rrep)
    have hqSpace : eSpace.hom ≫ Rrep.isomToBase =
        equalizer.ι (yoneda.map s) (yoneda.map t) ≫ yoneda.map t := by
      calc
        eSpace.hom ≫ Rrep.isomToBase
            = (eEq.hom ≫ eqToHom hspace.symm) ≫ Rrep.isomToBase := by
              rw [show eSpace.hom = eEq.hom ≫ eqToHom hspace.symm from rfl]
        _ = eEq.hom ≫ (eqToHom hspace.symm ≫ Rrep.isomToBase) := Category.assoc _ _ _
        _ = eEq.hom ≫ (equalizer.ι Rrep.toSource Rrep.toBase ≫ Rrep.toBase) := by
              rw [hcast]
        _ = equalizer.ι (yoneda.map s) (yoneda.map t) ≫ yoneda.map t := hq
    have hFinY : MorphismProperty.presheaf @IsFinite
        (equalizer.ι (yoneda.map s) (yoneda.map t) ≫ yoneda.map t) := by
      have hcomp := precomp eSpace Rrep.isomToBase hFinRep
      rwa [hqSpace] at hcomp
    have hι : yoneda.map (equalizer.ι s t) =
        (PreservesEqualizer.iso yoneda s t).hom ≫
          equalizer.ι (yoneda.map s) (yoneda.map t) := by
      have hinv := PreservesEqualizer.iso_inv_ι yoneda s t
      rw [Iso.inv_comp_eq] at hinv
      exact hinv
    have hmap : yoneda.map (equalizer.ι s t ≫ t) =
        (PreservesEqualizer.iso yoneda s t).hom ≫
          (equalizer.ι (yoneda.map s) (yoneda.map t) ≫ yoneda.map t) := by
      rw [yoneda.map_comp, hι, Category.assoc]
    have hFinMap : MorphismProperty.presheaf @IsFinite
        (yoneda.map (equalizer.ι s t ≫ t)) := by
      rw [hmap]
      exact precomp (PreservesEqualizer.iso yoneda s t)
        (equalizer.ι (yoneda.map s) (yoneda.map t) ≫ yoneda.map t) hFinY
    exact (MorphismProperty.relative_map_iff (P := @IsFinite)
      (f := equalizer.ι s t ≫ t)).1 hFinMap
  refine ⟨fun pt => ?_, fun _ r _ => ?_⟩
  · have : IsFinite (equalizer.ι s t ≫ t) := hSchemeFinite
    exact Scheme.Hom.finite_preimage_singleton (f := equalizer.ι s t ≫ t) (uy.base pt)
  · have : LocallyQuasiFinite s := hslqf
    exact Scheme.Hom.quasiFiniteAt (f := s) ((equalizer.ι s t).base r)

end HodgeAtoms.Stack
