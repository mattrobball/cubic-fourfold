module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.fppf_single_cover_separated
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_cover_transport
import Mathlib.CategoryTheory.MorphismProperty.Comma

/-! # Maps out of `W` are determined on the well-nigh affine atlas

Let `v : h_V ⟶ W` be a well-nigh affine morphism: representable by algebraic spaces whose
projections are finite, flat, locally of finite presentation and surjective. Then precomposition
with `v` is injective on strong transformations from `W` to the discrete pseudofunctor of an
fppf sheaf, up to modification: if the composites `v ≫ f` and `v ≫ g` have equal underlying
presheaf maps, then `f` and `g` are related by modifications in both directions. The proof
lifts every object of `W` through `v` over an fppf cover (by the 2-Yoneda equivalence of TauCeti
and the surjective flat representation of the 2-fibre product) and uses that the target is
separated for the fppf topology.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Precomposition with a well-nigh affine atlas is injective, up to modification, on strong
transformations into a discrete pseudofunctor of an fppf sheaf. -/
@[blueprint "well_nigh_affine_coarse_spaces_atlas_injective"]
theorem wellNighAffine_coarse_spaces_atlas_injective (W : StackInGroupoids.{u})
    (V : Scheme.{u}) (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun X T (g : X ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ X) (p : Z ⟶ T),
          e.hom ≫ g = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v)
    {Y : SchemePresheaf.{u}} (hY : Presieve.IsSheaf Scheme.fppfTopology Y)
    {f g : W.toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf.{u + 1} Y}
    (hfg : ∀ (T : Scheme.{u}) (x : (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op T⟩),
      Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := Y) (Opposite.op T) (((v.vcomp f).app ⟨Opposite.op T⟩).toFunctor.obj x) =
        Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := Y) (Opposite.op T) (((v.vcomp g).app ⟨Opposite.op T⟩).toFunctor.obj x)) :
    Nonempty (Pseudofunctor.StrongTrans.Modification f g) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification g f) := by
  -- Modifications into a discrete pseudofunctor are pointwise equalities.
  have hpt : ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨Opposite.op T⟩),
      Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := Y) (Opposite.op T) ((f.app ⟨Opposite.op T⟩).toFunctor.obj x) =
        Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := Y) (Opposite.op T) ((g.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
    intro T x
    -- The atlas hypothesis is the essential image of the four scheme-morphism properties.
    let P : MorphismProperty Scheme.{u} := fun ⦃_ _⦄ q =>
      IsFinite q ∧ Flat q ∧ LocallyOfFinitePresentation q ∧ Surjective q
    have hvMap : IsRepresentableWith
        (fun X T (g : X ⟶ yoneda.obj T) =>
          ObjectProperty.map (P.overObj (X := T)) (Over.post yoneda) (Over.mk g)) v := by
      rcases hv with ⟨hF, hG, hcov⟩
      refine ⟨hF, hG, fun S t => ?_⟩
      obtain ⟨R, hR⟩ := hcov S t
      exact ⟨R, (schemeRep_objectProperty_map_iff P R.toBase).mp hR⟩
    -- Lift `x` through `v` over a finite flat fppf cover, with the restriction formula.
    obtain ⟨Z, p, hp, z, hz⟩ :=
      wellNighAffine_cover_transport W V v P hvMap T x
    obtain ⟨_hfin, hflat, hlfp, hsurj⟩ := hp
    -- After base change the two points of `Y` agree by `hfg`.
    have hZ : Y.map (Opposite.op p) (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := Y) (Opposite.op T) ((f.app ⟨Opposite.op T⟩).toFunctor.obj x)) =
        Y.map (Opposite.op p) (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := Y) (Opposite.op T) ((g.app ⟨Opposite.op T⟩).toFunctor.obj x)) :=
      (hz f).symm.trans ((hfg Z z).trans (hz g))
    -- `Y` is an fppf sheaf, so the single cover `p` separates points.
    exact fppf_single_cover_separated hflat hlfp hsurj hY hZ
  constructor
  · exact modification_pointwise_iff.mpr hpt
  · exact modification_pointwise_iff.mpr (fun T x => (hpt T x).symm)

end HodgeAtoms.Stack
