module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.separated_finite_type_of_space_quotient.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_affine
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_smooth
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_iso_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fin_indexed_product_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_to_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.fibre_product_of_representation

/-!
# The fibre product of the atlas `P → [P/G]` with a map from a scheme

For a smooth affine group scheme `G` over `S` acting on `P`, and a map `t : h_T → [P/G]` whose
torsor is `q`, the 2-fibre product of the atlas with `t` is the stack of the total space of `q`,
and the map from the total space to `T` is affine, smooth and surjective.
-/

public section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- Transporting a torsor object along an equality of bases does not change its total space. -/
private theorem torsorObj_cast {G P B B' : Over S} [GrpObj G] [ModObj G P]
    (h : B = B') (q : QuotientStackObj G P B) :
    ∃ i : (h ▸ q : QuotientStackObj G P B').E.left ≅ q.E.left,
      i.hom ≫ q.eps.left = (h ▸ q : QuotientStackObj G P B').eps.left ∧
      i.hom ≫ q.π.left ≫ eqToHom (congrArg (fun X : Over S => X.left) h) =
        (h ▸ q : QuotientStackObj G P B').π.left := by
  cases h
  exact ⟨Iso.refl _, by simp, by simp⟩

/-- The representation of the fibre product of the canonical map `P → [P/G]` with `t`, written
with the torsor object of `t` at the identity, without any transport of its base. -/
private theorem atlasPointRep (G P : Over S) [GrpObj G] [ModObj G P] [IsAffineHom G.hom]
    [Flat G.hom] [LocallyOfFinitePresentation G.hom] :
    ∃ πP : (schemeStack P.left).toSchPseudofunctor ⟶ (quotientStackOver G P).X.toSchPseudofunctor,
      ∀ (T : Scheme.{u})
        (t : (schemeStack T).toSchPseudofunctor ⟶ (quotientStackOver G P).X.toSchPseudofunctor),
        let x := (t.app ⟨op T⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
        ∃ R : SpaceRep πP t,
          ∃ e : R.space ≅ yoneda.obj x.1.fiber.E.left,
            e.inv ≫ R.toSource = yoneda.map x.1.fiber.eps.left ∧
            e.inv ≫ R.toBase = yoneda.map (x.1.fiber.π.left ≫ eqToHom x.2) := by
  obtain ⟨πP, -, hrep, -⟩ := quotientPointRep G P
  refine ⟨πP, fun T t => ?_⟩
  intro x
  obtain ⟨R, e, h₁, h₂⟩ := hrep T t
  obtain ⟨i, hi₁, hi₂⟩ := torsorObj_cast (SliceExtension.base_eq x) x.1.fiber
  refine ⟨R, e ≪≫ yoneda.mapIso i, ?_, ?_⟩
  · rw [Iso.trans_inv, Category.assoc, h₁, Functor.mapIso_inv, ← yoneda.map_comp]
    exact congrArg yoneda.map ((Iso.inv_comp_eq i).2 hi₁.symm)
  · rw [Iso.trans_inv, Category.assoc, h₂, Functor.mapIso_inv, ← yoneda.map_comp]
    exact congrArg yoneda.map ((Iso.inv_comp_eq i).2 hi₂.symm)

/-- The projection of a torsor under a smooth affine group, composed with the identification of
its base with `T`, is affine, smooth, surjective, flat and locally of finite presentation. -/
private theorem torsorObj_proj_properties (G P : Over S) [GrpObj G] [IsAffineHom G.hom]
    [Smooth G.hom] [ModObj G P] {B : Over S} (q : QuotientStackObj G P B) {T : Scheme.{u}}
    (h : B.left = T) :
    IsAffineHom (q.π.left ≫ eqToHom h) ∧ Smooth (q.π.left ≫ eqToHom h) ∧
      Surjective (q.π.left ≫ eqToHom h) ∧ Flat (q.π.left ≫ eqToHom h) ∧
      LocallyOfFinitePresentation (q.π.left ≫ eqToHom h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  have := q.isTorsor
  exact ⟨fppfTorsor_isAffineHom (G := G) q.π, fppfTorsor_smooth (G := G) q.π,
    this.isSurjective, this.isFlat, this.locallyOfFinitePresentation⟩

/-- For a smooth affine group scheme `G` over `S` acting on `P` and a map `t : h_T → [P/G]`, the
projection from the total space of the torsor of `t` to `T` is affine, smooth, surjective, flat
and locally of finite presentation, and the stack of the total space is the 2-fibre product of
the atlas `P → [P/G]` with `t`, the two projections being the equivariant map of the torsor and
its projection. -/
@[blueprint "quotient_stack_atlas_fibre_product"]
theorem quotientAtlasMap_fibreProduct (G P : Over S) [GrpObj G] [IsAffineHom G.hom]
    [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [ModObj G P] (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor ⟶
      (StackOver.ofSlice (quotientSlice G P)
        (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U.unop)))
        (quotientSlice_isStack G P)).X.toSchPseudofunctor) :
    let x := (t.app ⟨op T⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    let q : QuotientStackObj G P x.1.base := x.1.fiber
    let p : q.E.left ⟶ T := q.π.left ≫ eqToHom x.2
    IsAffineHom p ∧ Smooth p ∧ Surjective p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧
      ∃ e : Bicategory.Equivalence (schemeStack q.E.left).toSchPseudofunctor
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} (quotientAtlasMap G P) t),
        Nonempty (e.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (quotientAtlasMap G P) t ≅
          schemeStackMap q.eps.left) ∧
        Nonempty (e.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (quotientAtlasMap G P) t ≅
          schemeStackMap p) := by
  intro x q p
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := torsorObj_proj_properties G P q x.2
  refine ⟨h₁, h₂, h₃, h₄, h₅, ?_⟩
  obtain ⟨πP, hrep⟩ := atlasPointRep G P
  -- the canonical map `P → [P/G]` of the representation is the atlas map
  have hiso : Nonempty (πP ≅ quotientAtlasMap G P) := by
    obtain ⟨R₀, E₀, h₁, h₂⟩ := hrep P.left (quotientAtlasMap G P)
    obtain ⟨σ, hσπ, hσε⟩ := quotientAtlasMap_section G P
    refine nonempty_iso_of_spaceRep_point πP (quotientAtlasMap G P) R₀
      (E₀.inv.app (op P.left) σ) ?_ ?_
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op P.left)) σ
      exact h.trans hσε
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op P.left)) σ
      exact h.trans hσπ
  obtain ⟨iso⟩ := hiso
  obtain ⟨R, E, h₁, h₂⟩ := hrep T t
  exact schemeFibreProduct_of_spaceRep iso R E q.eps.left p h₁ h₂

end HodgeAtoms.Stack
