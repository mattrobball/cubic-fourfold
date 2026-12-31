module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono.underlying_coproduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_incl_presheaf_etale_general
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_atlas_jointly_surjective_general
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The legs of any coproduct of a finite family of objects of the slice `X_et/U` form an étale
covering family of the coproduct. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono_covering"]
theorem affineSlice_coproductFamily_covering (X : StackInGroupoids.{u})
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (n : ℕ) (W' : Fin n → Over U)
    (W : Over U) (j : ∀ k, W' k ⟶ W) (hcol : Nonempty (IsColimit (Cofan.mk W j))) :
    Sieve.ofArrows W' j ∈ ((etaleTopology X.toSchPseudofunctor).over U) W := by
  have hEtale : ∀ {A B : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : A ⟶ B),
      IsEtaleSpaceHom (EtaleSiteHom.φ f) :=
    fun {A B} f => isEtaleSpaceHom_of_stackMaps_repEtale _ _ _ f.iso A.isEtale B.isEtale
  have hPoints : ∀ x : Points W.left.V.obj, ∃ k, ∃ y : Points (W' k).left.V.obj,
      Points.map (EtaleSiteHom.φ (j k).left).hom y = x := by
    obtain ⟨hι⟩ := affineSlice_coproductFamily_underlying_isColimit X U n W' W j hcol
    haveI : MorphismProperty.IsStableUnderComposition
        (@Etale : MorphismProperty Scheme.{u}) :=
      AlgebraicGeometry.Etale.instIsMultiplicativeScheme.toIsStableUnderComposition
    haveI : (MorphismProperty.presheaf @Etale).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition
        (P := (@Etale : MorphismProperty Scheme.{u})) (F := CategoryTheory.yoneda)
    have hex : ∀ k, ∃ (Uk : Scheme.{u}) (ak : yoneda.obj Uk ⟶ ((W' k).left.V).obj),
        EtaleAtlas ak := fun k => ((W' k).left.V).property.exists_etaleAtlas
    choose Uk ak hak using hex
    let π : ∀ k, EtalePresentation ((W' k).left.V).obj := fun k => ⟨Uk k, ak k, hak k⟩
    have haP : ∀ k, MorphismProperty.presheaf @Etale
        ((π k).a ≫ (EtaleSiteHom.φ (j k).left).hom) := fun k =>
      MorphismProperty.comp_mem _ _ _ (π k).isEtaleAtlas.etale
        (coproductIncl_presheaf_etale_general _ hι k)
    intro x
    obtain ⟨a, rfl⟩ := Points.exists_rep x
    obtain ⟨K, hK, ⟨e⟩⟩ := (IsSpecOfField.iff a.S).1 a.isSpecOfField
    letI : Field K := hK.toField
    have hspec : Nonempty (Spec K) := inferInstanceAs (Nonempty (PrimeSpectrum K))
    let t : a.S := e.inv (Classical.arbitrary _)
    let g : yoneda.obj a.S ⟶ W.left.V.obj := yonedaEquiv.symm a.x
    obtain ⟨k, hk⟩ := coproductAtlas_jointlySurjective_general
      (fun k => EtaleSiteHom.φ (j k).left) hι π haP g t
    obtain ⟨p, hp⟩ := hk
    let P : Scheme.{u} := (haP k).rep.pullback g
    let φp : Spec (P.residueField p) ⟶ P := P.fromSpecResidueField p
    have hcomp : (yoneda.map φp ≫ (haP k).rep.fst g) ≫
        ((π k).a ≫ (EtaleSiteHom.φ (j k).left).hom) =
        yoneda.map (φp ≫ (haP k).rep.snd g) ≫ g := by
      rw [Category.assoc, (haP k).rep.w g, ← Category.assoc, ← yoneda.map_comp]
    have hax : a.x = yonedaEquiv g := (Equiv.apply_symm_apply _ _).symm
    refine ⟨k, Points.mk ⟨Spec (P.residueField p), IsSpecOfField.ofSpec _ (Field.toIsField _),
      yonedaEquiv ((yoneda.map φp ≫ (haP k).rep.fst g) ≫ (π k).a)⟩, ?_⟩
    rw [Points.map_mk]
    apply Points.sound
    refine ⟨Spec (P.residueField p), IsSpecOfField.ofSpec _ (Field.toIsField _), 𝟙 _,
      φp ≫ (haP k).rep.snd g, ?_⟩
    rw [CategoryTheory.op_id, CategoryTheory.Functor.map_id, hax, yonedaEquiv_naturality,
      ← yonedaEquiv_comp,
      Category.assoc (yoneda.map φp ≫ (haP k).rep.fst g) (π k).a
        (EtaleSiteHom.φ (j k).left).hom,
      hcomp]
    rfl
  have hbase : Sieve.ofArrows (fun k => (W' k).left) (fun k => (j k).left) ∈
      etaleTopology X.toSchPseudofunctor W.left := by
    apply etaleTopology_sieve_mem_of_pointSurj
    · intro A f hf
      exact hEtale f
    · intro x
      obtain ⟨k, y, hy⟩ := hPoints x
      exact ⟨(W' k).left, (j k).left, Sieve.ofArrows_mk _ _ k, y, hy⟩
  change Sieve.overEquiv W (Sieve.ofArrows W' j) ∈ etaleTopology X.toSchPseudofunctor W.left
  rwa [Sieve.overEquiv_ofArrows]

end HodgeAtoms.Stack
