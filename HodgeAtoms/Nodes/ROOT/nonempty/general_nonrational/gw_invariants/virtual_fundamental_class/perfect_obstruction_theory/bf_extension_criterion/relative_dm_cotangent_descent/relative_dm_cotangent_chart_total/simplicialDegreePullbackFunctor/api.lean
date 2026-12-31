module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreePullbackFunctor
public import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreePullbackFunctor
import all HodgeAtoms.Nodes.def.stack_layer.discrete_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.pullbackFunctorCompIso.api

public section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}

/-- The space underlying a degreewise base change is the corresponding
pullback space in the total site. -/
theorem degreePullbackFunctor_obj_space (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    ((degreePullbackFunctor a n).obj W).V = pullbackSpace a ((degreeInclusion Y n).obj W) := by
  rfl

/-- The structure map on a degreewise pullback chart is induced by the first
projection of its underlying pullback space. -/
theorem degreePullbackFunctor_obj_structure (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    HEq (homOfStrongTrans ((degreePullbackFunctor a n).obj W).v)
      (pullback.fst (a.app n).hom ((degreeInclusion Y n).obj W).obj.hom.hom) := by
  rfl

/-- The space map of a degreewise base-changed arrow is the space map of its
base change on the total site. -/
theorem degreePullbackFunctor_map_space (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    {W W' : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor}
    (h : W ⟶ W') : HEq (EtaleSiteHom.φ ((degreePullbackFunctor a n).map h))
      (((pullbackFunctor a).map ((degreeInclusion Y n).map h)).hom.left) := by
  have hm : EtaleSiteHom.φ ((degreePullbackFunctor a n).map h) =
      ((pullbackFunctor a).map ((degreeInclusion Y n).map h)).hom.left := by
    show EtaleSiteHom.φ (Classical.choose _) = _
    exact (Classical.choose_spec (p := fun f : (degreePullbackFunctor a n).obj W ⟶
      (degreePullbackFunctor a n).obj W' =>
      EtaleSiteHom.φ f =
          ((pullbackFunctor a).map ((degreeInclusion Y n).map h)).hom.left ∧
        ∀ g, EtaleSiteHom.φ g =
          ((pullbackFunctor a).map ((degreeInclusion Y n).map h)).hom.left → g = f) _).1
  exact heq_of_eq hm

/-- The underlying presheaf map of a degreewise base-changed arrow agrees
with the total-site base-change map. -/
theorem degreePullbackFunctor_map_presheaf (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    {W W' : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor}
    (h : W ⟶ W') : HEq (EtaleSiteHom.φ ((degreePullbackFunctor a n).map h)).hom
      (((pullbackFunctor a).map ((degreeInclusion Y n).map h)).hom.left.hom) := by
  exact heq_of_eq (congrArg InducedCategory.Hom.hom
    (eq_of_heq (degreePullbackFunctor_map_space a n h)))

/-- The comparison isomorphism of the degree square
`degreeInclusion Y n ⋙ pullbackFunctor a ≅ degreePullbackFunctor a n ⋙ degreeInclusion X n`,
with identity components on underlying spaces and on the indexing degree. -/
noncomputable def degreeSquareIso
    (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ) :
    (degreeInclusion Y n) ⋙ (pullbackFunctor a) ≅
      (degreePullbackFunctor a n) ⋙ (degreeInclusion X n) := by
  let compIsoApp : ∀ W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor,
      ((degreeInclusion Y n) ⋙ (pullbackFunctor a)).obj W ≅
        ((degreePullbackFunctor a n) ⋙ (degreeInclusion X n)).obj W := fun W => by
    apply ObjectProperty.isoMk
    refine Comma.isoMk (ObjectProperty.isoMk _ (Iso.refl _)) (Iso.refl _) ?_
    have hcanon : ((degreeInclusion X n).obj ((degreePullbackFunctor a n).obj W)).obj.hom =
        ObjectProperty.homMk
          (pullback.fst (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom) := by
      apply InducedCategory.hom_ext
      exact (degreeInclusion_obj_structure n _).trans
        (eq_of_heq (degreePullbackFunctor_obj_structure a n W))
    have hf : (((degreeInclusion Y n ⋙ pullbackFunctor a).obj W).obj.hom).hom =
        pullback.fst (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom :=
      pullbackFunctor_obj_hom a _
    have hc : (((degreePullbackFunctor a n ⋙ degreeInclusion X n).obj W).obj.hom).hom =
        pullback.fst (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom :=
      congrArg InducedCategory.Hom.hom hcanon
    apply ObjectProperty.hom_ext
    change (ObjectProperty.isoMk Spaces.IsAlgebraicSpace
        (Iso.refl ((pullbackFunctor a).obj ((degreeInclusion Y n).obj W)).obj.left.obj)).hom.hom ≫
        (((degreePullbackFunctor a n ⋙ degreeInclusion X n).obj W).obj.hom).hom =
      (((degreeInclusion Y n ⋙ pullbackFunctor a).obj W).obj.hom).hom ≫
        (X.map (𝟙 ((pullbackFunctor a).obj ((degreeInclusion Y n).obj W)).obj.right)).hom
    rw [hc, hf]
    have h1 : (ObjectProperty.isoMk Spaces.IsAlgebraicSpace
        (Iso.refl ((pullbackFunctor a).obj ((degreeInclusion Y n).obj W)).obj.left.obj)).hom.hom =
        𝟙 (((pullbackFunctor a).obj ((degreeInclusion Y n).obj W)).obj.left.obj) := rfl
    have h2 : (X.map (𝟙 ((pullbackFunctor a).obj ((degreeInclusion Y n).obj W)).obj.right)).hom =
        𝟙 (X.obj ((pullbackFunctor a).obj ((degreeInclusion Y n).obj W)).obj.right).obj := by
      rw [CategoryTheory.Functor.map_id]
      rfl
    rw [h1, h2]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  refine NatIso.ofComponents compIsoApp ?_
  ·
    intro W W' h
    apply ObjectProperty.hom_ext
    apply CommaMorphism.ext
    · apply ObjectProperty.hom_ext
      have hL : ∀ U : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor,
          ((compIsoApp U).hom.hom.left).hom = 𝟙 _ := fun U => rfl
      have hR : ((degreeInclusion X n).map ((degreePullbackFunctor a n).map h)).hom.left =
          EtaleSiteHom.φ ((degreePullbackFunctor a n).map h) := by
        apply ObjectProperty.hom_ext
        exact eq_of_heq (degreeInclusion_map_presheaf n _)
      change ((pullbackFunctor a).map ((degreeInclusion Y n).map h)).hom.left.hom ≫
          ((compIsoApp W').hom.hom.left).hom =
        ((compIsoApp W).hom.hom.left).hom ≫
          ((degreeInclusion X n).map ((degreePullbackFunctor a n).map h)).hom.left.hom
      rw [hL W', hL W, hR, congrArg InducedCategory.Hom.hom (eq_of_heq (degreePullbackFunctor_map_space a n h))]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The comparison `degreeSquareIso` has identity underlying space maps (up to `HEq`). -/
theorem degreeSquareIso_hom_app_left_hom (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    HEq (((degreeSquareIso a n).hom.app W).hom.left.hom)
      (𝟙 (((pullbackFunctor a).obj ((degreeInclusion Y n).obj W)).obj.left.obj)) := by
  rfl

/-- The inverse of `degreeSquareIso` has the canonical equality map on its underlying space. -/
theorem degreeSquareIso_inv_app_left (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    ((degreeSquareIso a n).inv.app W).hom.left =
      eqToHom (degreePullbackFunctor_obj_space a n W) := by
  rfl

/-- The inverse of `degreeSquareIso` is vertical (identity on the indexing degree). -/
theorem degreeSquareIso_inv_app_right (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    ((degreeSquareIso a n).inv.app W).hom.right = 𝟙 n := by
  rfl

/-- The degree square has a comparison whose underlying space maps are
identities. -/
theorem degreeInclusion_comp_pullbackFunctor_iso_normalized
    (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ) :
    ∃ e : (degreeInclusion Y n) ⋙ (pullbackFunctor a) ≅
      (degreePullbackFunctor a n) ⋙ (degreeInclusion X n),
      ∀ W, HEq ((e.hom.app W).hom.left.hom)
        (𝟙 (((pullbackFunctor a).obj ((degreeInclusion Y n).obj W)).obj.left.obj)) :=
  ⟨degreeSquareIso a n, degreeSquareIso_hom_app_left_hom a n⟩

/-- The degree square on underlying site functors: pulling back an étale
object over `Y.obj n` along `a` in the total site agrees, via the degree
inclusions, with the degreewise pullback along `a.app n`. -/
@[blueprint "simplicial_degree_pullback_square"]
theorem degreeInclusion_comp_pullbackFunctor_iso (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ) :
    Nonempty ((degreeInclusion Y n) ⋙ (pullbackFunctor a) ≅
      (degreePullbackFunctor a n) ⋙ (degreeInclusion X n)) := by
  obtain ⟨e, _⟩ := degreeInclusion_comp_pullbackFunctor_iso_normalized a n
  exact ⟨e⟩

/-- The structure morphism of `degreePullbackFunctor a n` at `W`. -/
theorem degreePullbackFunctor_obj_v (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    ((degreePullbackFunctor a n).obj W).v =
      ofPresheafHom (((eqToHom (degreePullbackFunctor_obj_space a n W) :
        ((degreePullbackFunctor a n).obj W).V ⟶ pullbackSpace a ((degreeInclusion Y n).obj W)) ≫
        (ObjectProperty.homMk
          (pullback.fst (a.app n).hom
            (((degreeInclusion Y n).obj W).obj.hom).hom) :
          pullbackSpace a ((degreeInclusion Y n).obj W) ⟶ X.obj n)).hom) := by
  rfl

/-- The underlying morphism of algebraic spaces of `(degreePullbackFunctor a n).map h`. -/
theorem degreePullbackFunctor_map_φ (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    {W W' : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor}
    (h : W ⟶ W') :
    EtaleSiteHom.φ ((degreePullbackFunctor a n).map h) =
      eqToHom (degreePullbackFunctor_obj_space a n W) ≫
        ((pullbackFunctor a).map ((degreeInclusion Y n).map h)).hom.left ≫
        eqToHom (degreePullbackFunctor_obj_space a n W').symm := by
  have phi_map := eq_of_heq (degreePullbackFunctor_map_space a n h)
  rw [phi_map]
  rfl


end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
