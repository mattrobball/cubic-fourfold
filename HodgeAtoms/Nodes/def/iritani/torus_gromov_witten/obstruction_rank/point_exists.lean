module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.points_conservative.relativeCechTotalSite_chartNeighborhoodFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.points_conservative.relativeCechTotalSite_chartNeighborhoodFunctor_isCocontinuous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.finite_simultaneous_subproduct_refinement.etale_fibre_cover
import Mathlib.CategoryTheory.Sites.Point.Map
import Mathlib.CategoryTheory.Comma.LocallySmall
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.AlgebraicGeometry.Sites.EtalePoint

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Every geometric point of every level of a semisimplicial algebraic space comes from a point of
the total small etale site whose fibre vanishes above that level. -/
theorem exists_isTotalSitePointOver (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (n : SemiSimplexCategoryᵒᵖ) {K : Type u} [Field K] [IsAlgClosed K]
    (ξ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) ⟶ D.obj n) :
    ∃ q : (SimplicialSpaceEtaleSite.topology D).Point.{u + 1}, IsTotalSitePointOver q n ξ ∧
      ∀ X : SimplicialSpaceEtaleSite D, Nonempty (q.fiber.obj X) → X.obj.right.unop.len ≤ n.unop.len := by
  classical
  -- An étale chart of the `n`-th algebraic space in the diagram.
  obtain ⟨T, atlas, hatlas⟩ := (D.obj n).property.exists_etaleAtlas
  -- The lift of the geometric point to the separable closure of `K`.
  let Ω := SeparableClosure K
  let σ := algebraMap K Ω
  let φT : AlgSpace.ofScheme.obj T ⟶ D.obj n := ObjectProperty.homMk atlas
  have hφT : IsEtaleSpaceHom φT := isEtaleSpaceHom_of_etaleAtlas φT hatlas
  let ξΩ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of Ω)) ⟶ D.obj n :=
    AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom σ)) ≫ ξ
  -- Lift the base-changed point `w₀` of the algebraic space through the atlas.
  set w₀ : yoneda.obj (Spec (CommRingCat.of Ω)) ⟶ (D.obj n).obj :=
    yoneda.map (Spec.map (CommRingCat.ofHom σ)) ≫ ξ.hom with hw₀def
  have hr₀ := hatlas.relativelyRepresentable
  have hd₀' : Etale (hr₀.snd w₀) := hatlas.etale_snd w₀
  let := hd₀'
  obtain ⟨x₀', hx₀'⟩ := (hatlas.surjective_snd w₀).surj (default : Spec (CommRingCat.of Ω))
  obtain ⟨l₀', hl₀', -⟩ := AlgebraicGeometry.Scheme.exists_fac_of_etale_of_isSepClosed
    (hr₀.snd w₀) (𝟙 (Spec (CommRingCat.of Ω))) x₀' (by simpa using hx₀')
  let s : Spec (CommRingCat.of Ω) ⟶ T := l₀' ≫ hr₀.fst' w₀
  have hw₀ : yoneda.map s ≫ atlas = w₀ := by
    have h1 : yoneda.map (hr₀.fst' w₀) = hr₀.fst w₀ := Functor.map_preimage _ _
    calc yoneda.map s ≫ atlas
        = yoneda.map l₀' ≫ yoneda.map (hr₀.fst' w₀) ≫ atlas := by
          rw [show s = l₀' ≫ hr₀.fst' w₀ from rfl, CategoryTheory.Functor.map_comp,
            Category.assoc]
      _ = yoneda.map l₀' ≫ hr₀.fst w₀ ≫ atlas := by rw [h1]
      _ = yoneda.map l₀' ≫ (yoneda.map (hr₀.snd w₀) ≫ w₀) := by rw [hr₀.w]
      _ = (yoneda.map l₀' ≫ yoneda.map (hr₀.snd w₀)) ≫ w₀ := by rw [← Category.assoc]
      _ = yoneda.map (l₀' ≫ hr₀.snd w₀) ≫ w₀ := by rw [← CategoryTheory.Functor.map_comp]
      _ = yoneda.map (𝟙 _) ≫ w₀ := by rw [hl₀']
      _ = w₀ := by rw [CategoryTheory.Functor.map_id, Category.id_comp]
  -- The point of the small étale site of `T`, viewed as a point of the total site.
  let qT : (AlgebraicGeometry.Scheme.smallEtaleTopology T).Point :=
    AlgebraicGeometry.Scheme.pointSmallEtale s
  let q' : GrothendieckTopology.Point.{u + 1} (AlgebraicGeometry.Scheme.smallEtaleTopology T) := {
    fiber := qT.fiber ⋙ CategoryTheory.uliftFunctor.{u + 1}
    isCofiltered := by
      apply Functor.isCofiltered_elements
    initiallySmall := initiallySmall_of_essentiallySmall _
    jointly_surjective := by
      intro Z S hS x'
      obtain ⟨Y, g, hg, y', hy'⟩ := qT.jointly_surjective S hS x'.down
      refine ⟨Y, g, hg, ULift.up y', ?_⟩
      change ULift.up ((qT.fiber.map g) y') = x'
      exact congrArg ULift.up hy' }
  let J := SimplicialSpaceEtaleSite.topology D
  let : LocallySmall.{u + 1} (SimplicialSpaceEtaleSite D) := {
    hom_small := fun V W =>
      small_of_injective
        (f := fun g : V ⟶ W => (g.hom.left, g.hom.right))
        (by
          intro g h hgh
          apply ObjectProperty.hom_ext
          apply Comma.hom_ext
          · exact congrArg Prod.fst hgh
          · exact congrArg Prod.snd hgh)
  }
  let F := relativeCechTotalSite_chartNeighborhoodFunctor D n T φT hφT
  have hF := relativeCechTotalSite_chartNeighborhoodFunctor_isCocontinuous D n T φT hφT
  let : F.IsCocontinuous (AlgebraicGeometry.Scheme.smallEtaleTopology T) J := hF
  let : InitiallySmall q'.fiber.Elements := q'.initiallySmall
  let : IsCofiltered q'.fiber.Elements := q'.isCofiltered
  let q : GrothendieckTopology.Point.{u + 1} J := q'.map.{u + 1} F J
  -- The fibre of `q` over every étale neighbourhood of `n`.
  refine ⟨q, ⟨fun O h hh l hlξ => ?_⟩, ?_⟩
  case refine_2 =>
    rintro X ⟨x⟩
    obtain ⟨U, f, -⟩ :=
      GrothendieckTopology.Point.ofIsCofiltered.fiberMk_jointly_surjective
        (p := Functor.Elements.π q'.fiber ⋙ F) (X := X) x
    let g : X.obj.right.unop ⟶ n.unop := f.hom.right.unop
    have h := Fintype.card_le_of_injective _ (SemiSimplexCategory.homEquiv g).injective
    simpa only [Fintype.card_fin, Nat.add_le_add_iff_right] using h
  classical
  -- The base change of `l` to `Spec Ω`, as a map of presheaves.
  set lK' : yoneda.obj (Spec (CommRingCat.of Ω)) ⟶ O.obj :=
    yoneda.map (Spec.map (CommRingCat.ofHom σ)) ≫ l.hom with lK'def
  have hlK' : lK' ≫ h.hom = w₀ := by
    calc lK' ≫ h.hom
        = yoneda.map (Spec.map (CommRingCat.ofHom σ)) ≫ l.hom ≫ h.hom :=
          Category.assoc _ _ _
      _ = yoneda.map (Spec.map (CommRingCat.ofHom σ)) ≫ ξ.hom := by
          have h2 := congrArg (fun φ => φ.hom) hlξ
          exact congrArg (fun ψ => yoneda.map (Spec.map (CommRingCat.ofHom σ)) ≫ ψ) h2
      _ = w₀ := hw₀def.symm
  -- The composite `V → O → D.obj n` from the étale atlas of `O`.
  obtain ⟨V, oAtlas, hoAtlas⟩ := O.property.exists_etaleAtlas
  set t := oAtlas ≫ h.hom with htdef
  let φV : AlgSpace.ofScheme.obj V ⟶ O := ObjectProperty.homMk oAtlas
  have hφV : IsEtaleSpaceHom φV := isEtaleSpaceHom_of_etaleAtlas φV hoAtlas
  have hΦ : IsEtaleSpaceHom (φV ≫ h) := isEtaleSpaceHom_comp φV h hφV hh
  have htPre : MorphismProperty.presheaf @Etale t :=
    presheafEtale_of_isEtaleSpaceHom_ofScheme (φV ≫ h) hΦ
  have ht := htPre.rep
  -- The scheme `P'' = V ×_{D.obj n} T`, étale over `T`.
  let P'' := ht.pullback atlas
  let d := ht.snd atlas
  have hd : Etale d := htPre.property_snd atlas
  let := hd
  let Z : T.Etale := AlgebraicGeometry.Scheme.Etale.mk d
  -- The `Ω`-point of `O` lifts to the `Ω`-point of the `O`-atlas.
  have hf₀ := hoAtlas.etale.rep
  have hd₀ : Etale (hf₀.snd lK') := hoAtlas.etale.property_snd lK'
  let := hd₀
  obtain ⟨x₀, hx₀⟩ := (hoAtlas.surjective.property_snd lK').surj
    (default : Spec (CommRingCat.of Ω))
  obtain ⟨l₀, hl₀, -⟩ := AlgebraicGeometry.Scheme.exists_fac_of_etale_of_isSepClosed
    (hf₀.snd lK') (𝟙 (Spec (CommRingCat.of Ω))) x₀ (by simpa using hx₀)
  let i : Spec (CommRingCat.of Ω) ⟶ V := l₀ ≫ hf₀.fst' lK'
  have hiMap : yoneda.map i = yoneda.map l₀ ≫ hf₀.fst lK' := by
    rw [show i = l₀ ≫ yoneda.preimage (hf₀.fst lK') from rfl,
      CategoryTheory.Functor.map_comp, Functor.map_preimage]
  -- Compatibility of the two `Ω`-points with the maps to `D.obj n`.
  have hi₂t : yoneda.map i ≫ t = yoneda.map s ≫ atlas := by
    calc yoneda.map i ≫ t
        = (yoneda.map l₀ ≫ hf₀.fst lK') ≫ (oAtlas ≫ h.hom) := by rw [hiMap, htdef]
      _ = yoneda.map l₀ ≫ (hf₀.fst lK' ≫ oAtlas) ≫ h.hom := by
          simp only [Category.assoc]
      _ = yoneda.map l₀ ≫ (yoneda.map (hf₀.snd lK') ≫ lK') ≫ h.hom := by rw [hf₀.w]
      _ = (yoneda.map l₀ ≫ yoneda.map (hf₀.snd lK')) ≫ lK' ≫ h.hom := by
          simp only [Category.assoc]
      _ = yoneda.map (l₀ ≫ hf₀.snd lK') ≫ lK' ≫ h.hom := by
          rw [← CategoryTheory.Functor.map_comp]
      _ = yoneda.map (𝟙 _) ≫ lK' ≫ h.hom := by rw [hl₀]
      _ = lK' ≫ h.hom := by rw [CategoryTheory.Functor.map_id, Category.id_comp]
      _ = w₀ := hlK'
      _ = yoneda.map s ≫ atlas := hw₀.symm
  -- The map from `Spec Ω` to the scheme `P''`.
  let v := ht.lift' i s hi₂t
  have hvd : v ≫ d = s := ht.lift'_snd i s hi₂t
  -- The element of the fibre of the point of the small étale site.
  let vZ : (AlgebraicGeometry.Scheme.pointSmallEtale s).fiber.obj Z :=
    Over.homMk v hvd
  let v' : q'.fiber.obj Z := ULift.up vZ
  let eZ : q'.fiber.Elements := Functor.elementsMk _ Z v'
  -- The map from `F.obj Z` to the given étale object.
  let e := yoneda.preimage (ht.fst atlas)
  have hme : yoneda.map e = ht.fst atlas := Functor.map_preimage _ _
  let U' : SimplicialSpaceEtaleSite D := ⟨{ left := O, right := n, hom := h }, hh⟩
  let gL : AlgSpace.ofScheme.obj P'' ⟶ O :=
    AlgSpace.ofScheme.map e ≫ ObjectProperty.homMk oAtlas
  have hgW : gL ≫ h = (AlgSpace.ofScheme.map d ≫ φT) ≫ D.map (𝟙 n) := by
    rw [D.map_id, Category.comp_id]
    apply ObjectProperty.hom_ext
    show gL.hom ≫ h.hom = (AlgSpace.ofScheme.map d ≫ φT).hom
    show (yoneda.map e ≫ oAtlas) ≫ h.hom = yoneda.map d ≫ atlas
    calc (yoneda.map e ≫ oAtlas) ≫ h.hom
        = (ht.fst atlas ≫ oAtlas) ≫ h.hom := by rw [hme]
      _ = ht.fst atlas ≫ (oAtlas ≫ h.hom) := Category.assoc _ _ _
      _ = ht.fst atlas ≫ t := by rw [← htdef]
      _ = yoneda.map d ≫ atlas := ht.w atlas
  let gF : F.obj Z ⟶ U' := ObjectProperty.homMk { left := gL, right := 𝟙 n, w := hgW }
  let tF : q.fiber.obj U' := CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.fiberMk
    (p := Functor.Elements.π q'.fiber ⋙ F) (U := eZ) gF
  exact ⟨tF⟩

end HodgeAtoms.Stack
