module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site.api
public import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Point.Map
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology
import Mathlib.CategoryTheory.Comma.LocallySmall
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.points_conservative.relativeCechTotalSite_chartNeighborhoodFunctor_isCocontinuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.points_conservative.relativeCechTotalSite_pointFiber_toPoints
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.points_conservative.relativeCechTotalSite_pointSmallEtale_fiberToPoints_natural

public noncomputable section

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

/-- A sieve on a chart of the total small etale site of a semisimplicial diagram of
algebraic spaces, whose point fibers are jointly hit by its arrows, has a vertical
witness for every underlying point of the chart. -/
@[blueprint "relativeCechTotalSite_verticalWitness"]
theorem relativeCechTotalSite_verticalWitness
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) :
    let J := SimplicialSpaceEtaleSite.topology D
    ∀ (U : SimplicialSpaceEtaleSite D) (R : Sieve U),
      (∀ (Φ : ObjectProperty.FullSubcategory
          (fun _ : GrothendieckTopology.Point.{u + 1} J => True))
        (x : Φ.obj.fiber.obj U),
        ∃ (V : SimplicialSpaceEtaleSite D) (g : V ⟶ U) (_ : R g),
          ∃ y : Φ.obj.fiber.obj V, Φ.obj.fiber.map g y = x) →
      ∀ x : Points ((SimplicialSpaceEtaleSite.source).obj U).obj,
        ∃ (V : SimplicialSpaceEtaleSite D) (g : V ⟶ U), R g ∧
          IsIso (SimplicialSpaceEtaleSite.hom g).right ∧
          ∃ y : Points ((SimplicialSpaceEtaleSite.source).obj V).obj,
            Points.map ((SimplicialSpaceEtaleSite.source).map g).hom y = x := by
  intro J U R hR x
  classical
  -- Lift the underlying point `x` to a point `p` of the total site, at the fixed
  -- index of `U`, with a natural identification of fibers with underlying points.
  -- This is the construction of `relativeCechTotalSite_point_lift`, for a general `D`.
  obtain ⟨T, atlas, hatlas⟩ :=
    (ObjectProperty.FullSubcategory.obj U).left.property.exists_etaleAtlas
  obtain ⟨i, y, hy⟩ := exists_affineCover_point_lift hatlas x
  change Points (ObjectProperty.FullSubcategory.obj U).left.obj at x
  let yT : Points (yoneda.obj T) := Points.map (yoneda.map (T.affineCover.f i)) y
  have hyT : Points.map atlas yT = x := by
    dsimp [yT]
    rw [← pointsMap_comp (yoneda.map (T.affineCover.f i)) atlas y]
    exact hy
  obtain ⟨z, hz⟩ := Points.exists_rep yT
  obtain ⟨K, hK, ⟨e⟩⟩ := z.isSpecOfField
  let _ : Field K := hK.toField
  let Ω := SeparableClosure K
  let s : Spec (CommRingCat.of Ω) ⟶ T :=
    (yonedaEquiv.symm z.x).app (op (Spec (CommRingCat.of Ω)))
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ e.inv)
  let q : (AlgebraicGeometry.Scheme.smallEtaleTopology T).Point :=
    AlgebraicGeometry.Scheme.pointSmallEtale s
  let n := (ObjectProperty.FullSubcategory.obj U).right
  let φT : AlgSpace.ofScheme.obj T ⟶ D.obj n :=
    ObjectProperty.homMk atlas ≫ (ObjectProperty.FullSubcategory.obj U).hom
  have hφT : IsEtaleSpaceHom φT :=
    isEtaleSpaceHom_comp _ _ (isEtaleSpaceHom_of_etaleAtlas _ hatlas)
      (ObjectProperty.FullSubcategory.property U)
  let F := relativeCechTotalSite_chartNeighborhoodFunctor D n T φT hφT
  have hF := relativeCechTotalSite_chartNeighborhoodFunctor_isCocontinuous
    D n T φT hφT
  letI : F.IsCocontinuous (AlgebraicGeometry.Scheme.smallEtaleTopology T) J := hF
  let q' : GrothendieckTopology.Point.{u + 1}
      (AlgebraicGeometry.Scheme.smallEtaleTopology T) := {
    fiber := q.fiber ⋙ CategoryTheory.uliftFunctor.{u + 1}
    isCofiltered := by
      apply Functor.isCofiltered_elements
    initiallySmall := initiallySmall_of_essentiallySmall _
    jointly_surjective := by
      intro Z S hS x'
      obtain ⟨Y, g, hg, y', hy'⟩ := q.jointly_surjective S hS x'.down
      refine ⟨Y, g, hg, ULift.up y', ?_⟩
      change ULift.up ((q.fiber.map g) y') = x'
      exact congrArg ULift.up hy'
  }
  letI : LocallySmall.{u + 1} (SimplicialSpaceEtaleSite D) := {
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
  letI : InitiallySmall q'.fiber.Elements := q'.initiallySmall
  letI : IsCofiltered q'.fiber.Elements := q'.isCofiltered
  let p : GrothendieckTopology.Point.{u + 1} J := q'.map.{u + 1} F J
  let β : ∀ Z : T.Etale, q'.fiber.obj Z →
      Points ((SimplicialSpaceEtaleSite.source).obj (F.obj Z)).obj :=
    fun Z x' => Points.mk ⟨Spec (CommRingCat.of Ω),
      IsSpecOfField.ofSpec _ (Field.toIsField Ω), x'.down.left⟩
  have hβ : ∀ {Z Z' : T.Etale} (g : Z ⟶ Z') (x' : q'.fiber.obj Z),
      Points.map ((SimplicialSpaceEtaleSite.source).map (F.map g)).hom (β Z x') =
        β Z' ((q'.fiber).map g x') := by
    intro Z Z' g x'
    exact relativeCechTotalSite_pointSmallEtale_fiberToPoints_natural
      T Ω s g x'.down
  obtain ⟨α, hαnat, hαrep⟩ :=
    relativeCechTotalSite_pointFiber_toPoints D T q' F β hβ
  let Z₀ : T.Etale := AlgebraicGeometry.Scheme.Etale.mk (𝟙 T)
  let v₀ : q.fiber.obj Z₀ := Over.homMk s (by simp [Z₀])
  let e₀ : q'.fiber.Elements := Functor.elementsMk _ Z₀ (ULift.up v₀)
  have hZ₀ : Z₀.hom = 𝟙 T := rfl
  let g₀ : F.obj Z₀ ⟶ U := ObjectProperty.homMk {
    left := AlgSpace.ofScheme.map Z₀.hom ≫ ObjectProperty.homMk atlas
    right := 𝟙 n
    w := by
      change (AlgSpace.ofScheme.map Z₀.hom ≫ ObjectProperty.homMk atlas) ≫
          (ObjectProperty.FullSubcategory.obj U).hom =
        (AlgSpace.ofScheme.map Z₀.hom ≫ φT) ≫ D.map (𝟙 n)
      simp [φT, Category.assoc]
  }
  let t : p.fiber.obj U :=
    CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.fiberMk
      (p := Functor.Elements.π q'.fiber ⋙ F) (U := e₀) g₀
  have hpoint :
      Points.mk ⟨Spec (CommRingCat.of Ω),
        IsSpecOfField.ofSpec _ (Field.toIsField Ω), s⟩ = yT := by
    rw [← hz]
    apply Points.sound
    refine ⟨Spec (CommRingCat.of Ω),
      IsSpecOfField.ofSpec _ (Field.toIsField Ω), 𝟙 _,
      Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ e.inv, ?_⟩
    exact yonedaEquiv_symm_app_apply z.x (op (Spec (CommRingCat.of Ω)))
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ e.inv)
  have hsource :
      ((SimplicialSpaceEtaleSite.source).map g₀).hom =
        yoneda.map Z₀.hom ≫ atlas := by
    change yoneda.map Z₀.hom ≫ atlas = _
    rfl
  have hYon : yoneda.map (𝟙 T) = 𝟙 (yoneda.obj T) := by
    ext Y f
    rfl
  have hinner : ∀ z' : Points (yoneda.obj T),
      Points.map (yoneda.map Z₀.hom) z' = z' := by
    intro z₁
    calc
      Points.map (yoneda.map Z₀.hom) z₁ =
          Points.map (yoneda.map (𝟙 T)) z₁ := by rw [hZ₀]; rfl
      _ = Points.map (𝟙 (yoneda.obj T)) z₁ :=
        congrArg (fun φ => Points.map φ z₁) hYon
      _ = z₁ := pointsMap_id _ _
  have hmap :
      Points.map ((SimplicialSpaceEtaleSite.source).map g₀).hom
        (β Z₀ (ULift.up v₀)) = x := by
    change Points.map ((SimplicialSpaceEtaleSite.source).map g₀).hom
      (Points.mk ⟨Spec (CommRingCat.of Ω),
        IsSpecOfField.ofSpec _ (Field.toIsField Ω), s⟩) = x
    calc
      _ = Points.map atlas
          (Points.map (yoneda.map Z₀.hom)
            (Points.mk ⟨Spec (CommRingCat.of Ω),
              IsSpecOfField.ofSpec _ (Field.toIsField Ω), s⟩)) := by
            rw [hsource]
            exact pointsMap_comp _ _ _
      _ = Points.map atlas
          (Points.mk ⟨Spec (CommRingCat.of Ω),
            IsSpecOfField.ofSpec _ (Field.toIsField Ω), s⟩) := by
            exact congrArg (Points.map atlas) (hinner _)
      _ = Points.map atlas yT := by exact congrArg (Points.map atlas) hpoint
      _ = x := hyT
  have hαt : α U t = x := by
    have hrepr : α U t =
        Points.map ((SimplicialSpaceEtaleSite.source).map g₀).hom
          (β Z₀ (ULift.up v₀)) := by
      simpa [t, e₀] using hαrep e₀ U g₀
    exact hrepr.trans hmap
  obtain ⟨V, g, hgR, y, hy⟩ := hR ⟨p, trivial⟩ t
  have hy' : p.fiber.map g y = t := hy
  refine ⟨V, g, hgR, ?_, α V y, ?_⟩
  · -- The index component of `g` is an isomorphism: both `y` and `t` are represented
    -- at the fixed index `n`, and equality in the cofiltered fiber identifies the
    -- composite of their index maps with the identity at `n`.
    refine (SimplicialSpaceEtaleSite.isIso_hom_right_iff g).mpr ?_
    let pp : q'.fiber.Elements ⥤ SimplicialSpaceEtaleSite D :=
      Functor.Elements.π q'.fiber ⋙ F
    obtain ⟨e₁, g₁, hg₁⟩ :=
      CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.fiberMk_jointly_surjective
        (p := pp) y
    have hcomp :
        CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.fiberMk
          (p := pp) (g₁ ≫ g) = t := by
      have h1 :=
        CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.fiber_map_fiberMk
          (p := pp) g₁ g
      rw [hg₁] at h1
      exact h1.symm.trans hy'
    let m := IsCofiltered.min e₀ e₁
    let hL := IsCofiltered.minToLeft e₀ e₁
    let hRr := IsCofiltered.minToRight e₀ e₁
    have hEqMk :
        CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.fiberMk
            (p := pp) (pp.map hL ≫ g₀) =
          CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.fiberMk
            (p := pp) (pp.map hRr ≫ (g₁ ≫ g)) := by
      rw [CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.fiberMk_map_comp
          (p := pp) hL g₀,
        CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.fiberMk_map_comp
          (p := pp) hRr (g₁ ≫ g)]
      exact hcomp.symm
    obtain ⟨W, cw, hW⟩ :=
      CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.exists_of_fiberMk_eq_fiberMk
        (p := pp) hEqMk
    have hcompRight : ∀ {A B C : SimplicialSpaceEtaleSite D} (a : A ⟶ B) (b : B ⟶ C),
        (a ≫ b).hom.right = a.hom.right ≫ b.hom.right := fun a b => rfl
    have hFright : ∀ {Z Z' : T.Etale} (φ : Z ⟶ Z'),
        (F.map φ).hom.right = 𝟙 n := fun φ => rfl
    have hg₀right : g₀.hom.right = 𝟙 n := rfl
    have hppmap : ∀ {E E' : q'.fiber.Elements} (φ : E ⟶ E'),
        pp.map φ = F.map φ.hom := fun φ => rfl
    have hright :
        g₁.hom.right ≫ g.hom.right = 𝟙 n := by
      have h := congrArg (fun f => f.hom.right) hW
      simp only [hcompRight, hppmap, hFright, hg₀right] at h
      calc (g₁.hom.right ≫ g.hom.right : n ⟶ n)
          = 𝟙 n ≫ 𝟙 n ≫ g₁.hom.right ≫ g.hom.right := by
            rw [Category.id_comp, Category.id_comp]
        _ = 𝟙 n ≫ 𝟙 n ≫ 𝟙 n := h.symm
        _ = 𝟙 n := by rw [Category.id_comp, Category.id_comp]
    have hother :
        g.hom.right ≫ g₁.hom.right = 𝟙 _ := by
      have key :
          (g₁.hom.right).unop ≫ (g.hom.right).unop = 𝟙 _ := by
        apply SemiSimplexCategory.hom_ext
        simp only [SemiSimplexCategory.homEquiv_comp, SemiSimplexCategory.homEquiv_id]
        ext i
        exact congrArg Fin.val (StrictMono.apply_eq
          (f := ⇑(SemiSimplexCategory.homEquiv
            ((g₁.hom.right).unop ≫ (g.hom.right).unop)))
          (OrderEmbedding.strictMono _))
      apply Quiver.Hom.unop_inj
      simp only [CategoryTheory.unop_comp, CategoryTheory.unop_id]
      exact key
    exact ⟨⟨g₁.hom.right, hother, hright⟩⟩
  · rw [show Points.map ((SimplicialSpaceEtaleSite.source).map g).hom (α V y) =
        α U (p.fiber.map g y) from by simpa [p] using hαnat g y, hy', hαt]

end HodgeAtoms.Stack
