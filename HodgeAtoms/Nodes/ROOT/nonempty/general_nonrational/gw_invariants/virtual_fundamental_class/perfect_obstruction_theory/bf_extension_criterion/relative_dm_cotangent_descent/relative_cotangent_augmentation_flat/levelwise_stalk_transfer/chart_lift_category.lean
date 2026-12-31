module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
public import Mathlib.CategoryTheory.Sites.Point.Basic
import Mathlib.Algebra.Category.Ring.Colimits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- An object of the chart-lift category: a point of the total small étale site lying over a
total-site object `U`, together with an étale chart `V` of `X` and a lift of `U` to `V`. -/
structure ChartLift {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) where
  /-- The total-site object. -/
  U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))
  /-- The element of the point over `U`. -/
  x : p.fiber.obj U
  /-- The étale chart of `X`. -/
  V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor
  /-- The lift of `U` to `V` over `X`. -/
  lift : relativeCechEtaleLift hS f hf a U V

/-- A chart-lift is affine when both its total-site object `U` and its étale chart `V` of `X`
are affine: the algebraic space underlying `U` is isomorphic to an affine scheme, and `V` is an
affine object of the small étale site of `X`. -/
def IsAffineChartLift {p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))}
    (k : ChartLift hS f hf a p) : Prop :=
  IsAffineEtaleObject k.V ∧ ∃ A : AlgebraicGeometry.Scheme.{u}, AlgebraicGeometry.IsAffine A ∧
    Nonempty ((SimplicialSpaceEtaleSite.source).obj k.U ≅ AlgSpace.ofScheme.obj A)

/-- The forgetful functor from algebraic-space étale charts of `X` to algebraic spaces,
sending a chart to its underlying algebraic space and a chart morphism to its underlying
algebraic-space morphism `EtaleSiteHom.φ`. Transparent (`abbrev`) so that its object and
map projections reduce definitionally. -/
abbrev chartLiftEtaleForget : AlgebraicSpaceEtaleObject X.toSchPseudofunctor ⥤ AlgSpace.{u} where
  obj V := V.V
  map φ := φ.φ
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The comma object attached to a chart-lift: the element of the point over its total-site
object on the left, its étale chart on the right, and its lift as the arrow between their
underlying algebraic spaces. Transparent (`abbrev`) so that its left, right and hom
projections reduce definitionally. -/
noncomputable abbrev chartLiftCommaObj (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))))
    (k : ChartLift hS f hf a p) :
    Comma (Functor.Elements.π p.fiber ⋙ SimplicialSpaceEtaleSite.source)
      (chartLiftEtaleForget (X := X)) where
  left := Functor.elementsMk p.fiber k.U k.x
  right := k.V
  hom := k.lift.liftedMap

/-- A morphism of the chart-lift category from `k` to `k'`: a morphism in the opposite of
the comma category of the point's elements and the étale charts, induced along
`chartLiftCommaObj` (its left component is a site morphism from `k'.U` to `k.U` along which
the point elements are compatible, its right component is an étale morphism from `k'.V` to
`k.V`, and its square is the equality of the two composites of underlying algebraic-space
maps), together with compatibility of the two composites of the 2-isomorphisms defining
the lifts over `X` (`hComparison`). -/
structure chartLiftHom {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {p : GrothendieckTopology.Point.{u + 1}
      (SimplicialSpaceEtaleSite.topology
        (strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))}
    (k k' : ChartLift hS f hf a p) where
  hom : InducedCategory.Hom
      (D := (Comma (Functor.Elements.π p.fiber ⋙ SimplicialSpaceEtaleSite.source)
        (chartLiftEtaleForget (X := X)))ᵒᵖ)
      (F := fun k => Opposite.op (chartLiftCommaObj hS f hf a p k)) k k'
  hComparison :
    (k'.lift.comparison ≪≫
        Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom k'.lift.liftedMap.hom)
          hom.hom.unop.right.iso ≪≫
        (Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso
          (show (HodgeAtoms.Stack.ofPresheafHom k'.lift.liftedMap.hom ≫
                HodgeAtoms.Stack.ofPresheafHom hom.hom.unop.right.φ.hom) ≅
              (HodgeAtoms.Stack.ofPresheafHom
                  ((SimplicialSpaceEtaleSite.source).map hom.hom.unop.left.hom).hom ≫
                HodgeAtoms.Stack.ofPresheafHom k.lift.liftedMap.hom) from
            CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
              (show k'.lift.liftedMap.hom ≫ hom.hom.unop.right.φ.hom =
                  ((SimplicialSpaceEtaleSite.source).map hom.hom.unop.left.hom).hom ≫
                    k.lift.liftedMap.hom from
                congrArg (fun φ : (SimplicialSpaceEtaleSite.source).obj k'.U ⟶ k.V.V => φ.hom)
                  hom.hom.unop.w.symm))
          (k.V.v : (ofAlgSpace k.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)) =
    (relativeCechEtaleAugmentationNaturality hS f hf a hom.hom.unop.left.hom ≪≫
        Bicategory.whiskerLeftIso
          (HodgeAtoms.Stack.ofPresheafHom
            ((SimplicialSpaceEtaleSite.source).map hom.hom.unop.left.hom).hom) k.lift.comparison ≪≫
        (Bicategory.associator _ _ _).symm)

/-- The underlying comma morphism of a chart-lift morphism: a morphism from the comma
object of `k'` to the comma object of `k` in the comma category. -/
noncomputable abbrev chartLiftHom.comm {p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))}
    {k k' : ChartLift hS f hf a p} (h : chartLiftHom hS f hf a k k') :
    chartLiftCommaObj hS f hf a p k' ⟶ chartLiftCommaObj hS f hf a p k :=
  h.hom.hom.unop

/-- The site component of a chart-lift morphism: the underlying morphism in `p.fiber.Elements`
of the left component of its comma morphism, a morphism from `k'.U` to `k.U`. -/
noncomputable abbrev chartLiftHom.g {p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))}
    {k k' : ChartLift hS f hf a p} (h : chartLiftHom hS f hf a k k') : k'.U ⟶ k.U :=
  h.comm.left.hom

/-- The étale component of a chart-lift morphism: the right component of its comma morphism,
an étale morphism from `k'.V` to `k.V`. -/
noncomputable abbrev chartLiftHom.etale {p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))}
    {k k' : ChartLift hS f hf a p} (h : chartLiftHom hS f hf a k k') : k'.V ⟶ k.V :=
  h.comm.right

/-- Point compatibility of a chart-lift morphism: the point element of `k'` maps along its
site component to the point element of `k`. -/
noncomputable abbrev chartLiftHom.hPoint {p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))}
    {k k' : ChartLift hS f hf a p} (h : chartLiftHom hS f hf a k k') :
    p.fiber.map h.g k'.x = k.x :=
  h.comm.left.map_val

/-- The square of underlying algebraic-space maps of a chart-lift morphism: the comma
square of its comma morphism. -/
noncomputable abbrev chartLiftHom.hSquare {p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))}
    {k k' : ChartLift hS f hf a p} (h : chartLiftHom hS f hf a k k') :
    (SimplicialSpaceEtaleSite.source).map h.g ≫ k.lift.liftedMap =
      k'.lift.liftedMap ≫ h.etale.φ :=
  h.comm.w

/-- Extensionality for chart-lift morphisms: two are equal if their site and étale
components are equal, the remaining fields being propositions. -/
@[ext]
theorem chartLiftHom_ext {p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))}
    {k k' : ChartLift hS f hf a p} {g₁ g₂ : chartLiftHom hS f hf a k k'}
    (hg : g₁.g = g₂.g) (he : g₁.etale = g₂.etale) : g₁ = g₂ := by
  obtain ⟨⟨u₁⟩, _⟩ := g₁
  obtain ⟨⟨u₂⟩, _⟩ := g₂
  have hleft : u₁.unop.left = u₂.unop.left :=
    Functor.Elements.Hom.ext hg
  have hright : u₁.unop.right = u₂.unop.right := he
  have hcomm : u₁.unop = u₂.unop :=
    Comma.hom_ext _ _ hleft hright
  have hu : u₁ = u₂ := by
    rw [← Quiver.Hom.op_unop u₁, ← Quiver.Hom.op_unop u₂]
    exact congrArg Quiver.Hom.op hcomm
  cases hu
  rfl

/-- The category structure on the chart-lift category: induced from the opposite of the
comma category along `chartLiftCommaObj` (identities and composition of the underlying
induced comma morphisms), with compatibility over `X` as the extra morphism condition. -/
noncomputable instance chartLiftCategory {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S)
    (hf : IsRepresentableWith (fun _ _ _ => True) f) (a : SmoothAtlas S.toSchPseudofunctor)
    (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    Category (ChartLift hS f hf a p) where
  Hom k k' := chartLiftHom hS f hf a k k'
  id k :=
    { hom := InducedCategory.homMk (𝟙 _)
      hComparison := by
        apply CategoryTheory.Iso.ext
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro T
        apply Cat.Hom₂.ext
        ext x
        cases x with | up x =>
        cases x with | mk x =>
        have hnat : ((relativeCechEtaleAugmentationNaturality hS f hf a (𝟙 k.U)).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ =
            𝟙 _ := by
          let i := k.U.obj.right
          let e := (relativeCechAlgebraicSpaceModels hS f hf a i).1.2
          let p := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            (f ≫ relativeCechPowerDiagonal (Fin (i.unop.len + 1)) S.toSchPseudofunctor)
            (relativeCechPowerHom (Fin (i.unop.len + 1)) a.map)
          let y : (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
              (relativeCechAlgebraicSpaceModels hS f hf a i).1.1).obj T.as :=
            k.U.obj.hom.hom.app T.as x
          let z := (e.inv.app T).toFunctor.obj ⟨⟨y⟩⟩
          have hsrc :
              ((relativeCechSourceAugmentationNaturality hS f hf a (𝟙 i)).inv.as.app T).toNatTrans.app ⟨⟨y⟩⟩ =
                (p.app T).toFunctor.map ((e.unit.hom.as.app T).toNatTrans.app z) := by
            rw [relativeCechSourceAugmentationNaturality_eq hS f hf a (𝟙 i)]
            dsimp only [Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv,
              Bicategory.whiskerRightIso_inv]
            erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
              Cat.whiskerLeft_app, Cat.whiskerLeft_app, Cat.whiskerLeft_app,
              Cat.whiskerLeft_app, Cat.whiskerRight_app]
            erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerRight_app,
              Cat.leftUnitor_inv_app, Cat.associator_hom_app]
            simp only [eqToHom_refl, Iso.symm_inv]
            have hmap_id :
                ((mapNatTransHomOfStrongTransIso
                  (e.inv ≫ relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
                    (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map (𝟙 i).unop k)
                    f a.map ≫ e.hom)).inv.as.app T).toNatTrans.app ⟨⟨y⟩⟩ = 𝟙 _ := rfl
            erw [hmap_id]
            have hfid :
                ((e.inv ≫ p).app T).toFunctor.map
                  (𝟙 (((e.inv ≫ relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
                    (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map (𝟙 i).unop k)
                    f a.map ≫ e.hom).app T).toFunctor.obj ⟨⟨y⟩⟩)) = 𝟙 _ :=
              CategoryTheory.Functor.map_id _ _
            erw [hfid, Category.id_comp, Category.id_comp,
              Category.comp_id, Category.comp_id, Category.comp_id, Category.comp_id]
            rfl
          have htri :
              (e.unit.hom.as.app T).toNatTrans.app z ≫
                (e.inv.app T).toFunctor.map ((e.counit.hom.as.app T).toNatTrans.app ⟨⟨y⟩⟩) =
              𝟙 z := by
            let y' : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
                (relativeCechAlgebraicSpaceModels hS f hf a i).1.1)).obj T := ⟨⟨y⟩⟩
            have hzig :
                (e.inv ◁ e.unit.hom) ≫ (α_ e.inv e.hom e.inv).inv ≫ (e.counit.hom ▷ e.inv) =
                  (ρ_ e.inv).hom ≫ (λ_ e.inv).inv := by
              rw [← e.right_triangle_hom]
              dsimp only [Bicategory.rightZigzag]
              bicategory
            have h := congrArg (fun α => (α.as.app T).toNatTrans.app y') hzig
            have hrhs :
                (((ρ_ e.inv).hom ≫ (λ_ e.inv).inv).as.app T).toNatTrans.app y' = 𝟙 z := by
              erw [Cat.Hom₂.comp_app, Cat.rightUnitor_hom_app]
              simp only [eqToHom_refl]
              exact Category.id_comp _
            rw [hrhs] at h
            erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
              Cat.associator_inv_app] at h
            simp only [eqToHom_refl] at h
            erw [Category.id_comp] at h
            exact h
          have hstep :
              ((relativeCechEtaleAugmentationNaturality hS f hf a (𝟙 k.U)).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ =
                ((relativeCechSourceAugmentationNaturality hS f hf a (𝟙 i)).inv.as.app T).toNatTrans.app ⟨⟨y⟩⟩ ≫
                  (p.app T).toFunctor.map ((e.inv.app T).toFunctor.map ((e.counit.hom.as.app T).toNatTrans.app ⟨⟨y⟩⟩)) := by
            have hgen : ∀ (e_nat : HodgeAtoms.Stack.ofPresheafHom
                  (((strictifyRepresentedDiagram
                    (relativeCechDiagram.{u + 1, u, u, u + 1}
                      (C := AlgebraicGeometry.Scheme.{u}) f a.map)
                    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
                    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)).map (InducedCategory.Hom.hom (𝟙 k.U)).right).hom) ≫
                  relativeCechSourceAugmentation hS f hf a i ≅
                  relativeCechSourceAugmentation hS f hf a i)
                (h_iso : HodgeAtoms.Stack.ofPresheafHom k.U.obj.hom.hom ≫
                    HodgeAtoms.Stack.ofPresheafHom
                      (((strictifyRepresentedDiagram
                        (relativeCechDiagram.{u + 1, u, u, u + 1}
                          (C := AlgebraicGeometry.Scheme.{u}) f a.map)
                        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
                        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)).map (InducedCategory.Hom.hom (𝟙 k.U)).right).hom) ≅
                    HodgeAtoms.Stack.ofPresheafHom (InducedCategory.Hom.hom (𝟙 k.U)).left.hom ≫
                      HodgeAtoms.Stack.ofPresheafHom k.U.obj.hom.hom),
                ((Bicategory.whiskerLeftIso
                      (HodgeAtoms.Stack.ofPresheafHom k.U.obj.hom.hom) e_nat.symm ≪≫
                    (Bicategory.associator _ _ _).symm ≪≫
                    Bicategory.whiskerRightIso h_iso (relativeCechSourceAugmentation hS f hf a i) ≪≫
                    Bicategory.associator _ _ _).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ =
                  (e_nat.inv.as.app T).toNatTrans.app ⟨⟨y⟩⟩ ≫
                    (p.app T).toFunctor.map
                      ((e.inv.app T).toFunctor.map ((e.counit.hom.as.app T).toNatTrans.app ⟨⟨y⟩⟩)) := by
              intro e_nat h_iso
              dsimp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
                Bicategory.whiskerRightIso_hom]
              erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
                Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_inv_app, Cat.associator_hom_app]
              erw [Category.comp_id]
              simp only [eqToHom_refl]
              erw [Category.id_comp]
              congr 1
              change ((relativeCechSourceAugmentation hS f hf a i).app T).toFunctor.map _ =
                ((relativeCechSourceAugmentation hS f hf a i).app T).toFunctor.map _
              congr 1
              have heq_hom : ∀ (M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
                  (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
                    (relativeCechAlgebraicSpaceModels hS f hf a i).1.1)).obj T)
                  (φ ψ : M ⟶ N), φ = ψ := fun _ _ _ _ => Subsingleton.elim _ _
              exact heq_hom _ _ _ _
            rw [relativeCechEtaleAugmentationNaturality_eq hS f hf a (𝟙 k.U)]
            exact hgen (relativeCechSourceAugmentationNaturality hS f hf a (𝟙 i)) _
          erw [hstep, hsrc, ← CategoryTheory.Functor.map_comp, htri]
          exact CategoryTheory.Functor.map_id (p.app T).toFunctor z
        have hidEt : ∀ pt : (ofAlgSpace k.V.V).toSchPseudofunctor.obj T,
            ((EtaleSiteHom.iso (𝟙 k.V)).hom.as.app T).toNatTrans.app pt = 𝟙 _ := by
          intro pt
          cases pt with | up pt =>
          cases pt with | mk y =>
          rfl
        have hcompEq : ∀ (hw : k.lift.liftedMap.hom ≫ (EtaleSiteHom.φ (𝟙 k.V)).hom =
              ((SimplicialSpaceEtaleSite.source).map (𝟙 k.U)).hom ≫ k.lift.liftedMap.hom)
            (pt : (ofAlgSpace k.U.obj.left).toSchPseudofunctor.obj T),
            ((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw).hom.as.app T).toNatTrans.app pt =
              𝟙 _ := by
          intro hw pt
          cases pt with | up pt =>
          cases pt with | mk y =>
          exact Subsingleton.elim _ _
        have hpushR : ∀ (e : relativeCechEtaleObjectAugmentation hS f hf a k.U ≅
              HodgeAtoms.Stack.ofPresheafHom (InducedCategory.Hom.hom (𝟙 k.U)).left.hom ≫
                relativeCechEtaleObjectAugmentation hS f hf a k.U)
            (c : relativeCechEtaleObjectAugmentation hS f hf a k.U ≅
              HodgeAtoms.Stack.ofPresheafHom k.lift.liftedMap.hom ≫
                (k.V.v : (ofAlgSpace k.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)),
            ((e ≪≫ Bicategory.whiskerLeftIso
                (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map (𝟙 k.U)).hom) c ≪≫
              (Bicategory.associator _ _ _).symm).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ =
              (e.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
                (c.hom.as.app T).toNatTrans.app
                  (((HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map (𝟙 k.U)).hom).app T).toFunctor.obj ⟨⟨x⟩⟩) := by
          intro e c
          dsimp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom]
          erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.associator_inv_app]
          simp only [eqToHom_refl]
          erw [Category.comp_id]
          rfl
        have hwId : k.lift.liftedMap.hom ≫ (EtaleSiteHom.φ (𝟙 k.V)).hom =
            ((SimplicialSpaceEtaleSite.source).map (𝟙 k.U)).hom ≫ k.lift.liftedMap.hom :=
          congrArg (fun φ : (SimplicialSpaceEtaleSite.source).obj k.U ⟶ k.V.V => φ.hom)
            (show (SimplicialSpaceEtaleSite.source).map (𝟙 k.U) ≫ k.lift.liftedMap =
                k.lift.liftedMap ≫ EtaleSiteHom.φ (𝟙 k.V) from by
              rw [CategoryTheory.Functor.map_id]
              exact (Category.id_comp _).trans (Category.comp_id _).symm).symm
        have hpushL :
            ((k.lift.comparison ≪≫
                Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom k.lift.liftedMap.hom)
                  (EtaleSiteHom.iso (𝟙 k.V)) ≪≫
                (Bicategory.associator _ _ _).symm ≪≫
                Bicategory.whiskerRightIso
                  (show (HodgeAtoms.Stack.ofPresheafHom k.lift.liftedMap.hom ≫
                        HodgeAtoms.Stack.ofPresheafHom (EtaleSiteHom.φ (𝟙 k.V)).hom) ≅
                      (HodgeAtoms.Stack.ofPresheafHom
                          ((SimplicialSpaceEtaleSite.source).map (𝟙 k.U)).hom ≫
                        HodgeAtoms.Stack.ofPresheafHom k.lift.liftedMap.hom) from
                    CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hwId)
                  (k.V.v : (ofAlgSpace k.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ =
              (k.lift.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
                ((EtaleSiteHom.iso (𝟙 k.V)).hom.as.app T).toNatTrans.app
                  (((HodgeAtoms.Stack.ofPresheafHom k.lift.liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩) ≫
                ((CategoryTheory.Iso.hom (Bicategory.whiskerRightIso
                    (show (HodgeAtoms.Stack.ofPresheafHom k.lift.liftedMap.hom ≫
                          HodgeAtoms.Stack.ofPresheafHom (EtaleSiteHom.φ (𝟙 k.V)).hom) ≅
                        (HodgeAtoms.Stack.ofPresheafHom
                            ((SimplicialSpaceEtaleSite.source).map (𝟙 k.U)).hom ≫
                          HodgeAtoms.Stack.ofPresheafHom k.lift.liftedMap.hom) from
                      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hwId)
                    (k.V.v : (ofAlgSpace k.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))).as.app T).toNatTrans.app
                  ⟨⟨x⟩⟩ := by
          dsimp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
            Bicategory.whiskerRightIso_hom]
          erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
            Cat.whiskerRight_app]
          erw [hidEt, hcompEq]
          congr 1
          exact congrArg (fun m => 𝟙 _ ≫ m) (Category.id_comp
            ((k.V.v.app T).toFunctor.map
              (𝟙 ((((CategoryTheory.Pseudofunctor.ofPresheafMap k.lift.liftedMap.hom).vcomp
                  (CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ (𝟙 k.V)).hom)).app T).toFunctor.obj
                ⟨⟨x⟩⟩))))
        show ((k.lift.comparison ≪≫
                Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom k.lift.liftedMap.hom)
                  (EtaleSiteHom.iso (𝟙 k.V)) ≪≫
                (Bicategory.associator _ _ _).symm ≪≫
                Bicategory.whiskerRightIso
                  (show (HodgeAtoms.Stack.ofPresheafHom k.lift.liftedMap.hom ≫
                        HodgeAtoms.Stack.ofPresheafHom (EtaleSiteHom.φ (𝟙 k.V)).hom) ≅
                      (HodgeAtoms.Stack.ofPresheafHom
                          ((SimplicialSpaceEtaleSite.source).map (𝟙 k.U)).hom ≫
                        HodgeAtoms.Stack.ofPresheafHom k.lift.liftedMap.hom) from
                    CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hwId)
                  (k.V.v : (ofAlgSpace k.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ =
            ((relativeCechEtaleAugmentationNaturality hS f hf a (𝟙 k.U) ≪≫
                Bicategory.whiskerLeftIso
                  (HodgeAtoms.Stack.ofPresheafHom
                    ((SimplicialSpaceEtaleSite.source).map (𝟙 k.U)).hom) k.lift.comparison ≪≫
                (Bicategory.associator _ _ _).symm).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩
        rw [hpushL, hpushR, hnat]
        dsimp only [Bicategory.whiskerRightIso_hom]
        erw [Cat.whiskerRight_app]
        erw [hidEt, hcompEq, Category.id_comp]
        exact ((congrArg ((k.lift.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫ ·)
          (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).trans
          (Category.id_comp _).symm }
  comp h₁ h₂ :=
    { hom := InducedCategory.homMk (h₁.hom.hom ≫ h₂.hom.hom)
      hComparison := by
        rename_i ObjX ObjY ObjZ
        apply CategoryTheory.Iso.ext
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro T
        apply Cat.Hom₂.ext
        ext x
        cases x with | up x =>
        cases x with | mk x =>
        have hpushLgen : ∀ {U W : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
              (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
              (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
              (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
            {V1 V2 : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
            (g : U ⟶ W) (lmU : U.obj.left ⟶ V1.V) (lmW : W.obj.left ⟶ V2.V) (e2 : V1 ⟶ V2)
            (hw : lmU.hom ≫ e2.φ.hom = ((SimplicialSpaceEtaleSite.source).map g).hom ≫ lmW.hom)
            (c : relativeCechEtaleObjectAugmentation hS f hf a U ≅
              HodgeAtoms.Stack.ofPresheafHom lmU.hom ≫
                (V1.v : (ofAlgSpace V1.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))
            (pt : (ofAlgSpace U.obj.left).toSchPseudofunctor.obj T),
            ((c ≪≫ Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom lmU.hom) e2.iso ≪≫
                (Bicategory.associator _ _ _).symm ≪≫
              Bicategory.whiskerRightIso
                (show (HodgeAtoms.Stack.ofPresheafHom lmU.hom ≫
                      HodgeAtoms.Stack.ofPresheafHom e2.φ.hom) ≅
                    (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map g).hom ≫
                      HodgeAtoms.Stack.ofPresheafHom lmW.hom) from
                  CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw)
                (V2.v : (ofAlgSpace V2.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)).hom.as.app T).toNatTrans.app pt =
              (c.hom.as.app T).toNatTrans.app pt ≫
                ((EtaleSiteHom.iso e2).hom.as.app T).toNatTrans.app
                  (((HodgeAtoms.Stack.ofPresheafHom lmU.hom).app T).toFunctor.obj pt) ≫
                ((CategoryTheory.Iso.hom (Bicategory.whiskerRightIso
                    (show (HodgeAtoms.Stack.ofPresheafHom lmU.hom ≫
                          HodgeAtoms.Stack.ofPresheafHom e2.φ.hom) ≅
                        (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map g).hom ≫
                          HodgeAtoms.Stack.ofPresheafHom lmW.hom) from
                      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw)
                    (V2.v : (ofAlgSpace V2.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))).as.app T).toNatTrans.app pt := by
          intro U W V1 V2 g lmU lmW e2 hw c pt
          dsimp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
            Bicategory.whiskerRightIso_hom]
          erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
            Cat.whiskerRight_app, Cat.associator_inv_app]
          simp only [eqToHom_refl]
          erw [Category.id_comp]
          rfl
        have hpushRgen : ∀ {U W : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
              (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
              (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
              (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
            {V2 : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
            (g : U ⟶ W) (lmW : W.obj.left ⟶ V2.V)
            (e : relativeCechEtaleObjectAugmentation hS f hf a U ≅
              HodgeAtoms.Stack.ofPresheafHom (InducedCategory.Hom.hom g).left.hom ≫
                relativeCechEtaleObjectAugmentation hS f hf a W)
            (c : relativeCechEtaleObjectAugmentation hS f hf a W ≅
              HodgeAtoms.Stack.ofPresheafHom lmW.hom ≫
                (V2.v : (ofAlgSpace V2.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))
            (pt : (ofAlgSpace U.obj.left).toSchPseudofunctor.obj T),
            ((e ≪≫ Bicategory.whiskerLeftIso
                (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map g).hom) c ≪≫
              (Bicategory.associator _ _ _).symm).hom.as.app T).toNatTrans.app pt =
              (e.hom.as.app T).toNatTrans.app pt ≫
                (c.hom.as.app T).toNatTrans.app
                  (((HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map g).hom).app T).toFunctor.obj pt) := by
          intro U W V2 g lmW e c pt
          dsimp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom]
          erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.associator_inv_app]
          simp only [eqToHom_refl]
          erw [Category.comp_id]
          rfl
        have hetComp : ∀ {V1 V2 V3 : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
            (e1 : V1 ⟶ V2) (e2 : V2 ⟶ V3)
            (pt : (ofAlgSpace V1.V).toSchPseudofunctor.obj T),
            ((EtaleSiteHom.iso (e1 ≫ e2)).hom.as.app T).toNatTrans.app pt =
              ((EtaleSiteHom.iso e1).hom.as.app T).toNatTrans.app pt ≫
                ((EtaleSiteHom.iso e2).hom.as.app T).toNatTrans.app
                  (((HodgeAtoms.Stack.ofPresheafHom e1.φ.hom).app T).toFunctor.obj pt) := by
          intro V1 V2 V3 e1 e2 pt
          have hα : ∀ {W1 W2 : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (e : W1 ⟶ W2)
              (y : W1.V.obj.obj T.as),
              (EtaleSiteHom.α e T.as y).hom =
                ((EtaleSiteHom.iso e).hom.as.app T).toNatTrans.app ⟨⟨y⟩⟩ := by
            intro W1 W2 e y
            exact congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk y)))
              (Pseudofunctor.StrongTrans.isoApp_hom (EtaleSiteHom.iso e) ⟨T.as⟩)
          cases pt with | up pt =>
          cases pt with | mk y =>
          rw [← hα e1 y, ← hα (e1 ≫ e2) y]
          change _ = _ ≫ ((EtaleSiteHom.iso e2).hom.as.app T).toNatTrans.app
            ⟨⟨e1.φ.hom.app T.as y⟩⟩
          rw [← hα e2 (e1.φ.hom.app T.as y)]
          exact EtaleSiteHom.comp_α_hom e1 e2 T.as y
        have hsqComp : (SimplicialSpaceEtaleSite.source).map (h₂.g ≫ h₁.g) ≫ ObjX.lift.liftedMap =
            ObjZ.lift.liftedMap ≫ (h₂.etale ≫ h₁.etale).φ := by
          rw [CategoryTheory.Functor.map_comp]
          exact (Category.assoc _ _ _).trans ((congrArg _ h₁.hSquare).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h₁.etale.φ) h₂.hSquare).trans
              (Category.assoc _ _ _))))
        have hwComp : ObjZ.lift.liftedMap.hom ≫ (h₂.etale ≫ h₁.etale).φ.hom =
            ((SimplicialSpaceEtaleSite.source).map (h₂.g ≫ h₁.g)).hom ≫ ObjX.lift.liftedMap.hom :=
          congrArg (fun φ : (SimplicialSpaceEtaleSite.source).obj ObjZ.U ⟶ ObjX.V.V => φ.hom)
            hsqComp.symm
        have hw2 : ObjZ.lift.liftedMap.hom ≫ h₂.etale.φ.hom =
            ((SimplicialSpaceEtaleSite.source).map h₂.g).hom ≫ ObjY.lift.liftedMap.hom :=
          congrArg (fun φ : (SimplicialSpaceEtaleSite.source).obj ObjZ.U ⟶ ObjY.V.V => φ.hom)
            h₂.hSquare.symm
        have hw1 : ObjY.lift.liftedMap.hom ≫ h₁.etale.φ.hom =
            ((SimplicialSpaceEtaleSite.source).map h₁.g).hom ≫ ObjX.lift.liftedMap.hom :=
          congrArg (fun φ : (SimplicialSpaceEtaleSite.source).obj ObjY.U ⟶ ObjX.V.V => φ.hom)
            h₁.hSquare.symm
        have h2p : (ObjZ.lift.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
              ((EtaleSiteHom.iso h₂.etale).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩) ≫
              ((CategoryTheory.Iso.hom (Bicategory.whiskerRightIso
                  (show (HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom ≫
                        HodgeAtoms.Stack.ofPresheafHom h₂.etale.φ.hom) ≅
                      (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h₂.g).hom ≫
                        HodgeAtoms.Stack.ofPresheafHom ObjY.lift.liftedMap.hom) from
                    CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw2)
                  (ObjY.V.v : (ofAlgSpace ObjY.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))).as.app T).toNatTrans.app
                ⟨⟨x⟩⟩ =
            ((relativeCechEtaleAugmentationNaturality hS f hf a h₂.g).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
              (ObjY.lift.comparison.hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h₂.g).hom).app T).toFunctor.obj
                  ⟨⟨x⟩⟩) := by
          have h := congrArg (β :=
              ((relativeCechEtaleObjectAugmentation hS f hf a ObjZ.U).app T).toFunctor.obj ⟨⟨x⟩⟩ ⟶
                (((HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h₂.g).hom ≫
                    HodgeAtoms.Stack.ofPresheafHom ObjY.lift.liftedMap.hom) ≫
                  (ObjY.V.v : (ofAlgSpace ObjY.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)).app T).toFunctor.obj
                  ⟨⟨x⟩⟩)
            (fun i => (i.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) h₂.hComparison
          rw [hpushLgen h₂.g ObjZ.lift.liftedMap ObjY.lift.liftedMap h₂.etale hw2
              ObjZ.lift.comparison ⟨⟨x⟩⟩,
            hpushRgen h₂.g ObjY.lift.liftedMap
              (relativeCechEtaleAugmentationNaturality hS f hf a h₂.g) ObjY.lift.comparison ⟨⟨x⟩⟩] at h
          exact h
        have h1p : (ObjY.lift.comparison.hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩) ≫
              ((EtaleSiteHom.iso h₁.etale).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom ObjY.lift.liftedMap.hom).app T).toFunctor.obj
                  (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) ≫
              ((CategoryTheory.Iso.hom (Bicategory.whiskerRightIso
                  (show (HodgeAtoms.Stack.ofPresheafHom ObjY.lift.liftedMap.hom ≫
                        HodgeAtoms.Stack.ofPresheafHom h₁.etale.φ.hom) ≅
                      (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h₁.g).hom ≫
                        HodgeAtoms.Stack.ofPresheafHom ObjX.lift.liftedMap.hom) from
                    CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw1)
                  (ObjX.V.v : (ofAlgSpace ObjX.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))).as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩) =
            ((relativeCechEtaleAugmentationNaturality hS f hf a h₁.g).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩) ≫
              (ObjX.lift.comparison.hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h₁.g).hom).app T).toFunctor.obj
                  (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) := by
          have h := congrArg (β :=
              ((relativeCechEtaleObjectAugmentation hS f hf a ObjY.U).app T).toFunctor.obj
                  (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩) ⟶
                (((HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h₁.g).hom ≫
                    HodgeAtoms.Stack.ofPresheafHom ObjX.lift.liftedMap.hom) ≫
                  (ObjX.V.v : (ofAlgSpace ObjX.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)).app T).toFunctor.obj
                  (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩))
            (fun i => (i.hom.as.app T).toNatTrans.app
              (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) h₁.hComparison
          rw [hpushLgen h₁.g ObjY.lift.liftedMap ObjX.lift.liftedMap h₁.etale hw1
              ObjY.lift.comparison
              (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩),
            hpushRgen h₁.g ObjX.lift.liftedMap
              (relativeCechEtaleAugmentationNaturality hS f hf a h₁.g) ObjX.lift.comparison
              (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)] at h
          exact h
        have hwR2 : ((CategoryTheory.Iso.hom (Bicategory.whiskerRightIso
                  (show (HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom ≫
                        HodgeAtoms.Stack.ofPresheafHom h₂.etale.φ.hom) ≅
                      (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h₂.g).hom ≫
                        HodgeAtoms.Stack.ofPresheafHom ObjY.lift.liftedMap.hom) from
                    CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw2)
                  (ObjY.V.v : (ofAlgSpace ObjY.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))).as.app T).toNatTrans.app
                ⟨⟨x⟩⟩ =
            (ObjY.V.v.app T).toFunctor.map
              (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw2).hom.as.app T).toNatTrans.app
                ⟨⟨x⟩⟩) := by
          dsimp only [Bicategory.whiskerRightIso_hom]
          erw [Cat.whiskerRight_app]
        have hwR1 : ((CategoryTheory.Iso.hom (Bicategory.whiskerRightIso
                  (show (HodgeAtoms.Stack.ofPresheafHom ObjY.lift.liftedMap.hom ≫
                        HodgeAtoms.Stack.ofPresheafHom h₁.etale.φ.hom) ≅
                      (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h₁.g).hom ≫
                        HodgeAtoms.Stack.ofPresheafHom ObjX.lift.liftedMap.hom) from
                    CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw1)
                  (ObjX.V.v : (ofAlgSpace ObjX.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))).as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩) =
            (ObjX.V.v.app T).toFunctor.map
              (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw1).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) := by
          dsimp only [Bicategory.whiskerRightIso_hom]
          erw [Cat.whiskerRight_app]
        have hwRComp : ((CategoryTheory.Iso.hom (Bicategory.whiskerRightIso
                  (show (HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom ≫
                        HodgeAtoms.Stack.ofPresheafHom (h₂.etale ≫ h₁.etale).φ.hom) ≅
                      (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map (h₂.g ≫ h₁.g)).hom ≫
                        HodgeAtoms.Stack.ofPresheafHom ObjX.lift.liftedMap.hom) from
                    CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hwComp)
                  (ObjX.V.v : (ofAlgSpace ObjX.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))).as.app T).toNatTrans.app
                ⟨⟨x⟩⟩ =
            (ObjX.V.v.app T).toFunctor.map
              (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hwComp).hom.as.app T).toNatTrans.app
                ⟨⟨x⟩⟩) := by
          dsimp only [Bicategory.whiskerRightIso_hom]
          erw [Cat.whiskerRight_app]
        have hnatDisc :=
          ((EtaleSiteHom.iso h₁.etale).hom.as.app T).toNatTrans.naturality
            (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw2).hom.as.app T).toNatTrans.app
              ⟨⟨x⟩⟩)
        have hdiscEq : (((HodgeAtoms.Stack.ofPresheafHom h₁.etale.φ.hom).app T).toFunctor.map
                (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw2).hom.as.app T).toNatTrans.app
                  ⟨⟨x⟩⟩)) ≫
              (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw1).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) =
            (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hwComp).hom.as.app T).toNatTrans.app
              ⟨⟨x⟩⟩) := Subsingleton.elim _ _
        have innerEq : ((EtaleSiteHom.iso h₁.etale).hom.as.app T).toNatTrans.app
              (((HodgeAtoms.Stack.ofPresheafHom h₂.etale.φ.hom).app T).toFunctor.obj
                (((HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) ≫
            ((ObjX.V.v.app T).toFunctor.map
              (((HodgeAtoms.Stack.ofPresheafHom h₁.etale.φ.hom).app T).toFunctor.map
                (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw2).hom.as.app T).toNatTrans.app
                  ⟨⟨x⟩⟩)) ≫
              ((ObjX.V.v.app T).toFunctor.map
                (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw1).hom.as.app T).toNatTrans.app
                  (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)))) =          ((ObjY.V.v.app T).toFunctor.map
              (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw2).hom.as.app T).toNatTrans.app
                ⟨⟨x⟩⟩)) ≫
            ((EtaleSiteHom.iso h₁.etale).hom.as.app T).toNatTrans.app
              (((HodgeAtoms.Stack.ofPresheafHom ObjY.lift.liftedMap.hom).app T).toFunctor.obj
                (((HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h₂.g).hom).app T).toFunctor.obj
                  ⟨⟨x⟩⟩)) ≫
            ((ObjX.V.v.app T).toFunctor.map
              (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw1).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩))) := by
          erw [← Category.assoc]
          exact (congrArg (· ≫ ((ObjX.V.v.app T).toFunctor.map
              (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw1).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)))) hnatDisc.symm).trans
            (Category.assoc _ _ _)
        have h1b : (ObjZ.lift.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
              ((EtaleSiteHom.iso h₂.etale).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩) ≫
              ((EtaleSiteHom.iso h₁.etale).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom h₂.etale.φ.hom).app T).toFunctor.obj
                  (((HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) ≫
              ((ObjX.V.v.app T).toFunctor.map
                (((HodgeAtoms.Stack.ofPresheafHom h₁.etale.φ.hom).app T).toFunctor.map
                  (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw2).hom.as.app T).toNatTrans.app
                    ⟨⟨x⟩⟩))) ≫
                ((ObjX.V.v.app T).toFunctor.map
                  (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw1).hom.as.app T).toNatTrans.app
                    (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩))) =
            (ObjZ.lift.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
              ((EtaleSiteHom.iso h₂.etale).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩) ≫
              ((ObjY.V.v.app T).toFunctor.map
                (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw2).hom.as.app T).toNatTrans.app
                  ⟨⟨x⟩⟩)) ≫
              ((EtaleSiteHom.iso h₁.etale).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom ObjY.lift.liftedMap.hom).app T).toFunctor.obj
                  (((HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h₂.g).hom).app T).toFunctor.obj
                    ⟨⟨x⟩⟩)) ≫
                ((ObjX.V.v.app T).toFunctor.map
                  (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw1).hom.as.app T).toNatTrans.app
                    (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩))) :=
          congrArg (fun m => (ObjZ.lift.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
              ((EtaleSiteHom.iso h₂.etale).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩) ≫ m) innerEq
        show ((ObjZ.lift.comparison ≪≫
                Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom)
                  (EtaleSiteHom.iso (h₂.etale ≫ h₁.etale)) ≪≫
                (Bicategory.associator _ _ _).symm ≪≫
                Bicategory.whiskerRightIso
                  (show (HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom ≫
                        HodgeAtoms.Stack.ofPresheafHom (h₂.etale ≫ h₁.etale).φ.hom) ≅
                      (HodgeAtoms.Stack.ofPresheafHom
                          ((SimplicialSpaceEtaleSite.source).map (h₂.g ≫ h₁.g)).hom ≫
                        HodgeAtoms.Stack.ofPresheafHom ObjX.lift.liftedMap.hom) from
                    CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hwComp)
                  (ObjX.V.v : (ofAlgSpace ObjX.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ =
            ((relativeCechEtaleAugmentationNaturality hS f hf a (h₂.g ≫ h₁.g) ≪≫
                Bicategory.whiskerLeftIso
                  (HodgeAtoms.Stack.ofPresheafHom
                    ((SimplicialSpaceEtaleSite.source).map (h₂.g ≫ h₁.g)).hom) ObjX.lift.comparison ≪≫
                (Bicategory.associator _ _ _).symm).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩
        rw [hpushLgen (h₂.g ≫ h₁.g) ObjZ.lift.liftedMap ObjX.lift.liftedMap (h₂.etale ≫ h₁.etale)
            hwComp ObjZ.lift.comparison ⟨⟨x⟩⟩,
          hpushRgen (h₂.g ≫ h₁.g) ObjX.lift.liftedMap
            (relativeCechEtaleAugmentationNaturality hS f hf a (h₂.g ≫ h₁.g)) ObjX.lift.comparison ⟨⟨x⟩⟩,
          hetComp h₂.etale h₁.etale
            (((HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩),
          relativeCechEtaleAugmentationNaturality_comp_app hS f hf a h₂.g h₁.g T ⟨⟨x⟩⟩]
        have h1a : (ObjZ.lift.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
              ((EtaleSiteHom.iso h₂.etale).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩) ≫
              ((EtaleSiteHom.iso h₁.etale).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom h₂.etale.φ.hom).app T).toFunctor.obj
                  (((HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) ≫
              ((ObjX.V.v.app T).toFunctor.map
                (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hwComp).hom.as.app T).toNatTrans.app
                  ⟨⟨x⟩⟩)) =
            (ObjZ.lift.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
              ((EtaleSiteHom.iso h₂.etale).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩) ≫
              ((EtaleSiteHom.iso h₁.etale).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom h₂.etale.φ.hom).app T).toFunctor.obj
                  (((HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) ≫
              ((ObjX.V.v.app T).toFunctor.map
                  (((HodgeAtoms.Stack.ofPresheafHom h₁.etale.φ.hom).app T).toFunctor.map
                    (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw2).hom.as.app T).toNatTrans.app
                      ⟨⟨x⟩⟩)) ≫
                (ObjX.V.v.app T).toFunctor.map
                  (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw1).hom.as.app T).toNatTrans.app
                    (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩))) :=
          congrArg (fun m => (ObjZ.lift.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
              ((EtaleSiteHom.iso h₂.etale).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩) ≫
              ((EtaleSiteHom.iso h₁.etale).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom h₂.etale.φ.hom).app T).toFunctor.obj
                  (((HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) ≫ m)
            ((congrArg (ObjX.V.v.app T).toFunctor.map hdiscEq.symm).trans
              (CategoryTheory.Functor.map_comp _ _ _))
        have step1 : (ObjZ.lift.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
                (((EtaleSiteHom.iso h₂.etale).hom.as.app T).toNatTrans.app
                  (((HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩) ≫
                ((EtaleSiteHom.iso h₁.etale).hom.as.app T).toNatTrans.app
                  (((HodgeAtoms.Stack.ofPresheafHom h₂.etale.φ.hom).app T).toFunctor.obj
                    (((HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩))) ≫
                ((CategoryTheory.Iso.hom (Bicategory.whiskerRightIso
                    (show (HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom ≫
                          HodgeAtoms.Stack.ofPresheafHom (h₂.etale ≫ h₁.etale).φ.hom) ≅
                        (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map (h₂.g ≫ h₁.g)).hom ≫
                          HodgeAtoms.Stack.ofPresheafHom ObjX.lift.liftedMap.hom) from
                      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hwComp)
                    (ObjX.V.v : (ofAlgSpace ObjX.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))).as.app T).toNatTrans.app
                  ⟨⟨x⟩⟩ =
              ((ObjZ.lift.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
                ((EtaleSiteHom.iso h₂.etale).hom.as.app T).toNatTrans.app
                  (((HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩) ≫
                ((CategoryTheory.Iso.hom (Bicategory.whiskerRightIso
                    (show (HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom ≫
                          HodgeAtoms.Stack.ofPresheafHom h₂.etale.φ.hom) ≅
                        (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h₂.g).hom ≫
                          HodgeAtoms.Stack.ofPresheafHom ObjY.lift.liftedMap.hom) from
                      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw2)
                    (ObjY.V.v : (ofAlgSpace ObjY.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))).as.app T).toNatTrans.app
                  ⟨⟨x⟩⟩) ≫
                (((EtaleSiteHom.iso h₁.etale).hom.as.app T).toNatTrans.app
                  (((HodgeAtoms.Stack.ofPresheafHom ObjY.lift.liftedMap.hom).app T).toFunctor.obj
                    (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) ≫
                ((CategoryTheory.Iso.hom (Bicategory.whiskerRightIso
                    (show (HodgeAtoms.Stack.ofPresheafHom ObjY.lift.liftedMap.hom ≫
                          HodgeAtoms.Stack.ofPresheafHom h₁.etale.φ.hom) ≅
                        (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h₁.g).hom ≫
                          HodgeAtoms.Stack.ofPresheafHom ObjX.lift.liftedMap.hom) from
                      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw1)
                    (ObjX.V.v : (ofAlgSpace ObjX.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))).as.app T).toNatTrans.app
                  (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) := by
              rw [hwRComp, hwR2, hwR1]
              exact (congrArg (fun m => (ObjZ.lift.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫ m)
                  (Category.assoc _ _ _)).trans
                ((h1a.trans h1b).trans
                  (((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm).trans
                    (congrArg (fun m => m ≫ (((EtaleSiteHom.iso h₁.etale).hom.as.app T).toNatTrans.app
                          (((HodgeAtoms.Stack.ofPresheafHom ObjY.lift.liftedMap.hom).app T).toFunctor.obj
                            (((HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h₂.g).hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) ≫
                        ((ObjX.V.v.app T).toFunctor.map
                          (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw1).hom.as.app T).toNatTrans.app
                            (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)))))
                      (Category.assoc _ _ _))))
        have step2 : ((ObjZ.lift.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
              ((EtaleSiteHom.iso h₂.etale).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩) ≫
              ((CategoryTheory.Iso.hom (Bicategory.whiskerRightIso
                  (show (HodgeAtoms.Stack.ofPresheafHom ObjZ.lift.liftedMap.hom ≫
                        HodgeAtoms.Stack.ofPresheafHom h₂.etale.φ.hom) ≅
                      (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h₂.g).hom ≫
                        HodgeAtoms.Stack.ofPresheafHom ObjY.lift.liftedMap.hom) from
                    CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw2)
                  (ObjY.V.v : (ofAlgSpace ObjY.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))).as.app T).toNatTrans.app
                ⟨⟨x⟩⟩) ≫
              (((EtaleSiteHom.iso h₁.etale).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom ObjY.lift.liftedMap.hom).app T).toFunctor.obj
                  (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) ≫
              ((CategoryTheory.Iso.hom (Bicategory.whiskerRightIso
                  (show (HodgeAtoms.Stack.ofPresheafHom ObjY.lift.liftedMap.hom ≫
                        HodgeAtoms.Stack.ofPresheafHom h₁.etale.φ.hom) ≅
                      (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h₁.g).hom ≫
                        HodgeAtoms.Stack.ofPresheafHom ObjX.lift.liftedMap.hom) from
                    CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw1)
                  (ObjX.V.v : (ofAlgSpace ObjX.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))).as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) =
            (((relativeCechEtaleAugmentationNaturality hS f hf a h₂.g).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
                ((relativeCechEtaleAugmentationNaturality hS f hf a h₁.g).hom.as.app T).toNatTrans.app
                  (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) ≫
                (ObjX.lift.comparison.hom.as.app T).toNatTrans.app
                  (((HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map (h₂.g ≫ h₁.g)).hom).app T).toFunctor.obj
                    ⟨⟨x⟩⟩) := by
              exact (((congrArg (fun m => m ≫ ((EtaleSiteHom.iso h₁.etale).hom.as.app T).toNatTrans.app
                    (((HodgeAtoms.Stack.ofPresheafHom ObjY.lift.liftedMap.hom).app T).toFunctor.obj
                      (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) ≫
                  ((CategoryTheory.Iso.hom (Bicategory.whiskerRightIso
                      (show (HodgeAtoms.Stack.ofPresheafHom ObjY.lift.liftedMap.hom ≫
                            HodgeAtoms.Stack.ofPresheafHom h₁.etale.φ.hom) ≅
                          (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h₁.g).hom ≫
                            HodgeAtoms.Stack.ofPresheafHom ObjX.lift.liftedMap.hom) from
                        CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw1)
                      (ObjX.V.v : (ofAlgSpace ObjX.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))).as.app T).toNatTrans.app
                    (((HodgeAtoms.Stack.ofPresheafHom (h₂.g).hom.left.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) h2p)).trans
                ((Category.assoc _ _ _).trans
                  (congrArg (fun m => ((relativeCechEtaleAugmentationNaturality hS f hf a h₂.g).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫ m) h1p))).trans (Category.assoc _ _ _).symm
        exact step1.trans step2 }
  assoc h₁ h₂ h₃ :=
    chartLiftHom_ext hS f hf a (hg := (Category.assoc h₃.g h₂.g h₁.g).symm)
      (he := (Category.assoc h₃.etale h₂.etale h₁.etale).symm)
  comp_id h :=
    chartLiftHom_ext hS f hf a (hg := Category.id_comp _) (he := Category.id_comp _)
  id_comp h :=
    chartLiftHom_ext hS f hf a (hg := Category.comp_id _) (he := Category.comp_id _)

/-- The forgetful functor from the chart-lift category to the category of points of the total
small étale site: it sends `(U, x, V, lift)` to the element `(U, x)` of `p.fiber`. -/
noncomputable def chartLiftFunctor (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    ChartLift hS f hf a p ⥤ (p.fiber.Elements)ᵒᵖ where
  obj k := op (Functor.elementsMk _ k.U k.x)
  map h := op (Functor.Elements.homMk h.g h.hPoint)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The projection from the chart-lift category to the opposite of the category
of étale charts of `X`: it sends a chart-lift to its étale chart `V` and a
chart-lift morphism to the opposite of its étale morphism. -/
noncomputable def chartLiftEtaleProjection (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    ChartLift hS f hf a p ⥤ (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ where
  obj k := op k.V
  map h := h.etale.op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The source diagram: global functions on the étale chart `V`, obtained by
composing the projection to the étale charts of `X` with the structure
presheaf of `X`. -/
noncomputable def chartLiftSourceDiagram (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    ChartLift hS f hf a p ⥤ CommRingCat.{u + 1} :=
  chartLiftEtaleProjection hS f hf a p ⋙ structurePresheaf X.toSchPseudofunctor

/-- The target diagram: global functions on the total-site object `U`. -/
noncomputable def chartLiftTargetDiagram (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    ChartLift hS f hf a p ⥤ CommRingCat.{u + 1} where
  obj k := CommRingCat.of (globalFunctions k.U.obj.left.obj)
  map h := CommRingCat.ofHom (globalFunctionsMap ((SimplicialSpaceEtaleSite.source).map h.g).hom)
  map_id _ := by
    apply CommRingCat.hom_ext
    exact globalFunctionsMap_id _
  map_comp _ _ := by
    apply CommRingCat.hom_ext
    exact (globalFunctionsMap_comp _ _).symm

/-- The naturality of the pullback along lifts gives the comparison of diagrams. -/
noncomputable def chartLiftMap (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    chartLiftSourceDiagram hS f hf a p ⟶ chartLiftTargetDiagram hS f hf a p where
  app k := CommRingCat.ofHom (globalFunctionsMap k.lift.liftedMap.hom)
  naturality X Y h := by
    show CommRingCat.ofHom ((globalFunctionsMap Y.lift.liftedMap.hom).comp
        (globalFunctionsMap h.etale.φ.hom))
      = CommRingCat.ofHom ((globalFunctionsMap ((SimplicialSpaceEtaleSite.source).map h.g).hom).comp
        (globalFunctionsMap X.lift.liftedMap.hom))
    have hga : (globalFunctionsMap Y.lift.liftedMap.hom).comp (globalFunctionsMap h.etale.φ.hom)
          = globalFunctionsMap ((Y.lift.liftedMap ≫ h.etale.φ).hom) :=
      globalFunctionsMap_comp _ _
    have hgb : (globalFunctionsMap ((SimplicialSpaceEtaleSite.source).map h.g).hom).comp
            (globalFunctionsMap X.lift.liftedMap.hom)
          = globalFunctionsMap
            ((SimplicialSpaceEtaleSite.source).map h.g ≫ X.lift.liftedMap).hom :=
      globalFunctionsMap_comp _ _
    rw [hga, hgb, h.hSquare]
    rfl

end HodgeAtoms.Stack
