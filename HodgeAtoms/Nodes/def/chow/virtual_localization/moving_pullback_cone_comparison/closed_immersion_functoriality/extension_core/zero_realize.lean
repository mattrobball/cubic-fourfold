module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_point
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.embedding_chart
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
/-- A chart section in the image of a marked bundle-valued morphism is
represented by the restriction of its marking along the given scheme map. -/
theorem coneSpecialization_zeroRealize {F C : StackInGroupoids.{0}} {hF : IsDeligneMumford F}
    {r : ℕ} {E : StackFiniteLocallyFreeModule F}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection F hF r E)
    (e : StackInGroupoids.Hom C V.total) (z : C.toSchPseudofunctor.CoGrothendieck)
    {u : F.toSchPseudofunctor.CoGrothendieck}
    (h : (map V.proj).obj ((map e).obj z) ⟶ u)
    (φ : Over.mk h.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
        ((totalSpaceScheme u.base).obj (E.pullback u)))
    (hz : V.universal.1 (op ((map e).obj z)) = bundleChartSection E h φ)
    {T : Scheme.{0}} (c : V.total.toSchPseudofunctor.obj ⟨op T⟩)
    (f : (map V.proj).obj ⟨T,c⟩ ⟶ u)
    (d : Over.mk f.base ⟶ Over.mk h.base)
    (ht : V.universal.1 (op ⟨T,c⟩) = bundleChartSection E f (d ≫ φ)) :
    ∃ a : C.toSchPseudofunctor.obj ⟨op T⟩,
      Nonempty ((e.app ⟨op T⟩).toFunctor.obj a ≅ c) := by
  obtain ⟨l,hl,lh⟩ := StackBigFlatSite.factor_over _ F.isGroupoid f h d.left (Over.w d)
  have he : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map l.op
      (V.universal.1 (op ((map e).obj z))) = V.universal.1 (op ⟨T,c⟩) := by
    rw [hz,ht,map_bundleChartSection]
    exact bundleChartSection_congr E lh _ _ (congrArg (· ≫ φ.left) hl)
  have hrep := V.represents
  rw [sectionElementsPrecomp_def] at hrep
  let Q : V.total.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).Elements :=
    { obj := fun y => (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).elementsMk
        ((Pseudofunctor.CoGrothendieck.map V.proj).op.obj y) (V.universal.1 y)
      map := fun f => Functor.Elements.homMk ((Pseudofunctor.CoGrothendieck.map V.proj).op.map f)
        (V.universal.2 f) }
  have : Q.IsEquivalence := hrep
  let G : Q.obj (op ((map e).obj z)) ⟶ Q.obj (op ⟨T,c⟩) := Functor.Elements.homMk l.op he
  obtain ⟨k,hk⟩ := Q.map_surjective G
  have hk' : (map V.proj).map k.unop = l := congrArg (fun m => m.hom.unop) hk
  have hb : k.unop.base = d.left := (congrArg (fun m => m.base) hk').trans hl
  let a := Pseudofunctor.CoGrothendieck.domainCartesianLift z.fiber d.left
  let j : a ⟶ z := Pseudofunctor.CoGrothendieck.cartesianLift z.fiber d.left
  obtain ⟨p,hp,_⟩ := StackBigFlatSite.factor_over _ V.total.isGroupoid ((map e).map j)
    k.unop (𝟙 T) ((congrArg (𝟙 T ≫ ·) hb).trans (Category.id_comp _))
  exact ⟨a.fiber,nonempty_fiber_iso_of_base_eq_id (X := V.total) p hp⟩
end HodgeAtoms.Stack
