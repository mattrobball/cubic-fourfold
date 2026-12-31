module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.CohomologyOverASheafOfSets
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.lifted_topology_functors
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.etale_covering_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.lifted_topology_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0

public section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v w v₁ u₁

theorem etaleSpaceHom_respectsIso :
    MorphismProperty.RespectsIso (fun ⦃A B : AlgSpace.{u}⦄ (t : A ⟶ B) => IsEtaleSpaceHom t) :=
  MorphismProperty.RespectsIso.mk _
    (fun e f hf => isEtaleSpaceHom_comp e.hom f (iso_isEtaleSpaceHom e) hf)
    (fun e f hf => isEtaleSpaceHom_comp f e.hom hf (iso_isEtaleSpaceHom e))

theorem isEtaleSpaceHom_of_isPullback_algSpace {Q X Y Z : AlgSpace.{u}} {p : Q ⟶ X} {q : Q ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback p q f g) (hg : IsEtaleSpaceHom g) :
    IsEtaleSpaceHom p := by
  obtain ⟨Q', p', q', h₁, h₂⟩ := exists_isPullback_algSpace f g
  rw [← h.isoIsPullback_hom_fst _ _ h₁]
  exact isEtaleSpaceHom_comp _ _ (iso_isEtaleSpaceHom _)
    (isEtaleSpaceHom_of_isPullback_fst p' q' f g h₂ hg)

theorem etaleSpaceHom_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (fun ⦃A B : AlgSpace.{u}⦄ (t : A ⟶ B) => IsEtaleSpaceHom t) where
  of_isPullback h hg := isEtaleSpaceHom_of_isPullback_algSpace h.flip hg

variable {C : Type v} [Category.{w} C] {X : Cᵒᵖ ⥤ AlgSpace.{u}}

/-- The index of a chart, as a functor. -/
abbrev chartIndex (X : Cᵒᵖ ⥤ AlgSpace.{u}) (P : MorphismProperty AlgSpace.{u}) :
    SimplicialSpaceEtaleSite X P ⥤ Cᵒᵖ :=
  ObjectProperty.ι _ ⋙ Comma.snd _ _

/-- The structure maps of the charts, as a natural transformation. -/
abbrev chartStructure (X : Cᵒᵖ ⥤ AlgSpace.{u}) (P : MorphismProperty AlgSpace.{u}) :
    SimplicialSpaceEtaleSite.source (X := X) (P := P) ⟶ chartIndex X P ⋙ X :=
  Functor.whiskerLeft (ObjectProperty.ι _) (Comma.natTrans _ _)

variable {A : Type u₁} [Category.{v₁} A]

/-- A family of algebraic spaces with maps to the members of a diagram, as a functor to the
category of all spaces over the diagram. -/
abbrev chartFunctor (s : A ⥤ AlgSpace.{u}) (R : A ⥤ Cᵒᵖ) (τ : s ⟶ R ⋙ X) :
    A ⥤ SimplicialSpaceEtaleSite X ⊤ :=
  ObjectProperty.lift _
    { obj := fun a => { left := s.obj a, right := R.obj a, hom := τ.app a }
      map := fun φ => { left := s.map φ, right := R.map φ, w := τ.naturality φ }
      map_id := fun a => by apply CommaMorphism.ext <;> simp
      map_comp := fun φ ψ => by apply CommaMorphism.ext <;> simp }
    (fun _ => trivial)

theorem chartFunctor_comp_source (s : A ⥤ AlgSpace.{u}) (R : A ⥤ Cᵒᵖ) (τ : s ⟶ R ⋙ X) :
    chartFunctor s R τ ⋙ SimplicialSpaceEtaleSite.source = s := by
  unfold chartFunctor SimplicialSpaceEtaleSite.source
  rfl

/-- The functor to all spaces over a diagram given by a family of spaces is continuous and
cocontinuous when étale maps lift to the family without changing the index. -/
theorem isContinuous_isCocontinuous_chartFunctor (s : A ⥤ AlgSpace.{u}) (R : A ⥤ Cᵒᵖ)
    (τ : s ⟶ R ⋙ X) (JA : GrothendieckTopology A)
    (hA : IsLiftedTopology s etaleSpaceCoverings.{u} JA)
    (hl : ∀ (a : A) ⦃V : AlgSpace.{u}⦄ (t : V ⟶ s.obj a), IsEtaleSpaceHom t →
      ∃ (a' : A) (φ : a' ⟶ a), IsCartesianLiftOf s φ t ∧ IsIso (R.map φ)) :
    (chartFunctor s R τ).IsContinuous JA (SimplicialSpaceEtaleSite.topology X ⊤) ∧
      (chartFunctor s R τ).IsCocontinuous JA (SimplicialSpaceEtaleSite.topology X ⊤) := by
  have := etaleSpaceHom_respectsIso.{u}
  have := etaleSpaceHom_isStableUnderBaseChange.{u}
  refine isContinuous_isCocontinuous_of_lifts (chartFunctor s R τ)
    (SimplicialSpaceEtaleSite.source (X := X) (P := ⊤)) etaleSpaceCoverings.{u}
    (fun ⦃A B : AlgSpace.{u}⦄ (t : A ⟶ B) => IsEtaleSpaceHom t) JA _ ?_ ?_ ?_
    (isLiftedTopology_source X ⊤ fun _ _ _ _ _ _ _ => trivial) ?_
  · intro Y Z W f g _
    obtain ⟨Q, p, q, h, -⟩ := exists_isPullback_algSpace f g
    exact h.hasPullback
  · intro V S hS V' t ht
    exact ((mem_etaleSpaceCoverings_iff S).1 hS).1 t ht
  · rw [chartFunctor_comp_source]
    exact hA
  · intro a V t ht
    obtain ⟨a', φ, hφ, hR⟩ := hl a t ht
    obtain ⟨-, e, he⟩ := (isCartesianLiftOf_iff _ _ _).1 hφ
    refine ⟨a', φ, hφ, ?_⟩
    exact ((isCartesianLiftOf_iff _ _ _).1 (isCartesianLiftOf_source (P := ⊤)
      ((chartFunctor s R τ).map φ) hR t e he)).1

/-- The charts with a given property, among all spaces over the diagram. -/
abbrev chartInclusion (X : Cᵒᵖ ⥤ AlgSpace.{u}) (P : MorphismProperty AlgSpace.{u}) :
    SimplicialSpaceEtaleSite X P ⥤ SimplicialSpaceEtaleSite X ⊤ :=
  ObjectProperty.ιOfLE fun _ _ => trivial

/-- The inclusion of the charts with a given property is continuous and cocontinuous when the
property absorbs étale maps. -/
theorem isContinuous_isCocontinuous_chartInclusion (X : Cᵒᵖ ⥤ AlgSpace.{u})
    (P : MorphismProperty AlgSpace.{u})
    (hP : ∀ ⦃V U W : AlgSpace.{u}⦄ (t : V ⟶ U) (q : U ⟶ W), IsEtaleSpaceHom t → P q → P (t ≫ q)) :
    (chartInclusion X P).IsContinuous
        (SimplicialSpaceEtaleSite.topology X P) (SimplicialSpaceEtaleSite.topology X ⊤) ∧
      (chartInclusion X P).IsCocontinuous
        (SimplicialSpaceEtaleSite.topology X P) (SimplicialSpaceEtaleSite.topology X ⊤) := by
  refine isContinuous_isCocontinuous_chartFunctor SimplicialSpaceEtaleSite.source
    (chartIndex X P) (chartStructure X P) _ (isLiftedTopology_source X P hP) ?_
  intro a V t ht
  obtain ⟨a', φ, h₁, h₂⟩ := exists_isCartesianLiftOf_source hP a t ht
  exact ⟨a', φ, h₂, h₁⟩

instance isContinuous_chartInclusion_etale (X : Cᵒᵖ ⥤ AlgSpace.{u}) :
    (chartInclusion X @IsEtaleSpaceHom).IsContinuous
      (SimplicialSpaceEtaleSite.topology X) (SimplicialSpaceEtaleSite.topology X ⊤) :=
  (isContinuous_isCocontinuous_chartInclusion X _ fun _ _ _ => isEtaleSpaceHom_comp).1

end HodgeAtoms.Stack

namespace HodgeAtoms.Stack

open Stacks.Cohomology.SheafOfSets Stacks.Sites.Elements

universe u v

variable {C : Type} [SmallCategory C] {X : Cᵒᵖ ⥤ AlgSpace.{u}}

/-- A family of spaces over a diagram indexed by the elements of a sheaf of sets on a site of
charts, whose underlying space is the one of the chart and whose index depends only on the index of
the chart, gives a continuous and cocontinuous functor. -/
theorem isContinuous_isCocontinuous_elementsChartFunctor
    {C' : Type v} [Category.{w} C'] {X' : C'ᵒᵖ ⥤ AlgSpace.{u}}
    (P : MorphismProperty AlgSpace.{u})
    (hP : ∀ ⦃V U W : AlgSpace.{u}⦄ (t : V ⟶ U) (q : U ⟶ W), IsEtaleSpaceHom t → P q → P (t ≫ q))
    (L : Sheaf (SimplicialSpaceEtaleSite.topology X P) (Type (u + 1)))
    (R : Cᵒᵖ ⥤ C'ᵒᵖ)
    (τ : CostructuredArrow.proj (yoneda (C := SimplicialSpaceEtaleSite X P)) L.obj ⋙
        SimplicialSpaceEtaleSite.source ⟶
      (CostructuredArrow.proj (yoneda (C := SimplicialSpaceEtaleSite X P)) L.obj ⋙
        chartIndex X P ⋙ R) ⋙ X') :
    (chartFunctor _ _ τ).IsContinuous (localizedTopology (SimplicialSpaceEtaleSite.topology X P) L)
        (SimplicialSpaceEtaleSite.topology X' ⊤) ∧
      (chartFunctor _ _ τ).IsCocontinuous
        (localizedTopology (SimplicialSpaceEtaleSite.topology X P) L)
        (SimplicialSpaceEtaleSite.topology X' ⊤) := by
  refine isContinuous_isCocontinuous_chartFunctor _ _ τ _
    (isLiftedTopology_elements _ _ _ (isLiftedTopology_source X P hP) L) ?_
  intro x V t ht
  obtain ⟨a', φ, h₁, h₂⟩ := exists_isCartesianLiftOf_source hP x.left t ht
  refine ⟨_, _, exists_isCartesianLiftOf_elements SimplicialSpaceEtaleSite.source L.obj x t φ h₂, ?_⟩
  have : IsIso φ.hom.right := h₁
  exact inferInstanceAs (IsIso (R.map φ.hom.right))

end HodgeAtoms.Stack
