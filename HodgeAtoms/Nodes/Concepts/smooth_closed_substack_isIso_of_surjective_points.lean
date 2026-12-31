module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import Mathlib.AlgebraicGeometry.Properties
import HodgeAtoms.Nodes.Concepts.smooth_closed_substack_isIso_of_surjective_points.isIso_of_forall
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

public section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed substack of a smooth stack over a reduced base whose induced map on point spaces is
surjective has an isomorphism as its inclusion morphism. -/
@[blueprint "smooth_closed_substack_isIso_of_surjective_points"]
theorem smooth_closedSubstack_isIso_of_surjective_pointsMap
    {S : Scheme.{u}} [IsReduced S] {V : StackOver S}
    (hSmooth : IsSmoothOver V)
    (C : ClosedSubstack V.X)
    (hSurj : Function.Surjective C.pointsMap) :
    IsIso (ClosedSubstack.inclusionOver V C).left := by
  -- Step 1: Extract a smooth atlas `A : h_U ⟶ V` with `U` smooth over `S`, hence reduced.
  obtain ⟨A, hSmoothU⟩ := hSmooth
  have : Smooth (V.str ((A.map.app (.mk (op A.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := hSmoothU
  have : IsReduced A.U :=
    AlgebraicGeometry.Scheme.Hom.isReduced_of_smooth
      (V.str ((A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))
  -- Step 2: Every object of `h_U` over every scheme maps into `C`.
  have hAtlas : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (t : (schemeStack A.U).toSchPseudofunctor.obj T),
      C.objects.prop T ((A.map.app T).toFunctor.obj t) := by
    refine ClosedSubstack.map_mem_of_isReduced_of_fieldPoints A.map C ?_
    intro T hT g
    let y := (A.map.app ⟨op T⟩).toFunctor.obj g
    obtain ⟨c, hc⟩ := hSurj (Quot.mk _ ⟨T, hT, y⟩)
    refine Quot.inductionOn c (fun b hb => ?_) hc
    let aPt : StackFieldPoint V.X.toSchPseudofunctor := ⟨T, hT, y⟩
    let bPt : StackFieldPoint V.X.toSchPseudofunctor := ⟨b.S, b.isSpecOfField, b.x.obj⟩
    exact ClosedSubstack.mem_of_points_eq C aPt bPt hb.symm b.x.property
  -- Step 3: Every object of `V` over every scheme lies in `C`, by fppf descent along `A.map`.
  have hAll : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : V.X.toSchPseudofunctor.obj T),
      C.objects.prop T w := by
    intro T w
    rcases T with ⟨⟨T₀⟩⟩
    let t : (schemeStack T₀).toSchPseudofunctor.StrongTrans V.X.toSchPseudofunctor :=
      pointTrans V.X.toSchPseudofunctor T₀ w
    obtain ⟨R₁, π₁, hπ₁⟩ := A.isSmooth.2.2 T₀ t
    obtain ⟨R₂, π₂, hπ₂⟩ := A.isSurjective.2.2 T₀ t
    obtain ⟨e, he⟩ := space_representation_iso_over_base R₁ R₂
    let g₁ : π₁.U ⟶ T₀ := yoneda.preimage (π₁.a ≫ R₁.toBase)
    let g₂ : π₂.U ⟶ T₀ := yoneda.preimage (π₂.a ≫ R₂.toBase)
    have hg₁_map : yoneda.map g₁ = π₁.a ≫ R₁.toBase := yoneda.map_preimage _
    have hg₂_map : yoneda.map g₂ = π₂.a ≫ R₂.toBase := yoneda.map_preimage _
    have : Smooth g₁ := hπ₁
    have : Surjective g₂ := hπ₂
    have : Surjective g₁ := by
      let τ : yoneda.obj π₂.U ⟶ R₁.space := π₂.a ≫ e.inv
      let hr := π₁.isEtaleAtlas.relativelyRepresentable
      let q₁ : hr.pullback τ ⟶ π₁.U := hr.fst' τ
      let q₂ : hr.pullback τ ⟶ π₂.U := hr.snd τ
      have : Surjective q₂ := π₁.isEtaleAtlas.surjective_snd τ
      have hcomp : q₁ ≫ g₁ = q₂ ≫ g₂ := by
        apply yoneda.map_injective
        rw [Functor.map_comp, Functor.map_comp, hg₁_map, hg₂_map,
          ← Category.assoc, (hr.isPullback' τ).w]
        have he_inv : e.inv ≫ R₁.toBase = R₂.toBase := by
          rw [← he, Iso.inv_hom_id_assoc]
        simp only [q₂, τ, Category.assoc, he_inv]
      have hq₂g₂ : Surjective (q₂ ≫ g₂) := inferInstance
      rw [← hcomp] at hq₂g₂
      refine ⟨Function.Surjective.of_comp (f := g₁.base) (g := q₁.base) ?_⟩
      simpa [Scheme.Hom.comp_base] using hq₂g₂.surj
    have hS : Sieve.generate (Presieve.singleton g₁) ∈ Scheme.fppfTopology T₀ :=
      Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage g₁)
    let P : V.X.toSchPseudofunctor.ObjectProperty := C.objects
    have : P.IsClosedUnderIsomorphisms := C.isClosedUnderIsomorphisms
    have : P.IsClosedUnderMapObj := C.isClosedUnderMapObj
    have := V.X.isStack
    have hloc := (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
      (fun U => V.X.isGroupoid U.unop) P).mp C.isStack
    have h_at_U : P.prop ⟨op π₁.U⟩
        ((V.X.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj w) := by
      let y : R₁.space.obj (op π₁.U) := (π₁.a.app (op π₁.U)) (𝟙 π₁.U)
      let z := (R₁.equiv (op π₁.U)).obj
        (show ULift.{u + 1} (Discrete (R₁.space.obj (op π₁.U))) from ⟨⟨y⟩⟩)
      have hpt : pt (yoneda.obj T₀) z.snd = g₁ := by
        have h1 : pt (yoneda.obj T₀) z.snd = (R₁.toBase.app (op π₁.U)) y := rfl
        have h2 : (R₁.toBase.app (op π₁.U)) y = ((π₁.a ≫ R₁.toBase).app (op π₁.U)) (𝟙 π₁.U) := rfl
        rw [h1, h2, ← hg₁_map]
        exact Category.id_comp g₁
      have e₁ : (A.map.app ⟨op π₁.U⟩).toFunctor.obj z.fst ≅
          (V.X.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj w :=
        z.iso ≪≫ eqToIso (congrArg
          (fun k : (π₁.U ⟶ T₀) => (V.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj w) hpt)
      have := C.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op π₁.U⟩
      exact (P.prop ⟨op π₁.U⟩).prop_of_iso e₁ (hAtlas ⟨op π₁.U⟩ z.fst)
    refine hloc w (Sieve.generate (Presieve.singleton g₁)) hS ?_
    intro T' k hk
    rcases hk with ⟨Z, l, m, hm, rfl⟩
    cases hm
    have := C.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T'⟩
    have hpull : P.prop ⟨op T'⟩ ((V.X.toSchPseudofunctor.map l.op.toLoc).toFunctor.obj
        ((V.X.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj w)) :=
      P.map_obj h_at_U l.op.toLoc
    exact (P.prop ⟨op T'⟩).prop_of_iso
      ((Cat.Hom.toNatIso (V.X.toSchPseudofunctor.mapComp g₁.op.toLoc l.op.toLoc)).app _).symm hpull
  exact ClosedSubstack.isIso_inclusionOver_left_of_forall V C hAll

end HodgeAtoms.Stack
