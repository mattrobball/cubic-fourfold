module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The relation groupoid of a presentation represents its self 2-fibre product: a test scheme
maps to the arrow scheme over a pair of maps to the object scheme if and only if the two induced
points of the stack are isomorphic (Stacks Project, Tag 0DUS). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_groupoid_hom_representation"]
theorem wellNighAffine_coarseInduced_etale_groupoidHom_representation
    (W : StackInGroupoids.{u}) (V S : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (Rrep : SpaceRep v v) (ε : yoneda.obj S ≅ Rrep.space) (GA : AffineSchemeGroupoid V S)
    (hs : ε.hom ≫ Rrep.toSource = yoneda.map GA.source)
    (ht : ε.hom ≫ Rrep.toBase = yoneda.map GA.target) :
    ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ V),
      (∃ warr : T ⟶ S, warr ≫ GA.source = u₁ ∧ warr ≫ GA.target = u₂) ↔
      Nonempty
        ((((ofPresheafHom (yoneda.map u₁)).vcomp v).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map u₂)).vcomp v).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 T)))) := by
  intro T u₁ u₂
  have htoSource_pointOf : ∀ c : CategoryTheory.Limits.CategoricalPullback (v.app ⟨op T⟩).toFunctor
        (v.app ⟨op T⟩).toFunctor,
      Rrep.toSource.app (op T) (Rrep.pointOf c) = pt (yoneda.obj V) c.fst := by
    intro c
    rw [Rrep.toSource_app]
    obtain ⟨e⟩ := Rrep.pointOf_eq_iff.mp (Rrep.pointOf_objOf (Rrep.pointOf c))
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e.hom.fst
  have htoBase_pointOf : ∀ c : CategoryTheory.Limits.CategoricalPullback (v.app ⟨op T⟩).toFunctor
        (v.app ⟨op T⟩).toFunctor,
      Rrep.toBase.app (op T) (Rrep.pointOf c) = pt (yoneda.obj V) c.snd := by
    intro c
    rw [Rrep.toBase_app]
    obtain ⟨e⟩ := Rrep.pointOf_eq_iff.mp (Rrep.pointOf_objOf (Rrep.pointOf c))
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e.hom.snd
  let x₁ := ((ofPresheafHom (yoneda.map u₁)).app ⟨op T⟩).toFunctor.obj
    (ULift.up (Discrete.mk (𝟙 T)))
  let x₂ := ((ofPresheafHom (yoneda.map u₂)).app ⟨op T⟩).toFunctor.obj
    (ULift.up (Discrete.mk (𝟙 T)))
  have hx1pt : pt (yoneda.obj V) x₁ = u₁ := by
    show (yoneda.map u₁).app (op T) (𝟙 T) = u₁
    simp
  have hx2pt : pt (yoneda.obj V) x₂ = u₂ := by
    show (yoneda.map u₂).app (op T) (𝟙 T) = u₂
    simp
  constructor
  · rintro ⟨warr, hw1, hw2⟩
    let c := Rrep.objOf (ε.hom.app (op T) warr)
    have hptfst : pt (yoneda.obj V) c.fst = u₁ := by
      have h1 : pt (yoneda.obj V) c.fst = warr ≫ GA.source := by
        change (ε.hom ≫ Rrep.toSource).app (op T) warr = warr ≫ GA.source
        rw [hs]
        rfl
      rw [h1, hw1]
    have hptsnd : pt (yoneda.obj V) c.snd = u₂ := by
      have h1 : pt (yoneda.obj V) c.snd = warr ≫ GA.target := by
        change (ε.hom ≫ Rrep.toBase).app (op T) warr = warr ≫ GA.target
        rw [ht]
        rfl
      rw [h1, hw2]
    have hx1 : x₁ = c.fst := pt_injective (by rw [hx1pt, hptfst])
    have hx2 : x₂ = c.snd := pt_injective (by rw [hx2pt, hptsnd])
    exact ⟨((v.app ⟨op T⟩).toFunctor.mapIso (eqToIso hx1)) ≪≫ c.iso ≪≫
      (((v.app ⟨op T⟩).toFunctor.mapIso (eqToIso hx2)).symm)⟩
  · rintro ⟨β⟩
    let c : CategoryTheory.Limits.CategoricalPullback (v.app ⟨op T⟩).toFunctor (v.app ⟨op T⟩).toFunctor :=
      ⟨x₁, x₂, β⟩
    have hε : ε.hom.app (op T) (ε.inv.app (op T) (Rrep.pointOf c)) = Rrep.pointOf c := by
      have key := ConcreteCategory.congr_hom (congrArg
        (fun α : Rrep.space ⟶ Rrep.space => α.app (op T)) ε.inv_hom_id) (Rrep.pointOf c)
      simpa [NatTrans.comp_app, ConcreteCategory.comp_apply] using key
    refine ⟨ε.inv.app (op T) (Rrep.pointOf c), ?_, ?_⟩
    · calc ε.inv.app (op T) (Rrep.pointOf c) ≫ GA.source
          = Rrep.toSource.app (op T) (Rrep.pointOf c) := by
            show (yoneda.map GA.source).app (op T) (ε.inv.app (op T) (Rrep.pointOf c)) = _
            rw [← hs]
            simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
            rw [hε]
        _ = pt (yoneda.obj V) c.fst := htoSource_pointOf c
        _ = u₁ := hx1pt
    · calc ε.inv.app (op T) (Rrep.pointOf c) ≫ GA.target
          = Rrep.toBase.app (op T) (Rrep.pointOf c) := by
            show (yoneda.map GA.target).app (op T) (ε.inv.app (op T) (Rrep.pointOf c)) = _
            rw [← ht]
            simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
            rw [hε]
        _ = pt (yoneda.obj V) c.snd := htoBase_pointOf c
        _ = u₂ := hx2pt

end HodgeAtoms.Stack
