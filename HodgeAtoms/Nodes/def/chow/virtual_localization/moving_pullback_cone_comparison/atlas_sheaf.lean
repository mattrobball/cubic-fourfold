module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import StacksFrontier.AlgebraicGeometry.Stacks.Sheaves.StackificationModulesAnyUniverse
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u v w

/-- A presheaf on atlas objects with all target arrows is a sheaf as soon as its
restriction to atlas arrows is. Both kinds of arrows factor through the same
Cartesian lifts of scheme maps. -/
theorem isSheaf_inducedAtlas_of_restriction {F Q : StackInGroupoids.{u}}
    (t : StackInGroupoids.Hom F Q) {A : Type v} [Category.{w} A]
    (N : (InducedCategory _ (Pseudofunctor.CoGrothendieck.map t).obj)ᵒᵖ ⥤ A)
    (hN : Presheaf.IsSheaf ((Pseudofunctor.CoGrothendieck.forget F.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology)
      ((Stacks.CategoryTheory.Functor.toInducedCategory
        (Pseudofunctor.CoGrothendieck.map t)).op ⋙ N)) :
    Presheaf.IsSheaf ((inducedFunctor (Pseudofunctor.CoGrothendieck.map t).obj).inducedTopology
      ((Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology)) N := by
  let T := Pseudofunctor.CoGrothendieck.map t
  let I := inducedFunctor T.obj
  let L := Stacks.CategoryTheory.Functor.toInducedCategory T
  let B := Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor
  let K := B.restrictedTopology Scheme.fppfTopology
  have : ∀ S : Scheme.{u}, IsGroupoid (Q.toSchPseudofunctor.obj ⟨op S⟩) := Q.isGroupoid
  have : B.IsContinuous K Scheme.fppfTopology :=
    cotangentForget_isContinuous_restricted Q.toSchPseudofunctor _
  intro E X S hS
  let x : F.toSchPseudofunctor.CoGrothendieck := X
  let R : Sieve x := S.functorPullback L
  have lift {Y : InducedCategory _ T.obj} (f : Y ⟶ X) (hf : S f) :
      ∃ (z : F.toSchPseudofunctor.CoGrothendieck) (g : z ⟶ x),
        R g ∧ (∃ d : (T.obj Y).base ⟶ z.base, f.hom.base = d ≫ g.base) ∧ ∃ b : Y ⟶ L.obj z, b ≫ L.map g = f := by
    let z : F.toSchPseudofunctor.CoGrothendieck :=
      ⟨(T.obj Y).base, (F.toSchPseudofunctor.map f.hom.base.op.toLoc).toFunctor.obj x.fiber⟩
    let g : z ⟶ x := ⟨f.hom.base, 𝟙 _⟩
    obtain ⟨a, _, ha⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid
      (T.map g) f.hom (𝟙 _) (Category.id_comp _)
    obtain ⟨b, _, hb⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid
      f.hom (T.map g) (𝟙 _) (Category.id_comp _)
    refine ⟨z, g, ?_, ⟨𝟙 _, (Category.id_comp _).symm⟩, InducedCategory.homMk b, I.map_injective hb⟩
    change S (L.map g)
    have eq : (InducedCategory.homMk a : L.obj z ⟶ Y) ≫ f = L.map g :=
      I.map_injective ha
    rw [← eq]
    exact S.downward_closed hf _
  have hr : R ∈ (Pseudofunctor.CoGrothendieck.forget F.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology x := by
    have h := (CoverPreserving.of_isContinuous B K Scheme.fppfTopology).cover_preserve
      ((CoverPreserving.of_isContinuous I (I.inducedTopology K) K).cover_preserve hS)
    rw [← Sieve.functorPushforward_comp] at h
    apply Functor.mem_restrictedTopology_of_functorPushforward_mem
    refine Scheme.fppfTopology.superset_covering ?_ h
    rintro U k ⟨Y, f, a, hf, rfl⟩
    obtain ⟨z, g, hg, ⟨d, he⟩, -⟩ := lift f hf
    refine ⟨z, g, a ≫ d, hg, ?_⟩
    change a ≫ f.hom.base = (a ≫ d) ≫ g.base
    exact (congrArg (fun k : (T.obj Y).base ⟶ x.base => a ≫ k) he).trans
      (Category.assoc a d g.base).symm
  let P := N ⋙ coyoneda.obj (op E)
  intro s hs
  obtain ⟨m, hm, hu⟩ := hN E R hr (s.functorPullback L) (hs.functorPullback L)
  refine ⟨m, ?_, fun n hn => hu n (fun _ g hg => hn (L.map g) hg)⟩
  intro Y f hf
  obtain ⟨z, g, hg, _, b, rfl⟩ := lift f hf
  have hmg : P.map (L.map g).op m = s (L.map g) hg := hm g hg
  change P.map (b ≫ L.map g).op m = _
  rw [op_comp, Functor.map_comp_apply, hmg]
  exact (Presieve.FamilyOfElements.comp_of_compatible S hs hg b).symm

end HodgeAtoms.Stack
