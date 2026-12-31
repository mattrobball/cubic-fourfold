module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.refinement_isogeny
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}}

/-- A point of the target of a flat surjective homomorphism, locally of finite presentation,
lifts after restriction along an fppf cover. -/
private theorem exists_fppf_lift {G H : Grp (Over S)} (r : G ⟶ H) [Flat r.hom.hom.left]
    [Surjective r.hom.hom.left] [LocallyOfFinitePresentation r.hom.hom.left] {W : Over S}
    (s : W ⟶ H.X) :
    ∃ (W' : Over S) (π : W' ⟶ W),
      Sieve.generate (Presieve.singleton π) ∈ (Scheme.fppfTopology.over S) W ∧
      ∃ k : W' ⟶ G.X, k ≫ r.hom.hom = π ≫ s := by
  let π0 := pullback.fst s.left r.hom.hom.left
  let W' : Over S := Over.mk (π0 ≫ W.hom)
  let π : W' ⟶ W := Over.homMk π0 rfl
  let k : W' ⟶ G.X := Over.homMk (pullback.snd s.left r.hom.hom.left) (by
    change pullback.snd s.left r.hom.hom.left ≫ G.X.hom = π0 ≫ W.hom
    rw [← Over.w r.hom.hom, ← Category.assoc, ← pullback.condition, Category.assoc]
    exact congrArg (π0 ≫ ·) (Over.w s))
  refine ⟨W', π, ?_, k, Over.OverMorphism.ext pullback.condition.symm⟩
  have : Flat π0 := inferInstance
  have : Surjective π0 := inferInstance
  have : LocallyOfFinitePresentation π0 := inferInstance
  have h0 : Sieve.generate (Presieve.singleton π0) ∈ Scheme.fppfTopology W.left :=
    Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage π0)
  rw [GrothendieckTopology.mem_over_iff]
  refine Scheme.fppfTopology.superset_covering ?_ h0
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  exact (Sieve.overEquiv_iff _ _).2 (Sieve.le_generate _ _ _ (Presieve.singleton_self π))

/-- Every local section of the source torus of a reparametrization lifts, on an fppf cover,
along a refinement. -/
@[blueprint "HodgeAtoms.TorusReparametrizations.exists_refine_lift"]
theorem TorusReparametrizations.exists_refine_lift {T : Grp (Over S)}
    {i j : TorusReparametrizations T} (a : i ⟶ j) {W : Over S}
    (s : i.presheaf.obj (op W)) :
    ∃ (W' : Over S) (π : W' ⟶ W),
      Sieve.generate (Presieve.singleton π) ∈ (Scheme.fppfTopology.over S) W ∧
      ∃ k : j.presheaf.obj (op W'),
        ((TorusReparametrizations.refine a).app (op W')).hom k = (i.presheaf.map π.op).hom s := by
  have hri : TauCeti.GroupScheme.IsIsogeny (a.unop.hom.left ≫ i.unop.obj.hom) := by
    have h : a.unop.hom.left ≫ i.unop.obj.hom = j.unop.obj.hom := Over.w a.unop.hom
    rw [h]
    exact j.unop.property.2
  have hr : TauCeti.GroupScheme.IsIsogeny a.unop.hom.left :=
    IsSplitTorusOver.isIsogeny_of_comp j.unop.property.1 i.unop.property.1 a.unop.hom.left
      i.unop.obj.hom i.unop.property.2 hri
  have := hr.flat
  have := hr.surjective
  have := IsSplitTorusOver.locallyOfFinitePresentation i.unop.property.1
  have : LocallyOfFinitePresentation a.unop.hom.left.hom.hom.left := by
    have : LocallyOfFinitePresentation
        (a.unop.hom.left.hom.hom.left ≫ i.unop.obj.left.X.hom) := by
      rw [Over.w]
      exact IsSplitTorusOver.locallyOfFinitePresentation j.unop.property.1
    exact locallyOfFinitePresentation_of_comp a.unop.hom.left.hom.hom.left i.unop.obj.left.X.hom
  obtain ⟨W', π, hπ, k, hk⟩ := exists_fppf_lift a.unop.hom.left
    (show W ⟶ i.unop.obj.left.X from s)
  exact ⟨W', π, hπ, k, hk⟩

end HodgeAtoms
