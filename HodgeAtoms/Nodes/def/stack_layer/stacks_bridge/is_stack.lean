module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import StacksFrontier.CategoryTheory.Sites.Descent.IsStack.Defs
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import StacksFrontier.CategoryTheory.FiberedCategory.CoGrothendieckPullbackPseudofunctor
import StacksFrontier.CategoryTheory.Sites.Stack.Functoriality.PushforwardStackCovering
import StacksFrontier.CategoryTheory.Sites.Localization.StackOfCompForget
import StacksFrontier.CategoryTheory.Sites.Stack.Transport
import StacksFrontier.CategoryTheory.FiberedCategory.EquivalenceOfFullyFaithful
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Precoverage
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Continuous
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Subcanonical
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.FibreProducts

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

section

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S)

/-- The projection of `ToBigFppfObj B S hS 𝒳` to the underlying category of the big site. -/
private noncomputable def projForget : ToBigFppfObj B S hS 𝒳 ⥤ B.Schemes where
  obj a := a.base.left
  map f := f.base.left
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem toBigFppfProj_comp_forget :
    toBigFppfProj B S hS 𝒳 ⋙ Over.forget (B.obj hS) = projForget B S hS 𝒳 :=
  CategoryTheory.Functor.ext (fun a => by rw [Functor.comp_obj, toBigFppfProj_obj]; rfl)
    (fun {a b} f => by
      rw [Functor.comp_map, toBigFppfProj_map]
      simp [projForget])

/-- The comparison functor to the strict pullback of the Grothendieck construction of `𝒳`
along the inclusion of the big site into all schemes. -/
private noncomputable def toStrictPullback :
    ToBigFppfObj B S hS 𝒳 ⥤
      Stacks.CategoryTheory.StrictPullback B.inclusion
        (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor) where
  obj a := ⟨a.base.left, ⟨a.base.left.obj, a.fiber⟩, rfl⟩
  map f := ⟨f.base.left, ⟨f.base.left.hom, f.fiber⟩, by
    change f.base.left.hom = 𝟙 _ ≫ f.base.left.hom ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]⟩
  map_id a := Stacks.CategoryTheory.StrictPullback.Hom.ext rfl
    (Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
      ((toBigFppfObj_id_fiber B S hS a).trans (Category.comp_id _).symm))
  map_comp f g := Stacks.CategoryTheory.StrictPullback.Hom.ext rfl
    (Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
      ((toBigFppfObj_comp_fiber B S hS f g).trans (Category.comp_id _).symm))

/-- The structure map of a stack over `S` is constant along morphisms in a fibre. -/
private theorem str_eq_of_hom {T : Scheme.{u}}
    {x y : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))} (φ : x ⟶ y) : 𝒳.str x = 𝒳.str y :=
  hom_eq (yoneda.obj S) ((𝒳.toBase.app (.mk (op T))).toFunctor.map φ)

/-- `toStrictPullback` is fully faithful. -/
private noncomputable def toStrictPullbackFullyFaithful :
    (toStrictPullback B S hS 𝒳).FullyFaithful where
  preimage {a b} g :=
    have hb : g.fib.base = g.base.hom := by
      have h := g.over
      change g.fib.base = 𝟙 _ ≫ g.base.hom ≫ 𝟙 _ at h
      simpa using h
    { base := Over.homMk g.base (by
          ext1
          change g.base.hom ≫ b.base.hom.hom = a.base.hom.hom
          rw [← a.str_eq, ← b.str_eq]
          have h2 := str_eq_of_hom S 𝒳 g.fib.fiber
          rw [str_pullback] at h2
          exact (h2.trans (congrArg (· ≫ 𝒳.str b.fiber) hb)).symm)
      fiber := g.fib.fiber ≫ eqToHom (congrArg (fun k : a.base.left.obj ⟶ b.base.left.obj =>
        (𝒳.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj b.fiber) hb) }
  map_preimage {a b} g := by
    have hb : g.fib.base = g.base.hom := by
      have h := g.over
      change g.fib.base = 𝟙 _ ≫ g.base.hom ≫ 𝟙 _ at h
      simpa using h
    refine Stacks.CategoryTheory.StrictPullback.Hom.ext rfl ?_
    exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ hb.symm rfl
  preimage_map {a b} f := by
    refine ToBigFppfHom.ext (by ext; rfl) ?_
    rfl

/-- A chosen preimage, up to vertical isomorphism, of an object of the strict pullback. -/
private noncomputable def strictPullbackLift
    (y : Stacks.CategoryTheory.StrictPullback B.inclusion
      (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)) :
    ToBigFppfObj B S hS 𝒳 := by
  obtain ⟨V, ⟨X, x⟩, h⟩ := y
  change X = V.obj at h
  subst h
  exact ⟨⟨Over.mk (ObjectProperty.homMk (𝒳.str x) : V ⟶ B.obj hS), x⟩, rfl⟩

/-- `strictPullbackLift y` is sent to `y` by `toStrictPullback`, up to the identity. -/
private noncomputable def strictPullbackLiftIso
    (y : Stacks.CategoryTheory.StrictPullback B.inclusion
      (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)) :
    (toStrictPullback B S hS 𝒳).obj (strictPullbackLift B S hS 𝒳 y) ≅ y := by
  obtain ⟨V, ⟨X, x⟩, h⟩ := y
  change X = V.obj at h
  subst h
  exact Iso.refl _

private theorem strictPullbackLiftIso_isHomLift
    (y : Stacks.CategoryTheory.StrictPullback B.inclusion
      (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)) :
    (Stacks.CategoryTheory.StrictPullback.structureFunctor B.inclusion
      (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)).IsHomLift
        (𝟙 ((Stacks.CategoryTheory.StrictPullback.structureFunctor B.inclusion
          (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)).obj y))
        (strictPullbackLiftIso B S hS 𝒳 y).hom := by
  obtain ⟨V, ⟨X, x⟩, h⟩ := y
  change X = V.obj at h
  subst h
  exact IsHomLift.id rfl

/-- `ToBigFppfObj B S hS 𝒳`, over the underlying category of the big site, is equivalent to
the strict pullback of the Grothendieck construction of `𝒳` along the inclusion of the site. -/
private noncomputable def equivStrictPullback :
    Stacks.CategoryTheory.BasedCategory.Equivalence
      ({ obj := ToBigFppfObj B S hS 𝒳, p := projForget B S hS 𝒳 } : BasedCategory B.Schemes)
      { obj := Stacks.CategoryTheory.StrictPullback B.inclusion
          (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
        p := Stacks.CategoryTheory.StrictPullback.structureFunctor B.inclusion
          (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor) } :=
  Stacks.CategoryTheory.BasedCategory.Equivalence.ofFullyFaithfulLift
    { toFunctor := toStrictPullback B S hS 𝒳, w := rfl }
    (toStrictPullbackFullyFaithful B S hS 𝒳) (strictPullbackLift B S hS 𝒳)
    (strictPullbackLiftIso B S hS 𝒳) (strictPullbackLiftIso_isHomLift B S hS 𝒳)

/-- The category fibred in groupoids `toCatFiberedInGroupoids B S hS 𝒳` over the big fppf site
of `S` is a stack for its fppf topology (Stacks 026F): the restriction of the fppf stack `𝒳` to
the schemes of the site. -/
@[blueprint "def.stack_layer.stacks_bridge.is_stack"]
theorem isStack_toCatFiberedInGroupoids :
    (Stacks.CategoryTheory.Functor.IsStack (toCatFiberedInGroupoids B S hS 𝒳).val.p) (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) := by
  rw [toCatFiberedInGroupoids_val]
  change (Stacks.CategoryTheory.Functor.IsStack (toBigFppfProj B S hS 𝒳)) (B.topology.over (B.obj hS))
  rw [Stacks.CategoryTheory.Over.isStack_iff_isStack_comp_forget _ (Stacks.AlgebraicGeometry.BigFppfSite.isSheaf_yoneda_obj B (B.obj hS)),
    toBigFppfProj_comp_forget]
  have hP : (Stacks.CategoryTheory.Functor.IsStack (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor))
      Scheme.fppfTopology := by
    have := 𝒳.X.isStack
    exact Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isStack_forget_of_isStack.{u, u + 1, u, u} _
  have h1 := Stacks.CategoryTheory.StrictPullback.isStack_structureFunctor_of_generate_map_mem B.precoverage
    Scheme.fppfTopology B.inclusion (fun V R hR => by
      have h := B.precoverage_le_comap_fppfTopology V hR
      rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff] at h
      exact h) (fun V R hR W f hf T g => inferInstance) _ hP
  exact (Stacks.CategoryTheory.BasedCategory.isStack_iff_of_equivalence (equivStrictPullback B S hS 𝒳)
    B.topology).2 h1

end

end HodgeAtoms.Stack.StacksBridge
