module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.closed_substack_of_scheme
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.mono_lift
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `p : D ⟶ h_A` be a morphism of stacks over `B` and `z` a section of `A ⟶ B` which is a closed
immersion. The objects of `D` whose image in `A` factors through `z` form a closed substack, and this
substack is the base change of `z` along `p`. -/
theorem exists_zero_substack {A B : Scheme.{u}} (r : A ⟶ B) (z : B ⟶ A) (hz : z ≫ r = 𝟙 B)
    [AlgebraicGeometry.IsClosedImmersion z] (D : StackOver B)
    (p : StackInGroupoids.Hom D.X (schemeStack A)) (hp : p.vcomp (schemeStackMap r) = D.toBase) :
    ∃ G : ClosedSubstack D.X,
      IsTwoCartesian (G.toStackOver D).toBase (G.inclusionOver D).left (schemeStackMap z) p ∧
      ∀ (S : Scheme.{u}) (x : (G.toStackOver D).X.toSchPseudofunctor.obj ⟨op S⟩),
        ∃ g : S ⟶ B, g ≫ z = ((p.app ⟨op S⟩).toFunctor.obj
          (((G.inclusionOver D).left.app ⟨op S⟩).toFunctor.obj x)).down.as := by
  obtain ⟨W, hW⟩ := closedSubstack_of_isClosedImmersion z
  let G : ClosedSubstack D.X := W.inverseImage p
  have hG : ∀ (S : Scheme.{u}) (x : D.X.toSchPseudofunctor.obj ⟨op S⟩),
      G.objects.prop ⟨op S⟩ x ↔ ∃ g : S ⟶ B, g ≫ z = ((p.app ⟨op S⟩).toFunctor.obj x).down.as :=
    fun S x => (ClosedSubstack.mem_inverseImage_iff W p ⟨op S⟩ x).trans (hW S _)
  have hx : ∀ (S : Scheme.{u}) (x : (G.toStackOver D).X.toSchPseudofunctor.obj ⟨op S⟩),
      ∃ g : S ⟶ B, g ≫ z = ((p.app ⟨op S⟩).toFunctor.obj
        (((G.inclusionOver D).left.app ⟨op S⟩).toFunctor.obj x)).down.as :=
    fun S x => (hG S _).1 (show (G.objects.prop ⟨op S⟩).FullSubcategory from x).property
  have hb : ∀ (S : Scheme.{u}) (x : D.X.toSchPseudofunctor.obj ⟨op S⟩) (g : S ⟶ B),
      g ≫ z = ((p.app ⟨op S⟩).toFunctor.obj x).down.as →
        ((D.toBase.app ⟨op S⟩).toFunctor.obj x).down.as ≫ z =
          ((p.app ⟨op S⟩).toFunctor.obj x).down.as := by
    intro S x g hg
    have e : ((p.app ⟨op S⟩).toFunctor.obj x).down.as ≫ r =
        ((D.toBase.app ⟨op S⟩).toFunctor.obj x).down.as :=
      congrArg (fun m : StackInGroupoids.Hom D.X (schemeStack B) =>
        ((m.app ⟨op S⟩).toFunctor.obj x).down.as) hp
    rw [← e, ← hg, Category.assoc, Category.assoc, ← Category.assoc z r z, hz, Category.id_comp]
  refine ⟨G, isTwoCartesian_of_mono_fibre z p (G.inclusionOver D).left
    (isClosedImmersion_fibrewise_fullyFaithful _ G.isClosedImmersion) _
    (strongTrans_eq_of_pt (P := yoneda.obj A) fun S x => ?_) fun S x g hg => ?_, hx⟩
  · obtain ⟨g, hg⟩ := hx S x
    exact hb S (((G.inclusionOver D).left.app ⟨op S⟩).toFunctor.obj x) g hg
  · exact ⟨(⟨x, (hG S x).2 ⟨g, hg⟩⟩ : (G.objects.prop ⟨op S⟩).FullSubcategory), ⟨Iso.refl _⟩⟩

/-- If a morphism `p : D ⟶ h_A` is given on an atlas `a : h_P ⟶ D` by `m : P ⟶ A`, then a lift
`s : E ⟶ P` of the restriction to `E` of an object `x` of `D` has the image prescribed by `p(x)`. -/
theorem comp_eq_of_atlas_lift {A P S E : Scheme.{u}} {D : StackInGroupoids.{u}}
    (a : StackInGroupoids.Hom (schemeStack P) D) (p : StackInGroupoids.Hom D (schemeStack A))
    (m : P ⟶ A) (h : a.vcomp p = schemeStackMap m) (x : D.toSchPseudofunctor.obj ⟨op S⟩)
    (e : E ⟶ S) (s : E ⟶ P)
    (ε : (a.app ⟨op E⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅ (D.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) :
    s ≫ m = e ≫ ((p.app ⟨op S⟩).toFunctor.obj x).down.as := by
  have h₁ : s ≫ m = ((p.app ⟨op E⟩).toFunctor.obj
      ((a.app ⟨op E⟩).toFunctor.obj ⟨⟨s⟩⟩)).down.as :=
    congrArg (fun k : StackInGroupoids.Hom (schemeStack P) (schemeStack A) =>
      ((k.app ⟨op E⟩).toFunctor.obj ⟨⟨s⟩⟩).down.as) h.symm
  have h₂ := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj A)
    ((p.app ⟨op E⟩).toFunctor.map ε.hom)
  have h₃ := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj A)
    ((p.naturality e.op.toLoc).hom.toNatTrans.app x)
  exact h₁.trans (h₂.trans h₃)

end HodgeAtoms.Stack
