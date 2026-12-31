module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A coordinate presents a stack over M as a base change of a scheme over S
if every compatible value occurs and arrows lift uniquely at equal values. -/
theorem isTwoCartesian_of_coordinate {P M : StackInGroupoids.{u}} {X S : Scheme.{u}}
    (q : X ⟶ S) (s : StackInGroupoids.Hom M (schemeStack S))
    (π : StackInGroupoids.Hom P M) (r : StackInGroupoids.Hom P (schemeStack X))
    (comm : r.vcomp (HodgeAtoms.schemeStackMap q) = π.vcomp s)
    (arrows : ∀ (T : Scheme.{u}) (x y : P.toSchPseudofunctor.obj ⟨op T⟩),
      ((r.app ⟨op T⟩).toFunctor.obj x).down.as = ((r.app ⟨op T⟩).toFunctor.obj y).down.as →
      ∀ f : (π.app ⟨op T⟩).toFunctor.obj x ⟶ (π.app ⟨op T⟩).toFunctor.obj y,
        ∃! g : x ⟶ y, (π.app ⟨op T⟩).toFunctor.map g = f)
    (points : ∀ (T : Scheme.{u}) (x : M.toSchPseudofunctor.obj ⟨op T⟩) (g : T ⟶ X),
      g ≫ q = ((s.app ⟨op T⟩).toFunctor.obj x).down.as →
      ∃ y : P.toSchPseudofunctor.obj ⟨op T⟩, ((r.app ⟨op T⟩).toFunctor.obj y).down.as = g ∧
        Nonempty ((π.app ⟨op T⟩).toFunctor.obj y ≅ x)) :
    IsTwoCartesian r π (HodgeAtoms.schemeStackMap q) s := by
  let r' : P.toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor := r
  let π' : P.toSchPseudofunctor ⟶ M.toSchPseudofunctor := π
  let q' : (schemeStack X).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap q
  let s' : M.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor := s
  let c : r' ≫ q' ≅ π' ≫ s' := eqToIso comm
  refine ⟨{
    isGroupoidValued_source := fun T => (schemeStack X).isGroupoid T
    isGroupoidValued_target := fun T => (schemeStack S).isGroupoid T
    isGroupoidValued_base := fun T => M.isGroupoid T
    apex := P.toSchPseudofunctor
    fst := r'
    snd := π'
    comm := c
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  have sub : ∀ (Y : Scheme.{u}) (x y : (schemeStack Y).toSchPseudofunctor.obj ⟨b⟩),
      Subsingleton (x ⟶ y) := fun Y x y =>
    ⟨fun f g => Discrete.hom_eq (X := x.down) (Y := y.down)⟩
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro x y f g e
    have ef : (π.app ⟨b⟩).toFunctor.map f = (π.app ⟨b⟩).toFunctor.map g :=
      congrArg (fun k => CategoricalPullback.Hom.snd k) e
    exact (arrows b.unop x y (Pseudofunctor.ofPresheaf.eq_of_hom
      ((r.app ⟨b⟩).toFunctor.map f)) _).unique ef rfl
  · intro x y f
    obtain ⟨g,hg,-⟩ := arrows b.unop x y (Pseudofunctor.ofPresheaf.eq_of_hom f.fst) f.snd
    exact ⟨g, CategoricalPullback.hom_ext (@Subsingleton.elim _ (sub X _ _) _ _) hg⟩
  · rintro ⟨⟨⟨g⟩⟩,x,k⟩
    obtain ⟨y,hy,⟨e⟩⟩ := points b.unop x g (Pseudofunctor.ofPresheaf.eq_of_hom k.hom)
    have he : (r.app ⟨b⟩).toFunctor.obj y = ⟨⟨g⟩⟩ := by rw [← hy] <;> rfl
    exact ⟨y, ⟨CategoricalPullback.mkIso (eqToIso he) e
      (@Subsingleton.elim _ (sub S _ _) _ _)⟩⟩

end HodgeAtoms.Stack
