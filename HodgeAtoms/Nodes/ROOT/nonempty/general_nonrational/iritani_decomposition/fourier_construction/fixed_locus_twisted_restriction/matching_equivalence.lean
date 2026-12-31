module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_lift.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section
open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

variable {S : Scheme.{u}} {C F : StackOver S}
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "Hom" => StackOver.Hom
set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
set_option quotPrecheck false in
local notation "fib(" A "," V ")" => (StackOver.X A).toSchPseudofunctor.obj V
open TauCeti.AlgebraicGeometry.Spaces Opposite
open scoped Bicategory

/-- Gluing up to isomorphism and unique assembly of arrows suffice for
an equivalence of the ordered cut stack with the matching tower with global projection cells. -/
theorem bigJFixed_matching_equivalence_cells {X : StackOver S}
    {A : Over (AlgSpace.ofScheme.obj S)} {n : ℕ} (B : Fin n → StackOver S)
    (a : Fin n → Hom C (StackOver.ofAlgSpace A))
    (b : ∀ i, Hom (B i) (StackOver.ofAlgSpace A)) (f : Hom X C) (g : ∀ i, Hom X (B i))
    (h : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : fib(X,V)) i,
      pt(a i,V).obj (pt(f,V).obj x) = pt(b i,V).obj (pt(g i,V).obj x))
    (glue : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : fib(C,V)) (z : ∀ i, fib(B i,V)),
      (∀ i, pt(a i,V).obj y = pt(b i,V).obj (z i)) →
      ∃ x, Nonempty (pt(f,V).obj x ≅ y) ∧ ∀ i, Nonempty (pt(g i,V).obj x ≅ z i))
    (arrows : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x y : fib(X,V)),
      Function.Bijective fun t : x ⟶ y => (pt(f,V).map t, fun i => pt(g i,V).map t)) :
    let D := bigJFixedOrderedMatching B a b
    ∃ L : Hom X D.1, TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := X.X) (Y := D.1.X) L.left ∧
      (∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ,
        pt(L,V) ⋙ pt(D.2.1,V) = pt(f,V) ∧ ∀ i, pt(L,V) ⋙ pt(D.2.2 i,V) = pt(g i,V)) ∧
      Nonempty (@Iso (X.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (L.left.vcomp D.2.1.left) f.left) ∧
      ∀ i, Nonempty (@Iso (X.X.toSchPseudofunctor ⟶ (B i).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (L.left.vcomp (D.2.2 i).left) (g i).left) := by
  intro D
  obtain ⟨L,hL,hc,hb⟩ := bigJFixed_matching_lift_cells B a b f g h
  refine ⟨L, ?_, hL, hc, hb⟩
  apply (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff (X := X.X) (Y := D.1.X) L.left).mpr
  intro U
  let V : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op U⟩
  have disc (W : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      IsDiscrete ((StackOver.ofAlgSpace A).toOver.left.toSchPseudofunctor.obj W) := by
    rw [StackOver.ofAlgSpace_toOver_left]
    exact Pseudofunctor.isDiscrete_ofPresheaf_obj.{u+1} A.left.obj W
  obtain ⟨matchEval, -, bij⟩ := bigJFixed_node_product B a b disc V
  let P := pt(D.2.1,V)
  let Q := fun i => pt(D.2.2 i,V)
  let l := pt(L,V)
  have hb (x y : fib(X,V)) : Function.Bijective (l.map (X := x) (Y := y)) := by
    have key := arrows V x y
    have eg : (fun i => pt(g i,V)) = fun i => l ⋙ Q i := funext fun i => ((hL V).2 i).symm
    have aux : ∀ (f' : fib(X,V) ⥤ fib(C,V)) (g' : ∀ i, fib(X,V) ⥤ fib(B i,V)),
        f' = l ⋙ P → g' = (fun i => l ⋙ Q i) →
        Function.Bijective (fun t : x ⟶ y => (f'.map t, fun i => (g' i).map t)) →
        Function.Bijective (l.map (X := x) (Y := y)) := by
      rintro _ _ rfl rfl H
      exact (Function.Bijective.of_comp_iff' (bij (l.obj x) (l.obj y)) l.map).mp H
    exact aux _ _ (hL V).1.symm eg key
  refine { faithful := ⟨fun {x y} => (hb x y).1⟩, full := ⟨fun {x y} => (hb x y).2⟩,
           essSurj := ⟨fun y => ?_⟩ }
  obtain ⟨x, hp, hq⟩ := glue V (P.obj y) (fun i => (Q i).obj y) (matchEval y)
  have ip : Nonempty (P.obj (l.obj x) ≅ P.obj y) := by
    rw [← Functor.comp_obj, (hL V).1]
    exact hp
  have iq (i) : Nonempty ((Q i).obj (l.obj x) ≅ (Q i).obj y) := by
    rw [← Functor.comp_obj, (hL V).2 i]
    exact hq i
  obtain ⟨t, -⟩ := (bij (l.obj x) y).2 (ip.some.hom, fun i => (iq i).some.hom)
  let : IsGroupoid (fib(D.1,V)) := D.1.X.isGroupoid U
  exact ⟨x, ⟨asIso t⟩⟩

/-- Gluing up to isomorphism and unique assembly of arrows suffice for
an equivalence of the ordered cut stack with the matching tower. -/
theorem bigJFixed_matching_equivalence {X : StackOver S}
    {A : Over (AlgSpace.ofScheme.obj S)} {n : ℕ} (B : Fin n → StackOver S)
    (a : Fin n → Hom C (StackOver.ofAlgSpace A))
    (b : ∀ i, Hom (B i) (StackOver.ofAlgSpace A)) (f : Hom X C) (g : ∀ i, Hom X (B i))
    (h : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : fib(X,V)) i,
      pt(a i,V).obj (pt(f,V).obj x) = pt(b i,V).obj (pt(g i,V).obj x))
    (glue : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : fib(C,V)) (z : ∀ i, fib(B i,V)),
      (∀ i, pt(a i,V).obj y = pt(b i,V).obj (z i)) →
      ∃ x, Nonempty (pt(f,V).obj x ≅ y) ∧ ∀ i, Nonempty (pt(g i,V).obj x ≅ z i))
    (arrows : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x y : fib(X,V)),
      Function.Bijective fun t : x ⟶ y => (pt(f,V).map t, fun i => pt(g i,V).map t)) :
    let D := bigJFixedOrderedMatching B a b
    ∃ L : Hom X D.1, TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := X.X) (Y := D.1.X) L.left ∧
      ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ,
        pt(L,V) ⋙ pt(D.2.1,V) = pt(f,V) ∧ ∀ i, pt(L,V) ⋙ pt(D.2.2 i,V) = pt(g i,V) := by
  obtain ⟨L,he,hL,-⟩ := bigJFixed_matching_equivalence_cells B a b f g h glue arrows
  exact ⟨L,he,hL⟩
end HodgeAtoms
