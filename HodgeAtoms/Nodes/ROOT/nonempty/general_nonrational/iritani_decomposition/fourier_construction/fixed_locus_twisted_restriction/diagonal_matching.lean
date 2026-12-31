module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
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

/-- Cutting down the product over a discrete base by the diagonal gives the
ordered matching stack, compatibly with every projection. -/
theorem bigJFixed_diagonal_matching
    {A : Over (AlgSpace.ofScheme.obj S)} {Z T D : StackOver S}
    {n : ℕ} (B : Fin n → StackOver S)
    (a : Fin n → Hom C (StackOver.ofAlgSpace A))
    (b : ∀ i, Hom (B i) (StackOver.ofAlgSpace A))
    (u : Hom (StackOver.ofAlgSpace A) Z)
    (i : Hom D T)
    (hz : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, IsDiscrete (fib(Z,V)))
    (ht : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, IsDiscrete (fib(T,V)))
    (hd : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, IsDiscrete (fib(D,V)))
    (inj : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, Function.Injective (pt(i,V).obj)) :
    let X := bigJFixedOrderedMatching B (fun j => cmp (a j) u) (fun j => cmp (b j) u)
    let M := bigJFixedOrderedMatching B a b
    ∀ (p : Hom X.1 T),
      (∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : fib(X.1,V)),
        pt(p,V).obj x ∈ Set.range (pt(i,V).obj) ↔
          ∀ j, pt(a j,V).obj (pt(X.2.1,V).obj x) =
            pt(b j,V).obj (pt(X.2.2 j,V).obj x)) →
      let W := StackOver.twoFibreProduct p i
      let π := StackOver.twoFibreProductFst p i
      ∃ L : Hom W M.1, TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := W.X) (Y := M.1.X) L.left ∧
        ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ,
          pt(L,V) ⋙ pt(M.2.1,V) = pt(π,V) ⋙ pt(X.2.1,V) ∧
          ∀ j, pt(L,V) ⋙ pt(M.2.2 j,V) = pt(π,V) ⋙ pt(X.2.2 j,V) := by
  intro X M p matchEval W π
  refine bigJFixed_matching_equivalence B a b (cmp π X.2.1) (fun j => cmp π (X.2.2 j)) ?_ ?_ ?_
  · intro V x
    let : IsDiscrete (T.toOver.left.toSchPseudofunctor.obj V) := ht V
    exact (matchEval V x.fst).mp ⟨x.snd, (IsDiscrete.eq_of_hom x.iso.hom).symm⟩
  · intro V y z h
    obtain ⟨_, obj, _⟩ := bigJFixed_node_product B (fun j => cmp (a j) u)
      (fun j => cmp (b j) u) hz V
    obtain ⟨x, ⟨hx, hy⟩, _⟩ := obj y z (fun j => congrArg (pt(u,V).obj) (h j))
    obtain ⟨w, hw⟩ := (matchEval V x).mpr (fun j => by rw [hx, hy j]; exact h j)
    exact ⟨⟨x, w, eqToIso hw.symm⟩, ⟨eqToIso hx⟩, fun j => ⟨eqToIso (hy j)⟩⟩
  · intro V x y
    let : IsDiscrete (T.toOver.left.toSchPseudofunctor.obj V) := ht V
    obtain ⟨_, _, bij⟩ := bigJFixed_node_product B (fun j => cmp (a j) u)
      (fun j => cmp (b j) u) hz V
    have hf : Function.Bijective (fun f : x ⟶ y => f.fst) := by
      constructor
      · intro f g h
        have he : f.snd = g.snd := (hd V).subsingleton _ _ |>.elim _ _
        change f.fst = g.fst at h
        cases f; cases g; cases h; cases he; rfl
      · intro f
        have h : x.snd = y.snd := inj V (IsDiscrete.eq_of_hom
          (x.iso.inv ≫ pt(p,V).map f ≫ y.iso.hom))
        exact ⟨⟨f, eqToHom h, (ht V).subsingleton _ _ |>.elim _ _⟩, rfl⟩
    exact (bij x.fst y.fst).comp hf

end HodgeAtoms
