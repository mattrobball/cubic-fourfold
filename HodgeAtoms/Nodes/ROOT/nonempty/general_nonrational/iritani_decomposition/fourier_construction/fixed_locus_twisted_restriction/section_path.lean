module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.universal_curve_relabel.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
set_option quotPrecheck false
local notation "sp(" x ")" => (familyOf x).space.left
local notation "F(" f ")" => (familyHom f).left.hom
local notation "E(" σ "," x ")" => eqToHom (congrArg (fun O => O.left.obj)
  (familyOf_markedCurveStackReindex_space σ x))

/-- Transport a section identity around a commuting diagram of marked
families when the last two families are relabelled. -/
theorem bigJFixed_section_path {n : ℕ} (σ : Equiv.Perm (Fin n)) {T : Scheme.{0}}
    {A B C D I J K L M N : Family n T}
    (s : AlgSpace.ofScheme.obj T ⟶ sp(A)) (s' : AlgSpace.ofScheme.obj T ⟶ sp(I))
    (v : AlgSpace.ofScheme.obj T ⟶ sp(M))
    (f : A ⟶ B) (g : B ⟶ C) (k : C ⟶ D)
    (a : D ⟶ fib[markedCurveStackReindex n σ,⟨op T⟩].obj L)
    (c : A ⟶ I) (p : I ⟶ J) (d : J ⟶ K)
    (b : K ⟶ fib[markedCurveStackReindex n σ,⟨op T⟩].obj N)
    (h : M ⟶ N) (l : N ⟶ L)
    (hf : f ≫ g ≫ k ≫ a = c ≫ p ≫ d ≫ b ≫ fib[markedCurveStackReindex n σ,⟨op T⟩].map l)
    (hs : s.hom ≫ F(c) = s'.hom)
    (hp : s'.hom ≫ F(p) ≫ F(d) ≫ F(b) ≫ E(σ,N) = v.hom ≫ F(h)) :
    (s.hom ≫ F(f) ≫ F(g)) ≫ F(k) ≫ F(a) ≫ E(σ,L) =
      v.hom ≫ F(h) ≫ F(l) := by
  have ht := congrArg (fun u => F(u)) hf
  simp only [familyHom_comp_left_hom_aux] at ht
  have path {𝒞 : Type _} [Category.{_} 𝒞] {O A B C D I J K L M N L' N' : 𝒞}
      (s : O ⟶ A) (s' : O ⟶ I) (v : O ⟶ M)
      (f : A ⟶ B) (g : B ⟶ C) (k : C ⟶ D) (a : D ⟶ L')
      (c : A ⟶ I) (p : I ⟶ J) (d : J ⟶ K) (b : K ⟶ N')
      (h : M ⟶ N) (l : N ⟶ L) (r : N' ⟶ L') (i : N' = N) (j : L' = L)
      (ht : f ≫ g ≫ k ≫ a = c ≫ p ≫ d ≫ b ≫ r)
      (hr : r = eqToHom i ≫ l ≫ eqToHom j.symm)
      (hs : s ≫ c = s') (hp : s' ≫ p ≫ d ≫ b ≫ eqToHom i = v ≫ h) :
      (s ≫ f ≫ g) ≫ k ≫ a ≫ eqToHom j = v ≫ h ≫ l := by
    subst L' N' s' r
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Category.assoc] at hp ht ⊢
    rw [ht, ← Category.assoc v, ← hp]
    simp only [Category.assoc]
  exact path s.hom s'.hom v.hom F(f) F(g) F(k) F(a) F(c) F(p) F(d) F(b) F(h) F(l) _
    (congrArg (fun O => O.left.obj) (familyOf_markedCurveStackReindex_space σ N))
    (congrArg (fun O => O.left.obj) (familyOf_markedCurveStackReindex_space σ L))
    ht (familyHom_markedCurveStackReindex_map n σ T l) hs hp

end HodgeAtoms.Stack
