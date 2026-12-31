module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import all HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells

import TauCeti.CategoryTheory.Sites.Descent.Discrete
public noncomputable section
open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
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

/-- Cutting a product by the diagonal gives the ordered fibre product with
the tail first. Both projection cells retain the original factor maps. -/
theorem bigJFixed_binary_projection
    {A : Over (AlgSpace.ofScheme.obj S)} {X B Z T D : StackOver S}
    (a : Hom B (StackOver.ofAlgSpace A)) (b : Hom X (StackOver.ofAlgSpace A))
    (u : Hom (StackOver.ofAlgSpace A) Z) (i : Hom D T)
    (hz : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, IsDiscrete (fib(Z,V)))
    (ht : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, IsDiscrete (fib(T,V)))
    (hd : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, IsDiscrete (fib(D,V)))
    (inj : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, Function.Injective (pt(i,V).obj)) :
    let P := StackOver.twoFibreProduct (cmp b u) (cmp a u)
    let x := StackOver.twoFibreProductFst (cmp b u) (cmp a u)
    let y := StackOver.twoFibreProductSnd (cmp b u) (cmp a u)
    ∀ (test : Hom P T),
      (∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : fib(P,V)),
        pt(test,V).obj z ∈ Set.range (pt(i,V).obj) ↔
          pt(a,V).obj (pt(y,V).obj z) = pt(b,V).obj (pt(x,V).obj z)) →
      let Q := StackOver.twoFibreProduct test i
      let π := StackOver.twoFibreProductFst test i
      let M := StackOver.twoFibreProduct a b
      ∃ L : Hom Q M, L.left.IsFiberwiseEquiv ∧
        Nonempty ((L.left ≫ (StackOver.twoFibreProductFst a b).left :
          Q.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ π.left ≫ y.left) ∧
        Nonempty ((L.left ≫ (StackOver.twoFibreProductSnd a b).left :
          Q.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ π.left ≫ x.left) := by
  intro P x y test matchEval Q π M
  let f : Hom Q B := cmp π y
  let g : Hom Q X := cmp π x
  have eq : (cmp f a).left = (cmp g b).left := by
    have aux {W : TauCeti.AlgebraicGeometry.StackInGroupoids.{u}} (hw : W = ofAlgSpace A.left)
        (r s : Q.X.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        (hh : ∀ V z, (r.app V).toFunctor.obj z = (s.app V).toFunctor.obj z) : r = s := by
      subst W
      apply strongTrans_eq_of_pt
      intro U z
      rw [hh]
    apply aux (StackOver.ofAlgSpace_toOver_left A)
    intro V z
    let : IsDiscrete (T.toOver.left.toSchPseudofunctor.obj V) := ht V
    exact (matchEval V z.fst).mp ⟨z.snd, (IsDiscrete.eq_of_hom z.iso.hom).symm⟩
  let L := StackOver.twoFibreProductLiftWithCells a b f g (eqToIso eq)
  refine ⟨L.1, ?_, ⟨L.2.1⟩, ⟨L.2.2⟩⟩
  apply (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff
    (X := Q.X) (Y := M.X) L.1.left).mpr
  intro U
  let V : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op U⟩
  let : IsDiscrete (T.toOver.left.toSchPseudofunctor.obj V) := ht V
  have disc : IsDiscrete ((StackOver.ofAlgSpace A).toOver.left.toSchPseudofunctor.obj V) := by
    rw [StackOver.ofAlgSpace_toOver_left]
    exact Pseudofunctor.isDiscrete_ofPresheaf_obj.{u+1} A.left.obj V
  let l := pt(L.1,V)
  refine { faithful := ⟨fun {z w} r s h => ?_⟩, full := ⟨fun {z w} r => ?_⟩,
           essSurj := ⟨fun z => ?_⟩ }
  · change l.map r = l.map s at h
    have h₁ : r.fst.snd = s.fst.snd := congrArg (fun t : l.obj z ⟶ l.obj w => t.fst) h
    have h₂ : r.fst.fst = s.fst.fst := congrArg (fun t : l.obj z ⟶ l.obj w => t.snd) h
    have h₃ : r.snd = s.snd := (hd V).subsingleton _ _ |>.elim _ _
    rcases r with ⟨⟨_,_,_⟩,_,_⟩
    rcases s with ⟨⟨_,_,_⟩,_,_⟩
    cases h₁; cases h₂; cases h₃; rfl
  · change l.obj z ⟶ l.obj w at r
    let t : z.fst ⟶ w.fst := ⟨r.snd, r.fst, (hz V).subsingleton _ _ |>.elim _ _⟩
    have h : z.snd = w.snd := inj V (IsDiscrete.eq_of_hom
      (z.iso.inv ≫ pt(test,V).map t ≫ w.iso.hom))
    exact ⟨⟨t, eqToHom h, (ht V).subsingleton _ _ |>.elim _ _⟩, rfl⟩
  · change fib(M,V) at z
    have h := IsDiscrete.eq_of_hom z.iso.hom
    let t : fib(P,V) := ⟨z.snd, z.fst, eqToIso (congrArg (pt(u,V).obj) h.symm)⟩
    obtain ⟨w, hw⟩ := (matchEval V t).mpr h
    let o : fib(Q,V) := ⟨t, w, eqToIso hw.symm⟩
    let j : l.obj o ⟶ z := ⟨𝟙 _, 𝟙 _, disc.subsingleton _ _ |>.elim _ _⟩
    have aux {C : Type (u+1)} [Category.{u} C] [IsGroupoid C] {a b : C} (k : a ⟶ b) :
        Nonempty (a ≅ b) := ⟨asIso k⟩
    exact ⟨o, @aux (fib(M,V)) _ (M.X.isGroupoid U) (l.obj o) z j⟩

end HodgeAtoms.Stack
