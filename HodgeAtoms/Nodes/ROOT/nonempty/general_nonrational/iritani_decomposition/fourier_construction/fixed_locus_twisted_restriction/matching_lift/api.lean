module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import all HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells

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
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces Opposite
open scoped Bicategory

/-- Ordered cutting functors with matching evaluations assemble over the
base into a morphism inducing the prescribed functors in every fibre
and carrying coherent projection isomorphisms. -/
theorem bigJFixed_matching_lift_cells {X : StackOver S}
    {A : Over (AlgSpace.ofScheme.obj S)} {n : ℕ} (B : Fin n → StackOver S)
    (a : Fin n → Hom C (StackOver.ofAlgSpace A))
    (b : ∀ i, Hom (B i) (StackOver.ofAlgSpace A)) (f : Hom X C) (g : ∀ i, Hom X (B i))
    (h : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : fib(X,V)) i,
      pt(a i,V).obj (pt(f,V).obj x) = pt(b i,V).obj (pt(g i,V).obj x)) :
    let D := bigJFixedOrderedMatching B a b
    ∃ L : Hom X D.1, (∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ,
      pt(L,V) ⋙ pt(D.2.1,V) = pt(f,V) ∧ ∀ i, pt(L,V) ⋙ pt(D.2.2 i,V) = pt(g i,V)) ∧
      Nonempty (@Iso (X.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (L.left.vcomp D.2.1.left) f.left) ∧
      ∀ i, Nonempty (@Iso (X.X.toSchPseudofunctor ⟶ (B i).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (L.left.vcomp (D.2.2 i).left) (g i).left) := by
  induction n with
  | zero => exact ⟨f, fun V => ⟨rfl, fun i => Fin.elim0 i⟩,
      ⟨Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f.left⟩, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro D
    let T := bigJFixedOrderedMatching (fun i : Fin n => B i.succ)
      (fun i => a i.succ) (fun i => b i.succ)
    obtain ⟨l,hl,⟨lc⟩,lb⟩ := ih (fun i => B i.succ) (fun i => a i.succ) (fun i => b i.succ)
      (fun i => g i.succ) (fun V x i => h V x i.succ)
    let e : Hom T.1 (StackOver.ofAlgSpace A) := cmp T.2.1 (a 0)
    have eq : (cmp l e).left = (cmp (g 0) (b 0)).left := by
      have key {Y : StackOver S} (z : Y.toOver.left = ofAlgSpace A.left)
          (r s : Hom X Y) (hr : ∀ V x, pt(r,V).obj x = pt(s,V).obj x) : r.left = s.left := by
        have aux {W : TauCeti.AlgebraicGeometry.StackInGroupoids.{u}} (hw : W = ofAlgSpace A.left)
            (r s : X.X.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
            (hh : ∀ V x, (r.app V).toFunctor.obj x = (s.app V).toFunctor.obj x) : r = s := by
          subst W
          apply strongTrans_eq_of_pt
          intro U x
          rw [hh]
        exact aux z r.left s.left hr
      apply key (StackOver.ofAlgSpace_toOver_left A)
      intro V x
      change pt(a 0,V).obj ((pt(l,V) ⋙ pt(T.2.1,V)).obj x) = _
      exact (congrArg (pt(a 0,V).obj) (Functor.congr_obj (hl V).1 x)).trans (h V x 0)
    let L := StackOver.twoFibreProductLiftWithCells e (b 0) l (g 0) (eqToIso eq)
    let p := StackOver.twoFibreProductFst e (b 0)
    refine ⟨L.1, fun V => ⟨(hl V).1, ?_⟩, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact (hl V).2 j
    · exact ⟨(Bicategory.associator (B := SchPseudofunctor.{u}) L.1.left p.left T.2.1.left).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) L.2.1 T.2.1.left ≪≫ lc⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨L.2.2⟩
      | succ j =>
        exact ⟨(Bicategory.associator (B := SchPseudofunctor.{u}) L.1.left p.left (T.2.2 j).left).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) L.2.1 (T.2.2 j).left ≪≫ (lb j).some⟩

/-- Ordered cutting functors with matching evaluations assemble over the
base into a morphism inducing the prescribed functors in every fibre. -/
theorem bigJFixed_matching_lift {X : StackOver S}
    {A : Over (AlgSpace.ofScheme.obj S)} {n : ℕ} (B : Fin n → StackOver S)
    (a : Fin n → Hom C (StackOver.ofAlgSpace A))
    (b : ∀ i, Hom (B i) (StackOver.ofAlgSpace A)) (f : Hom X C) (g : ∀ i, Hom X (B i))
    (h : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : fib(X,V)) i,
      pt(a i,V).obj (pt(f,V).obj x) = pt(b i,V).obj (pt(g i,V).obj x)) :
    let D := bigJFixedOrderedMatching B a b
    ∃ L : Hom X D.1, ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ,
      pt(L,V) ⋙ pt(D.2.1,V) = pt(f,V) ∧ ∀ i, pt(L,V) ⋙ pt(D.2.2 i,V) = pt(g i,V) := by
  obtain ⟨L,hL,-⟩ := bigJFixed_matching_lift_cells B a b f g h
  exact ⟨L,hL⟩
end HodgeAtoms
