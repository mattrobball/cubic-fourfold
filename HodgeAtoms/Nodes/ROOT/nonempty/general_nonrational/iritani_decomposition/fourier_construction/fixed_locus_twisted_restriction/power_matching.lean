module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_incidence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_product_fibres
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_matching
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section
open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open CategoryTheory.Limits
local notation "S" => Spec (CommRingCat.of ℂ)

variable {C : StackOver S}
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "Hom" => StackOver.Hom
set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
set_option quotPrecheck false in
local notation "fib(" A "," V ")" => (StackOver.X A).toSchPseudofunctor.obj V
open TauCeti.AlgebraicGeometry.Spaces Opposite
open scoped Bicategory


/-- One diagonal for the product of any positive number of arms. Its
matching equivalence is over the centre and each arm, and its test
recovers all branch evaluations over every test scheme. -/
theorem bigJFixed_power_matching (F : Over S) {m : ℕ}
    (B : Fin (m+1) → StackOver S) (a : Fin (m+1) → Hom C (schemeOverStack F))
    (b : ∀ j, Hom (B j) (schemeOverStack F)) :
    let R := bigJFixedOrderedMatching (C := B (Fin.last m)) (F := baseStackL S)
      (fun j : Fin m => B j.castSucc) (fun _ => toBaseHomL (B (Fin.last m)))
      (fun j => toBaseHomL (B j.castSucc))
    let proj : ∀ j, Hom R.1 (B j) :=
      Fin.lastCases (motive := fun j => Hom R.1 (B j)) R.2.1 R.2.2
    let r := toBaseHomL R.1
    let v := toBaseHomL C
    let P := StackOver.twoFibreProduct r v
    let x := StackOver.twoFibreProductFst r v
    let y := StackOver.twoFibreProductSnd r v
    let M := bigJFixedOrderedMatching B a b
    let Y := schemePower F (m+1)
    let T := Over.mk (pullback.fst Y.hom Y.hom ≫ Y.hom)
    ∀ i : Hom (schemeOverStack Y) (schemeOverStack T),
      i.left = schemeStackMap (pullback.diagonal Y.hom) →
    ∃ (c : Hom C (schemeOverStack Y)) (β : Hom R.1 (schemeOverStack Y))
      (p : Hom P (schemeOverStack T)),
      (∀ V z k, (pt(c,V).obj z).down.as ≫ WidePullback.π (fun _ : Fin (m+1) => F.hom) k =
        (pt(a k,V).obj z).down.as) ∧
      (∀ V z k, (pt(β,V).obj z).down.as ≫ WidePullback.π (fun _ : Fin (m+1) => F.hom) k =
        (pt(b k,V).obj (pt(proj k,V).obj z)).down.as) ∧
      (∀ V z, (pt(p,V).obj z).down.as ≫ pullback.fst Y.hom Y.hom =
        (pt(β,V).obj (pt(x,V).obj z)).down.as) ∧
      (∀ V z, (pt(p,V).obj z).down.as ≫ pullback.snd Y.hom Y.hom =
        (pt(c,V).obj (pt(y,V).obj z)).down.as) ∧
      let W := StackOver.twoFibreProduct p i
      let π := StackOver.twoFibreProductFst p i
      ∃ L : Hom W M.1, TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := W.X) (Y := M.1.X) L.left ∧
        (∀ V : LocallyDiscrete Scheme.{0}ᵒᵖ,
          pt(L,V) ⋙ pt(M.2.1,V) = pt(π,V) ⋙ pt(y,V) ∧
          ∀ j, pt(L,V) ⋙ pt(M.2.2 j,V) = pt(π,V) ⋙ pt(x,V) ⋙ pt(proj j,V)) ∧
        Nonempty (@Iso (W.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory (L.left.vcomp M.2.1.left)
          (π.left.vcomp y.left)) ∧
        ∀ k, Nonempty (@Iso (W.X.toSchPseudofunctor ⟶ (B k).X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory (L.left.vcomp (M.2.2 k).left)
          (π.left.vcomp (x.left.vcomp (proj k).left))) := by
  intro R proj r v P x y M Y T i hi
  obtain ⟨c,hc⟩ := bigJFixed_power_map F C (m+1) a
  obtain ⟨β,hβ⟩ := bigJFixed_power_map F R.1 (m+1) (fun j => cmp (proj j) (b j))
  obtain ⟨hinj,p,hp₁,hp₂,matchTest⟩ := bigJFixed_power_incidence F (P := P)
    (fun j => cmp y (a j)) (fun j => cmp x (cmp (proj j) (b j))) (cmp y c) (cmp x β)
    (fun V z => hc V (pt(y,V).obj z)) (fun V z => hβ V (pt(x,V).obj z)) i hi
  refine ⟨c,β,p,hc,hβ,hp₁,hp₂,?_⟩
  have disc (D : Over S) (V : LocallyDiscrete Scheme.{0}ᵒᵖ) :
      IsDiscrete (fib(schemeOverStack D,V)) := by
    change IsDiscrete ((schemeOverStack D).toOver.left.toSchPseudofunctor.obj V)
    unfold schemeOverStack
    rw [StackOver.ofAlgSpace_toOver_left]
    exact Pseudofunctor.isDiscrete_ofPresheaf_obj.{1} (yoneda.obj D.left) V
  obtain ⟨glue,arrows⟩ := bigJFixed_arm_product_fibres B a b
  exact bigJFixed_product_matching_cells (A := (Over.post AlgSpace.ofScheme).obj F)
    B a b r proj v i (fun V => Pseudofunctor.isDiscrete_ofPresheaf_obj.{1} (yoneda.obj S) V)
    (disc T) (disc Y) hinj glue arrows p matchTest

end HodgeAtoms
