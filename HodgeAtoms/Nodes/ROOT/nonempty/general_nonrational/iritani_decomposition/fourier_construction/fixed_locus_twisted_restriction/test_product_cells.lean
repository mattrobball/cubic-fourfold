module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cartesian_cell
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.def.qrr_flow.grr.node_section
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
open Bicategory

local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- A test stack with maps to two bases and to their product has a square: its product with
itself maps to the product of the bases, the diagonal recovers the given map, and the two
cells of the diagonal are the ones that paste to the given cells on each projection. -/
theorem bigJFixed_test_product_cells {Q : StackInGroupoids.{0}}
    {A B D : StackOver (Spec (CommRingCat.of ℂ))} (hQ : IsDeligneMumford Q)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
    (p : St Q ⟶ St A.X) (q : St Q ⟶ St B.X) (k : St Q ⟶ St D.X)
    (e : 𝟙 (St Q) ≫ p ≅ k ≫ (u.left : St D.X ⟶ St A.X))
    (f : 𝟙 (St Q) ≫ q ≅ k ≫ (v.left : St D.X ⟶ St B.X)) :
    ∃ W : StackOver (Spec (CommRingCat.of ℂ)), IsDeligneMumford W.X ∧
      ∃ (x y : St W.X ⟶ St Q) (m : StackOver.Hom W D) (δ : St Q ⟶ St W.X),
        IsTwoCartesian x y (p ≫ A.toBase) (q ≫ B.toBase) ∧
        ∃ (a : x ≫ p ≅ (m.left : St W.X ⟶ St D.X) ≫ (u.left : St D.X ⟶ St A.X))
          (b : y ≫ q ≅ (m.left : St W.X ⟶ St D.X) ≫ (v.left : St D.X ⟶ St B.X))
          (c : δ ≫ (m.left : St W.X ⟶ St D.X) ≅ k ≫ 𝟙 (St D.X)),
          (∃ (θ : δ ≫ x ≅ 𝟙 (St Q) ≫ 𝟙 (St Q))
            (β : 𝟙 (St D.X) ≫ (u.left : St D.X ⟶ St A.X) ≅ (u.left : St D.X ⟶ St A.X) ≫ 𝟙 (St A.X)),
            whiskerRightIso θ p ≪≫ (α_ (𝟙 (St Q)) (𝟙 (St Q)) p ≪≫
                whiskerLeftIso (𝟙 (St Q)) (λ_ p ≪≫ (ρ_ p).symm) ≪≫
                (α_ (𝟙 (St Q)) p (𝟙 (St A.X))).symm ≪≫ whiskerRightIso e (𝟙 (St A.X)) ≪≫
                α_ k (u.left : St D.X ⟶ St A.X) (𝟙 (St A.X))) =
              (α_ δ x p ≪≫ whiskerLeftIso δ a ≪≫
                (α_ δ (m.left : St W.X ⟶ St D.X) (u.left : St D.X ⟶ St A.X)).symm ≪≫
                whiskerRightIso c (u.left : St D.X ⟶ St A.X) ≪≫
                α_ k (𝟙 (St D.X)) (u.left : St D.X ⟶ St A.X)) ≪≫ whiskerLeftIso k β) ∧
          (∃ (θ : δ ≫ y ≅ 𝟙 (St Q) ≫ 𝟙 (St Q))
            (β : 𝟙 (St D.X) ≫ (v.left : St D.X ⟶ St B.X) ≅ (v.left : St D.X ⟶ St B.X) ≫ 𝟙 (St B.X)),
            whiskerRightIso θ q ≪≫ (α_ (𝟙 (St Q)) (𝟙 (St Q)) q ≪≫
                whiskerLeftIso (𝟙 (St Q)) (λ_ q ≪≫ (ρ_ q).symm) ≪≫
                (α_ (𝟙 (St Q)) q (𝟙 (St B.X))).symm ≪≫ whiskerRightIso f (𝟙 (St B.X)) ≪≫
                α_ k (v.left : St D.X ⟶ St B.X) (𝟙 (St B.X))) =
              (α_ δ y q ≪≫ whiskerLeftIso δ b ≪≫
                (α_ δ (m.left : St W.X ⟶ St D.X) (v.left : St D.X ⟶ St B.X)).symm ≪≫
                whiskerRightIso c (v.left : St D.X ⟶ St B.X) ≪≫
                α_ k (𝟙 (St D.X)) (v.left : St D.X ⟶ St B.X)) ≪≫ whiskerLeftIso k β) := by
  let S := Spec (CommRingCat.of ℂ)
  let P₁ : St Q ⟶ St (schemeStack S) := p ≫ A.toBase
  let P₂ : St Q ⟶ St (schemeStack S) := q ≫ B.toBase
  let WX : StackInGroupoids.{0} := twoFibreProductStack P₁ P₂
  let x : St WX ⟶ St Q := TauCeti.Stack.twoFiberProduct.fst.{1, 0} P₁ P₂
  let y : St WX ⟶ St Q := TauCeti.Stack.twoFiberProduct.snd.{1, 0} P₁ P₂
  have hW : IsDeligneMumford WX :=
    dmStackFibreProduct_isDeligneMumford P₁ P₂ hQ (schemeStack_isDeligneMumford S) hQ
  have xy : IsTwoCartesian x y P₁ P₂ := stackTwoFibreProductCartesianCell_isTwoCartesian P₁ P₂
  let W : StackOver S := StackOver.mk WX (x ≫ P₁)
  obtain ⟨z, ⟨ex⟩, ⟨ey⟩⟩ := isTwoCartesian_lift_over_stack (V := WX) uv (x ≫ p) (y ≫ q)
    (α_ x p A.toBase ≪≫ TauCeti.Stack.twoFiberProduct.iso P₁ P₂ ≪≫ (α_ y q B.toBase).symm)
  have hu : (u.left : St D.X ⟶ St A.X) ≫ A.toBase = D.toBase := Over.w u
  have hv : (v.left : St D.X ⟶ St B.X) ≫ B.toBase = D.toBase := Over.w v
  have hz : z ≫ D.toBase = W.toBase := by
    rw [← hu]
    exact hom_schemeStack_eq_of_iso (X := WX)
      ((α_ z u.left A.toBase).symm ≪≫ whiskerRightIso ex _ ≪≫ α_ x p A.toBase)
  let m : StackOver.Hom W D := Over.homMk (show StackInGroupoids.Hom W.X D.X from z) hz
  have hP : P₁ ≅ P₂ :=
    whiskerRightIso ((λ_ p).symm ≪≫ e) A.toBase ≪≫ α_ k u.left A.toBase ≪≫
      whiskerLeftIso k (eqToIso (hu.trans hv.symm)) ≪≫
      (α_ k v.left B.toBase).symm ≪≫ whiskerRightIso (f.symm ≪≫ λ_ q) B.toBase
  let cell : 𝟙 (St Q) ≫ P₁ ≅ 𝟙 (St Q) ≫ P₂ := λ_ P₁ ≪≫ hP ≪≫ (λ_ P₂).symm
  let δ : St Q ⟶ St WX := TauCeti.Stack.twoFiberProduct.lift.{1, 0} P₁ P₂ (𝟙 _) (𝟙 _) cell
  let θx : δ ≫ x ≅ 𝟙 (St Q) ≫ 𝟙 (St Q) :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{1, 0} P₁ P₂ (𝟙 _) (𝟙 _) cell ≪≫ (λ_ _).symm
  let θy : δ ≫ y ≅ 𝟙 (St Q) ≫ 𝟙 (St Q) :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{1, 0} P₁ P₂ (𝟙 _) (𝟙 _) cell ≪≫ (λ_ _).symm
  let a : x ≫ p ≅ (m.left : St W.X ⟶ St D.X) ≫ (u.left : St D.X ⟶ St A.X) := ex.symm
  let b : y ≫ q ≅ (m.left : St W.X ⟶ St D.X) ≫ (v.left : St D.X ⟶ St B.X) := ey.symm
  let βx : 𝟙 (St D.X) ≫ (u.left : St D.X ⟶ St A.X) ≅ (u.left : St D.X ⟶ St A.X) ≫ 𝟙 (St A.X) :=
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (u.left : St D.X ⟶ St A.X) ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (u.left : St D.X ⟶ St A.X)).symm
  let βy : 𝟙 (St D.X) ≫ (v.left : St D.X ⟶ St B.X) ≅ (v.left : St D.X ⟶ St B.X) ≫ 𝟙 (St B.X) :=
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (v.left : St D.X ⟶ St B.X) ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (v.left : St D.X ⟶ St B.X)).symm
  let Cx : (δ ≫ (m.left : St W.X ⟶ St D.X)) ≫ (u.left : St D.X ⟶ St A.X) ≅
      (k ≫ 𝟙 (St D.X)) ≫ (u.left : St D.X ⟶ St A.X) :=
    α_ δ (m.left : St W.X ⟶ St D.X) (u.left : St D.X ⟶ St A.X) ≪≫ (whiskerLeftIso δ a).symm ≪≫
      (α_ δ x p).symm ≪≫ whiskerRightIso θx p ≪≫ (α_ (𝟙 (St Q)) (𝟙 (St Q)) p ≪≫
        whiskerLeftIso (𝟙 (St Q)) (λ_ p ≪≫ (ρ_ p).symm) ≪≫
        (α_ (𝟙 (St Q)) p (𝟙 (St A.X))).symm ≪≫ whiskerRightIso e (𝟙 (St A.X)) ≪≫
        α_ k (u.left : St D.X ⟶ St A.X) (𝟙 (St A.X))) ≪≫ (whiskerLeftIso k βx).symm ≪≫
      (α_ k (𝟙 (St D.X)) (u.left : St D.X ⟶ St A.X)).symm
  let Cy : (δ ≫ (m.left : St W.X ⟶ St D.X)) ≫ (v.left : St D.X ⟶ St B.X) ≅
      (k ≫ 𝟙 (St D.X)) ≫ (v.left : St D.X ⟶ St B.X) :=
    α_ δ (m.left : St W.X ⟶ St D.X) (v.left : St D.X ⟶ St B.X) ≪≫ (whiskerLeftIso δ b).symm ≪≫
      (α_ δ y q).symm ≪≫ whiskerRightIso θy q ≪≫ (α_ (𝟙 (St Q)) (𝟙 (St Q)) q ≪≫
        whiskerLeftIso (𝟙 (St Q)) (λ_ q ≪≫ (ρ_ q).symm) ≪≫
        (α_ (𝟙 (St Q)) q (𝟙 (St B.X))).symm ≪≫ whiskerRightIso f (𝟙 (St B.X)) ≪≫
        α_ k (v.left : St D.X ⟶ St B.X) (𝟙 (St B.X))) ≪≫ (whiskerLeftIso k βy).symm ≪≫
      (α_ k (𝟙 (St D.X)) (v.left : St D.X ⟶ St B.X)).symm
  obtain ⟨c, hcx, hcy⟩ := bigJFixed_cartesian_cell u v uv
    (δ ≫ (m.left : St W.X ⟶ St D.X)) (k ≫ 𝟙 (St D.X)) Cx Cy
  refine ⟨W, hW, x, y, m, δ, xy, a, b, c, ⟨θx, βx, ?_⟩, ⟨θy, βy, ?_⟩⟩
  · rw [hcx]
    simp only [Cx, Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.self_symm_id_assoc,
      Iso.symm_self_id, Iso.trans_refl]
  · rw [hcy]
    simp only [Cy, Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.self_symm_id_assoc,
      Iso.symm_self_id, Iso.trans_refl]

end HodgeAtoms.Stack
