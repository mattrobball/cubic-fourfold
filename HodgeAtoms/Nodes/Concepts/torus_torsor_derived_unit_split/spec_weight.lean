module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.ComoduleAction
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.HopfAlgebra.Antipode

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti
open scoped TensorProduct MonObj

namespace HodgeAtoms.Stack

universe u

/-- An equivariant morphism of affine schemes with diagonalizable group
action induces a map on functions commuting with every weight projector. -/
theorem weightProj_of_spec_equivariance
    {R Λ A B : Type u} [CommRing R] [CommGroup Λ]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [ComoduleAlgebra R (MonoidAlgebra R Λ) A] [ComoduleAlgebra R (MonoidAlgebra R Λ) B]
    (f : A →ₐ[R] B) :
    let H := MonoidAlgebra R Λ
    let F := AlgebraicGeometry.algSpec (CommRingCat.of R)
    let G := ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))).X
    let X := F.obj (op (CommAlgCat.of R A))
    let Y := F.obj (op (CommAlgCat.of R B))
    let act : ModObj G X := ComoduleAlgebra.specModObj R H A
    let actB : ModObj G Y := ComoduleAlgebra.specModObj R H B
    let u := F.map (CommAlgCat.ofHom f).op
    (∀ (D : Over (Spec (CommRingCat.of R))) (g : D ⟶ G) (x : D ⟶ Y),
      (g • x) ≫ u = g • (x ≫ u)) →
    ∀ (w : Λ) (a : A), f (Comodule.weightProj R Λ A w a) =
      Comodule.weightProj R Λ B w (f a) := by
  intro H F G X Y actX actY u he
  let _ : F.Faithful := AlgebraicGeometry.algSpec.instFaithful (R := CommRingCat.of R)
  let T := B ⊗[R] H
  let x : B →ₐ[R] T := Algebra.TensorProduct.includeLeft
  let j : H →ₐ[R] T := Algebra.TensorProduct.includeRight
  let S := HopfAlgebra.antipodeAlgHom R H
  let g := j.comp S
  have hg : g.comp S = j :=
    AlgHom.ext fun a => congrArg j (TauCeti.HopfAlgebra.antipode_antipode (R := R) a)
  have hx : F.map (CommAlgCat.ofHom x).op ≫ u =
      F.map (CommAlgCat.ofHom (x.comp f)).op := by
    exact (F.map_comp (CommAlgCat.ofHom x).op (CommAlgCat.ofHom f).op).symm
  have h := he _ (F.map (CommAlgCat.ofHom g).op) (F.map (CommAlgCat.ofHom x).op)
  rw [hx] at h
  have h₁ := ComoduleAlgebra.specModObj_smul_map R H B T g x
  have h₂ := ComoduleAlgebra.specModObj_smul_map R H A T g (x.comp f)
  dsimp only at h₁ h₂
  have h₃ := (congrArg (fun p => p ≫ u) h₁.symm).trans (h.trans h₂)
  dsimp only [u] at h₃
  rw [← Functor.map_comp] at h₃
  have h₄ := congrArg (fun m : op (CommAlgCat.of R T) ⟶ op (CommAlgCat.of R A) =>
    m.unop.hom) (F.map_injective h₃)
  have hco : ((Algebra.TensorProduct.lift x (g.comp S) (fun _ _ => Commute.all _ _)).comp
        (ComoduleAlgebra.coactAlgHom R H B)).comp f =
      (Algebra.TensorProduct.lift (x.comp f) (g.comp S) (fun _ _ => Commute.all _ _)).comp
        (ComoduleAlgebra.coactAlgHom R H A) := h₄
  rw [hg] at hco
  have hl : Algebra.TensorProduct.lift x j (fun _ _ => Commute.all _ _) = AlgHom.id R T :=
    Algebra.TensorProduct.lift_includeLeft_includeRight
  rw [hl, AlgHom.id_comp] at hco
  have hm (t : A ⊗[R] H) :
      TensorProduct.map f.toLinearMap LinearMap.id t =
        Algebra.TensorProduct.lift (x.comp f) j (fun _ _ => Commute.all _ _) t := by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul]
      change f a ⊗ₜ[R] b = (f a ⊗ₜ[R] (1 : H)) * ((1 : B) ⊗ₜ[R] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have hlin : TensorProduct.map f.toLinearMap LinearMap.id ∘ₗ
      Comodule.coact (R := R) (C := H) (M := A) =
      Comodule.coact (R := R) (C := H) (M := B) ∘ₗ f.toLinearMap := by
    apply LinearMap.ext
    intro a
    have ha := DFunLike.congr_fun hco a
    simp only [AlgHom.comp_apply, ComoduleAlgebra.coactAlgHom_apply] at ha
    exact (hm (Comodule.coact (R := R) (C := H) a)).trans
      (ha.symm.trans (ComoduleAlgebra.coactAlgHom_apply (R := R) (H := H) (f a)))
  let φ : Comodule.Hom R H A B := ⟨f.toLinearMap, hlin⟩
  exact fun w a => φ.map_weightProj w a

end HodgeAtoms.Stack
