module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_field_point
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Projection

/-! # Transitivity of agreement over a common field

The relation on field-valued points of a pseudofunctor on all schemes saying that two
points restrict to isomorphic objects over a common field spectrum is transitive
(Stacks Project, tag 04XF, whose proof uses neither the groupoid nor the descent
hypothesis): take a residue field of the tensor product of the two intermediary fields
over the middle field; it is nonzero since both factors are nonzero vector spaces over
the middle field, and both comparison isomorphisms restrict to it. For a stack in
groupoids, the agreement relation `HodgeAtoms.Stack.StackPoints.Rel` is this relation
on the underlying pseudofunctor, by unfolding its definition. -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms.Stack.StackPoints

universe u

private lemma nontrivial_tensorProduct_of_fields
    (k₀ k₁ k₂ : Type u) [Field k₀] [Field k₁] [Field k₂] [Algebra k₀ k₁] [Algebra k₀ k₂] :
    Nontrivial (k₁ ⊗[k₀] k₂) := by
  have h1 : Function.Injective (Algebra.linearMap k₀ k₁) := (algebraMap k₀ k₁).injective
  have h2 : Function.Injective (Algebra.linearMap k₀ k₂) := (algebraMap k₀ k₂).injective
  obtain ⟨f₁, hf₁⟩ := (Algebra.linearMap k₀ k₁).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h1)
  obtain ⟨f₂, hf₂⟩ := (Algebra.linearMap k₀ k₂).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h2)
  let bil : k₁ →ₗ[k₀] k₂ →ₗ[k₀] k₀ := LinearMap.compl₂ (LinearMap.mul k₀ k₀) f₂ ∘ₗ f₁
  let φ : k₁ ⊗[k₀] k₂ →ₗ[k₀] k₀ := TensorProduct.lift bil
  have hφ : φ ((1 : k₁) ⊗ₜ[k₀] (1 : k₂)) = 1 := by
    have h1' : f₁ (1 : k₁) = 1 := by
      have := LinearMap.congr_fun hf₁ (1 : k₀)
      simpa using this
    have h2' : f₂ (1 : k₂) = 1 := by
      have := LinearMap.congr_fun hf₂ (1 : k₀)
      simpa using this
    simp [φ, bil, h1', h2']
  refine ⟨⟨(1 : k₁) ⊗ₜ[k₀] (1 : k₂), 0, fun h => ?_⟩⟩
  have := congrArg φ h
  rw [hφ, map_zero] at this
  exact one_ne_zero this

/-- Agreement over a common field for field-valued points of a pseudofunctor on all
schemes is transitive: if `(S, x)` and `(S', x')` have a common field spectrum `L` over
which their restrictions are isomorphic, and `(S', x')` and `(S'', x'')` have one over
`M`, then a residue field of the tensor product of the fields of `L` and `M` over the
field of `S'` is a common field spectrum for `(S, x)` and `(S'', x'')` over which the
composite of the two pulled-back isomorphisms lives (Stacks Project, tag 04XF; neither
descent nor the groupoid axiom enters). -/
@[blueprint "def.chow.stack_points.rel_trans"]
theorem rel_trans {F : SchPseudofunctor.{u}} {a b c : StackFieldPoint F}
    (h₁ : ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
        Nonempty ((F.map i.op.toLoc).toFunctor.obj a.x ≅
          (F.map j.op.toLoc).toFunctor.obj b.x))
    (h₂ : ∃ (M : Scheme.{u}) (_ : IsSpecOfField M) (i : M ⟶ b.S) (j : M ⟶ c.S),
        Nonempty ((F.map i.op.toLoc).toFunctor.obj b.x ≅
          (F.map j.op.toLoc).toFunctor.obj c.x)) :
    ∃ (K : Scheme.{u}) (_ : IsSpecOfField K) (i : K ⟶ a.S) (j : K ⟶ c.S),
        Nonempty ((F.map i.op.toLoc).toFunctor.obj a.x ≅
          (F.map j.op.toLoc).toFunctor.obj c.x) := by
  classical
  obtain ⟨L, hL, i₁, j₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨M, hM, i₂, j₂, ⟨e₂⟩⟩ := h₂
  obtain ⟨k₀, hk₀, ⟨eb⟩⟩ := b.isSpecOfField
  obtain ⟨k₁, hk₁, ⟨eL⟩⟩ := hL
  obtain ⟨k₂, hk₂, ⟨eM⟩⟩ := hM
  let : Field k₀ := hk₀.toField
  let : Field k₁ := hk₁.toField
  let : Field k₂ := hk₂.toField
  obtain ⟨φ₁_op, hφ₁_op⟩ := Scheme.Spec.map_surjective (eL.inv ≫ j₁ ≫ eb.hom)
  obtain ⟨φ₂_op, hφ₂_op⟩ := Scheme.Spec.map_surjective (eM.inv ≫ i₂ ≫ eb.hom)
  let φ₁ : k₀ →+* k₁ := φ₁_op.unop.hom
  let φ₂ : k₀ →+* k₂ := φ₂_op.unop.hom
  have hφ₁ : Spec.map (CommRingCat.ofHom φ₁) = eL.inv ≫ j₁ ≫ eb.hom := hφ₁_op
  have hφ₂ : Spec.map (CommRingCat.ofHom φ₂) = eM.inv ≫ i₂ ≫ eb.hom := hφ₂_op
  let : Algebra k₀ k₁ := φ₁.toAlgebra
  let : Algebra k₀ k₂ := φ₂.toAlgebra
  have : Nontrivial (k₁ ⊗[k₀] k₂) := nontrivial_tensorProduct_of_fields k₀ k₁ k₂
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (k₁ ⊗[k₀] k₂)
  let K₀ : Type u := (k₁ ⊗[k₀] k₂) ⧸ m
  let : Field K₀ := Ideal.Quotient.field m
  let K : Scheme.{u} := Spec (CommRingCat.of K₀)
  have hK : IsSpecOfField K := ⟨CommRingCat.of K₀, Field.toIsField K₀, ⟨Iso.refl K⟩⟩
  let ψ₁ : k₁ →+* K₀ := (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom
  let ψ₂ : k₂ →+* K₀ := (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom
  have hψ_comp : ψ₁.comp φ₁ = ψ₂.comp φ₂ := by
    ext r
    simp only [RingHom.comp_apply, ψ₁, ψ₂, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    congr 1
    change (algebraMap k₀ k₁ r) ⊗ₜ[k₀] (1 : k₂) = (1 : k₁) ⊗ₜ[k₀] (algebraMap k₀ k₂ r)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let p₁ : K ⟶ L := Spec.map (CommRingCat.ofHom ψ₁) ≫ eL.inv
  let p₂ : K ⟶ M := Spec.map (CommRingCat.ofHom ψ₂) ≫ eM.inv
  have hp_sq : p₁ ≫ j₁ = p₂ ≫ i₂ := by
    rw [← cancel_mono eb.hom]
    have h1 : (p₁ ≫ j₁) ≫ eb.hom = Spec.map (CommRingCat.ofHom (ψ₁.comp φ₁)) := by
      simp only [p₁, Category.assoc, ← hφ₁, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h2 : (p₂ ≫ i₂) ≫ eb.hom = Spec.map (CommRingCat.ofHom (ψ₂.comp φ₂)) := by
      simp only [p₂, Category.assoc, ← hφ₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [h1, h2, hψ_comp]
  refine ⟨K, hK, p₁ ≫ i₁, p₂ ≫ j₂, ⟨?_⟩⟩
  have hcomp₁ : (p₁ ≫ i₁).op.toLoc = i₁.op.toLoc ≫ p₁.op.toLoc := rfl
  have hcomp₂ : (p₁ ≫ j₁).op.toLoc = j₁.op.toLoc ≫ p₁.op.toLoc := rfl
  have hcomp₃ : (p₂ ≫ i₂).op.toLoc = i₂.op.toLoc ≫ p₂.op.toLoc := rfl
  have hcomp₄ : (p₂ ≫ j₂).op.toLoc = j₂.op.toLoc ≫ p₂.op.toLoc := rfl
  let iso1 : (F.map (p₁ ≫ i₁).op.toLoc).toFunctor.obj a.x ≅
      (F.map p₁.op.toLoc).toFunctor.obj ((F.map i₁.op.toLoc).toFunctor.obj a.x) :=
    Cat.Hom.toNatIso (F.mapComp i₁.op.toLoc p₁.op.toLoc) |>.app a.x
  let iso2 : (F.map p₁.op.toLoc).toFunctor.obj ((F.map i₁.op.toLoc).toFunctor.obj a.x) ≅
      (F.map p₁.op.toLoc).toFunctor.obj ((F.map j₁.op.toLoc).toFunctor.obj b.x) :=
    (F.map p₁.op.toLoc).toFunctor.mapIso e₁
  let iso3 : (F.map p₁.op.toLoc).toFunctor.obj ((F.map j₁.op.toLoc).toFunctor.obj b.x) ≅
      (F.map (p₁ ≫ j₁).op.toLoc).toFunctor.obj b.x :=
    (Cat.Hom.toNatIso (F.mapComp j₁.op.toLoc p₁.op.toLoc)).symm.app b.x
  let iso4 : (F.map (p₁ ≫ j₁).op.toLoc).toFunctor.obj b.x ≅
      (F.map (p₂ ≫ i₂).op.toLoc).toFunctor.obj b.x :=
    eqToIso (by rw [hp_sq])
  let iso5 : (F.map (p₂ ≫ i₂).op.toLoc).toFunctor.obj b.x ≅
      (F.map p₂.op.toLoc).toFunctor.obj ((F.map i₂.op.toLoc).toFunctor.obj b.x) :=
    Cat.Hom.toNatIso (F.mapComp i₂.op.toLoc p₂.op.toLoc) |>.app b.x
  let iso6 : (F.map p₂.op.toLoc).toFunctor.obj ((F.map i₂.op.toLoc).toFunctor.obj b.x) ≅
      (F.map p₂.op.toLoc).toFunctor.obj ((F.map j₂.op.toLoc).toFunctor.obj c.x) :=
    (F.map p₂.op.toLoc).toFunctor.mapIso e₂
  let iso7 : (F.map p₂.op.toLoc).toFunctor.obj ((F.map j₂.op.toLoc).toFunctor.obj c.x) ≅
      (F.map (p₂ ≫ j₂).op.toLoc).toFunctor.obj c.x :=
    (Cat.Hom.toNatIso (F.mapComp j₂.op.toLoc p₂.op.toLoc)).symm.app c.x
  exact iso1 ≪≫ iso2 ≪≫ iso3 ≪≫ iso4 ≪≫ iso5 ≪≫ iso6 ≪≫ iso7

end HodgeAtoms.Stack.StackPoints
