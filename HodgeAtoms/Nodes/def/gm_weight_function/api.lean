module

public import HodgeAtoms.Nodes.«def».gm_weight_function
import all HodgeAtoms.Nodes.«def».gm_weight_function

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.DiagonalizableGroup

namespace HodgeAtoms

universe u

variable {K : Type u} [Field K] {V W : Over (Spec (CommRingCat.of K))}
  [ModObj (multiplicativeGroupScheme K).X V] [ModObj (multiplicativeGroupScheme K).X W]

/-- The defining property of a function of weight `d`, on points. -/
theorem isWeightFunction_iff {d : ℤ} {a : Γ(V.left, ⊤)} :
    IsWeightFunction K V d a ↔ ∀ (C : Type u) [CommRing C] [Algebra K C]
      (t : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶
        (multiplicativeGroupScheme K).X)
      (v : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ V) (c : C),
      v.left.appTop a = (Scheme.ΓSpecIso (CommRingCat.of C)).inv c →
        (t • v).left.appTop a = (Scheme.ΓSpecIso (CommRingCat.of C)).inv
          (((multiplicativeGroupSchemePointsMulEquiv (R := K) (A := C) t ^ d : Cˣ) : C) * c) :=
  Iff.rfl

/-- A product of functions of weights `d` and `e` has weight `d + e`. -/
theorem IsWeightFunction.mul {d e : ℤ} {a b : Γ(V.left, ⊤)} (ha : IsWeightFunction K V d a)
    (hb : IsWeightFunction K V e b) : IsWeightFunction K V (d + e) (a * b) := by
  intro C _ _ t v c _
  have hread : ∀ s : Γ(Spec (CommRingCat.of C), ⊤),
      ∃ c, s = (Scheme.ΓSpecIso (CommRingCat.of C)).inv c := fun s =>
    ⟨(Scheme.ΓSpecIso (CommRingCat.of C)).hom s,
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of C)).hom_inv_id s).symm⟩
  obtain ⟨c₁, h₁⟩ := hread (v.left.appTop a)
  obtain ⟨c₂, h₂⟩ := hread (v.left.appTop b)
  have hc : c = c₁ * c₂ := by
    apply (Scheme.ΓSpecIso (CommRingCat.of C)).symm.commRingCatIsoToRingEquiv.injective
    refine Eq.trans (Eq.symm ‹_›) ?_
    rw [map_mul, map_mul]
    exact congrArg₂ (· * ·) h₁ h₂
  rw [map_mul, ha C t v c₁ h₁, hb C t v c₂ h₂, hc, zpow_add, Units.val_mul]
  refine (map_mul _ _ _).symm.trans ?_
  congr 1
  ring

/-- The inverse of an invertible function of weight `d` has weight `-d`. -/
theorem IsWeightFunction.units_inv {d : ℤ} {a : Γ(V.left, ⊤)ˣ}
    (ha : IsWeightFunction K V d (a : Γ(V.left, ⊤))) :
    IsWeightFunction K V (-d) ((a⁻¹ : Γ(V.left, ⊤)ˣ) : Γ(V.left, ⊤)) := by
  intro C _ _ t v c hc
  let ε := (Scheme.ΓSpecIso (CommRingCat.of C)).symm.commRingCatIsoToRingEquiv
  obtain ⟨c₁, h₁⟩ := ε.surjective (v.left.appTop (a : Γ(V.left, ⊤)))
  have h₂ := ha C t v c₁ h₁.symm
  have hc₁ : c₁ * c = 1 := by
    apply ε.injective
    rw [map_mul, map_one, h₁]
    refine (congrArg (v.left.appTop (a : Γ(V.left, ⊤)) * ·) hc.symm).trans ?_
    rw [← map_mul, Units.mul_inv]
    exact map_one _
  let τ : Cˣ := multiplicativeGroupSchemePointsMulEquiv (R := K) (A := C) t ^ d
  have h₃ : IsUnit ((t • v).left.appTop (a : Γ(V.left, ⊤))) := a.isUnit.map _
  apply h₃.mul_left_cancel
  rw [← map_mul, Units.mul_inv, map_one, h₂]
  refine Eq.trans ?_ (map_mul ε ((τ : C) * c₁) _)
  rw [zpow_neg]
  change 1 = ε ((τ : C) * c₁ * (((τ⁻¹ : Cˣ) : C) * c))
  rw [mul_mul_mul_comm, Units.mul_inv, hc₁, one_mul, map_one]

/-- The pullback of a function of weight `d` along an equivariant morphism has weight `d`. -/
theorem IsWeightFunction.pullback {d : ℤ} {a : Γ(W.left, ⊤)} (ha : IsWeightFunction K W d a)
    (f : V ⟶ W) [IsModHom (multiplicativeGroupScheme K).X f] :
    IsWeightFunction K V d (f.left.appTop a) := by
  intro C _ _ t v c hc
  have h := ha C t (v ≫ f) c (by
    rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact hc)
  rw [← IsModHom.map_smul, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
  exact h

end HodgeAtoms
