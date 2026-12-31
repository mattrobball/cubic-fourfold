module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weight_grading
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Step B (converse) of S2: killing every seen weight fixes the point

If `t ^ d = 1` for every weight `d` of a function not vanishing at a closed point `p` of an
affine scheme with a multiplicative-group action, then translation by `t` fixes `p`: the two
rational points agree on every function, since they agree on every graded piece.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆ₘ" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of K))

variable {V : Scheme} (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v]
  [LocallyOfFiniteType v] [QuasiCompact v]
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)] [IsAffine V]

/-- Step B (converse direction): if `t ^ d = 1` for every weight-`d` function not vanishing
at the closed point `p`, then translation by `t` fixes `p`. -/
theorem translation_fixes_of_forall_zpow_eq_one (p : closedPoints V) (t : Kˣ)
    (ht : ∀ (d : ℤ) (a : Γ(V, ⊤)),
      @IsWeightFunction K _ (Over.mk v)
        (Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)) d a →
      ((closedPointEquiv v).symm p).left.appTop a ≠ 0 → t ^ d = 1) :
    (translation v t).hom.left p.val = p.val := by
  classical
  let : ModObj 𝐆ₘ (Over.mk v) := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
  let p0 := (closedPointEquiv v).symm p
  have h2 : p0.left (IsLocalRing.closedPoint K) = p.val := by
    rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
  -- the weight grading
  have : IsAffine (Over.mk v).left := ‹IsAffine V›
  have : LocallyOfFiniteType (Over.mk v).hom := ‹LocallyOfFiniteType v›
  obtain ⟨Q, q, hinv, hQaff, -, -, hgood⟩ := exists_affineGoodQuotient_of_isAffine K (Over.mk v)
  have : IsAffine Q.left := hQaff
  let : Algebra Γ(Q.left, ⊤) Γ((Over.mk v).left, ⊤) := q.left.appTop.hom.toAlgebra
  obtain ⟨𝒜, h𝒜gr, -, h𝒜⟩ := exists_weight_grading K (Over.mk v) Q q hinv hgood fun r => rfl
  have : GradedRing 𝒜 := h𝒜gr
  -- evaluation of the constant `t ^ d` at `p0`
  have hconst : ∀ d : ℤ, p0.left.appTop (v.appTop (read ((t ^ d : Kˣ) : K)))
      = read ((t ^ d : Kˣ) : K) := by
    intro d
    have h4 : p0.left ≫ v = 𝟙 _ := Over.w p0
    have h5 : p0.left.appTop (v.appTop (read ((t ^ d : Kˣ) : K)))
        = (p0.left ≫ v).appTop (read ((t ^ d : Kˣ) : K)) := by
      rw [Scheme.Hom.comp_appTop]
      rfl
    rw [h5, h4, Scheme.Hom.id_appTop]
    rfl
  -- the two evaluations agree on every weight function
  have heval_weight : ∀ (d : ℤ) (a : Γ(V, ⊤)),
      @IsWeightFunction K _ (Over.mk v)
        (Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)) d a →
      p0.left.appTop ((translation v t).hom.left.appTop a) = p0.left.appTop a := by
    intro d a ha
    have htau := translation_appTop_of_isWeightFunction K v t ha
    rw [htau, map_mul, hconst d]
    by_cases h0 : p0.left.appTop a = 0
    · rw [h0, mul_zero]
    · have ht1 : t ^ d = 1 := ht d a ha h0
      have h1 : read ((t ^ d : Kˣ) : K) = 1 := by rw [ht1]; simp
      rw [h1, one_mul]
  -- hence on every function, by the grading decomposition
  have hxsum : ∀ z : Γ(V, ⊤), z = ∑ i ∈ (DirectSum.decompose 𝒜 z).support,
      GradedAlgebra.proj 𝒜 i z := by
    intro z
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 z]
    exact Finset.sum_congr rfl fun i _ => (GradedAlgebra.proj_apply 𝒜 i z).symm
  have heval : ∀ a : Γ(V, ⊤),
      p0.left.appTop ((translation v t).hom.left.appTop a) = p0.left.appTop a := by
    intro a
    have h1 : p0.left.appTop ((translation v t).hom.left.appTop a)
        = ∑ d ∈ (DirectSum.decompose 𝒜 a).support,
          p0.left.appTop ((translation v t).hom.left.appTop (GradedAlgebra.proj 𝒜 d a)) := by
      conv_lhs => rw [hxsum a]
      simp only [map_sum]
    have h2 : p0.left.appTop a
        = ∑ d ∈ (DirectSum.decompose 𝒜 a).support,
          p0.left.appTop (GradedAlgebra.proj 𝒜 d a) := by
      conv_lhs => rw [hxsum a]
      simp only [map_sum]
    rw [h1, h2]
    apply Finset.sum_congr rfl
    intro d _
    have hmem : GradedAlgebra.proj 𝒜 d a ∈ 𝒜 d := by
      rw [GradedAlgebra.proj_apply]
      exact Submodule.coe_mem _
    have hw : IsWeightFunction K (Over.mk v) d (GradedAlgebra.proj 𝒜 d a) := (h𝒜 d _).mp hmem
    exact heval_weight d _ hw
  -- so the rational points agree
  have hleftapp : (p0 ≫ (translation v t).hom).left.appTop = p0.left.appTop := by
    ext a
    simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact heval a
  have hpoint : p0 ≫ (translation v t).hom = p0 :=
    Over.OverMorphism.ext (ext_of_isAffine hleftapp)
  have hval : (closedPointEquiv v (p0 ≫ (translation v t).hom)).val
      = (translation v t).hom.left p.val := by
    rw [closedPointEquiv_val, Over.comp_left]
    change (translation v t).hom.left (p0.left (IsLocalRing.closedPoint K)) = _
    rw [h2]
  rw [hpoint, Equiv.apply_symm_apply] at hval
  exact hval.symm

end HodgeAtoms
