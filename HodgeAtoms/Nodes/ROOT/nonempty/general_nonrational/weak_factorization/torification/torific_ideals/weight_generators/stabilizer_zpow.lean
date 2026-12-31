module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api

/-!
# Step B of S2: a stabilizer element kills every weight seen at the point

If translation by `t` fixes a closed point `p` of an affine scheme with a
multiplicative-group action, and a function of weight `d` does not vanish at `p`,
then `t ^ d = 1`.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of K))

variable {V : Scheme} (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v]
  [LocallyOfFiniteType v] [QuasiCompact v]
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)] [IsAffine V]

/-- Step B (forward direction): if translation by `t` fixes the closed point `p`, then
for every weight-`d` function not vanishing at `p`, `t ^ d = 1`. -/
theorem zpow_eq_one_of_translation_fixes_of_weight_ne_zero (p : closedPoints V) (t : Kˣ)
    (ht : (translation v t).hom.left p.val = p.val) {d : ℤ} {a : Γ(V, ⊤)}
    (ha : let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
      IsWeightFunction K (Over.mk v) d a)
    (ha0 : ((closedPointEquiv v).symm p).left.appTop a ≠ 0) : t ^ d = 1 := by
  let p0 := (closedPointEquiv v).symm p
  have h2 : p0.left (IsLocalRing.closedPoint K) = p.val := by
    rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
  have hpoint : p0 ≫ (translation v t).hom = p0 := by
    apply (closedPointEquiv v).injective
    apply Subtype.ext
    have hval : (closedPointEquiv v (p0 ≫ (translation v t).hom)).val
        = (translation v t).hom.left p.val := by
      rw [closedPointEquiv_val, Over.comp_left]
      change (translation v t).hom.left (p0.left (IsLocalRing.closedPoint K)) = _
      rw [h2]
    rw [hval, ht, Equiv.apply_symm_apply]
  have heq : p0.left.appTop ((translation v t).hom.left.appTop a) = p0.left.appTop a := by
    have h := congrArg (fun f : 𝟙_ (Over 𝐒) ⟶ Over.mk v => f.left.appTop a) hpoint
    simpa only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using h
  have htau := translation_appTop_of_isWeightFunction K v t ha
  have hconst : p0.left.appTop (v.appTop (read ((t ^ d : Kˣ) : K)))
      = read ((t ^ d : Kˣ) : K) := by
    have h4 : p0.left ≫ v = 𝟙 _ := Over.w p0
    have h5 : p0.left.appTop (v.appTop (read ((t ^ d : Kˣ) : K)))
        = (p0.left ≫ v).appTop (read ((t ^ d : Kˣ) : K)) := by
      rw [Scheme.Hom.comp_appTop]
      rfl
    rw [h5, h4, Scheme.Hom.id_appTop]
    rfl
  have hread : Function.Bijective (read) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.bijective
  obtain ⟨α, hα⟩ := hread.2 (p0.left.appTop a)
  have hα0 : α ≠ 0 := by
    rintro rfl
    apply ha0
    rw [← hα]
    exact map_zero _
  have heq2 : ((t ^ d : Kˣ) : K) * α = α := by
    apply hread.1
    calc read (((t ^ d : Kˣ) : K) * α)
        = read ((t ^ d : Kˣ) : K) * read α := map_mul _ _ _
      _ = p0.left.appTop (v.appTop (read ((t ^ d : Kˣ) : K))) * p0.left.appTop a := by
          rw [hconst, ← hα]
      _ = p0.left.appTop (v.appTop (read ((t ^ d : Kˣ) : K)) * a) := (map_mul _ _ _).symm
      _ = p0.left.appTop a := by rw [← htau]; exact heq
      _ = read α := hα.symm
  have hs : ((t ^ d : Kˣ) : K) = 1 :=
    mul_right_cancel₀ hα0 (show ((t ^ d : Kˣ) : K) * α = 1 * α by simpa using heq2)
  exact Units.ext (by simpa using hs)

end HodgeAtoms
