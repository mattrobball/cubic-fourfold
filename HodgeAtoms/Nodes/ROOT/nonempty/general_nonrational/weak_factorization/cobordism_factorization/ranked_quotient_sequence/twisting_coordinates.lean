module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.twisting_tensor_power
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.unit
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.laws.unit_sections

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

namespace HodgeAtoms

/-- `𝒪(d)` on a relative `Proj` is the `d`-th tensor power of `𝒪(1)`, and under this
identification homogeneous coordinates multiply as tensors. -/
@[blueprint "HodgeAtoms.exists_tensorPow_twistingSheaf_coordinates"]
theorem exists_tensorPow_twistingSheaf_coordinates {Y : Scheme.{0}}
    (A : QuasiCoherentGradedAlgebra Y)
    (h : ∀ U : Y.Opens, IsAffineOpen U →
      ⨆ f : A.obj.gradedSectionsGrading U 1,
        Proj.basicOpen (A.obj.gradedSectionsGrading U) f = ⊤) :
    ∃ μ : ∀ d : ℕ, TauCeti.tensorPow (A.obj.relativeProjTwistingSheaf 1) d ≅
        A.obj.relativeProjTwistingSheaf (d : ℤ),
      ∀ W : Y.affineOpens,
        (μ 0).inv.app (A.obj.relativeProjToBase ⁻¹ᵁ W.1)
            ((A.obj.relativeProjToTwistingSheaf (j := 0) (n := ((0 : ℕ) : ℤ)) rfl).app W.1
              (GradedMonoid.GOne.one (A := fun n => Γ(A.obj.X n, W.1)))) =
          (1 : Γ(A.obj.relativeProj, A.obj.relativeProjToBase ⁻¹ᵁ W.1)) ∧
        (∀ (m n : ℕ) (a : Γ(A.obj.X m, W.1)) (b : Γ(A.obj.X n, W.1)),
          (μ (m + n)).inv.app (A.obj.relativeProjToBase ⁻¹ᵁ W.1)
              ((A.obj.relativeProjToTwistingSheaf (j := m + n) (n := ((m + n : ℕ) : ℤ)) rfl).app
                W.1 (GradedMonoid.GMul.mul (A := fun n => Γ(A.obj.X n, W.1)) a b)) =
            (TauCeti.tensorPowAddIso (A.obj.relativeProjTwistingSheaf 1) n m).hom.app
              (A.obj.relativeProjToBase ⁻¹ᵁ W.1)
              (tmulRight (TauCeti.tensorPow (A.obj.relativeProjTwistingSheaf 1) n)
                (L := TauCeti.tensorPow (A.obj.relativeProjTwistingSheaf 1) m)
                (U := A.obj.relativeProjToBase ⁻¹ᵁ W.1)
                ((μ m).inv.app (A.obj.relativeProjToBase ⁻¹ᵁ W.1)
                  ((A.obj.relativeProjToTwistingSheaf (j := m) (n := (m : ℤ)) rfl).app W.1 a))
                ((μ n).inv.app (A.obj.relativeProjToBase ⁻¹ᵁ W.1)
                  ((A.obj.relativeProjToTwistingSheaf (j := n) (n := (n : ℤ)) rfl).app W.1 b)))) ∧
        ∀ a : Γ(A.obj.X 1, W.1),
          (μ 1).inv.app (A.obj.relativeProjToBase ⁻¹ᵁ W.1)
              ((A.obj.relativeProjToTwistingSheaf (j := 1) (n := (1 : ℤ)) rfl).app W.1 a) =
            tmulRight (A.obj.relativeProjTwistingSheaf 1)
              (L := TauCeti.tensorPow (A.obj.relativeProjTwistingSheaf 1) 0)
              (U := A.obj.relativeProjToBase ⁻¹ᵁ W.1)
              (1 : Γ(A.obj.relativeProj, A.obj.relativeProjToBase ⁻¹ᵁ W.1))
              ((A.obj.relativeProjToTwistingSheaf (j := 1) (n := (1 : ℤ)) rfl).app W.1 a) := by
  obtain ⟨μ, hμ0, hμ1, hμ⟩ := exists_tensorPow_twistingSheaf_iso A h
  refine ⟨μ, fun W => ?_⟩
  let M := A.obj.relativeProjTwistingSheaf 1
  let Q := A.obj.relativeProjToBase ⁻¹ᵁ W.1
  let toTw (d : ℕ) (a : Γ(A.obj.X d, W.1)) :
      Γ(A.obj.relativeProjTwistingSheaf (d : ℤ), Q) :=
    (A.obj.relativeProjToTwistingSheaf (j := d) (n := (d : ℤ)) rfl).app W.1 a
  let σ (d : ℕ) (a : Γ(A.obj.X d, W.1)) : Γ(TauCeti.tensorPow M d, Q) :=
    (μ d).inv.app Q (toTw d a)
  change (σ 0 (GradedMonoid.GOne.one (A := fun n => Γ(A.obj.X n, W.1))) =
      (1 : Γ(A.obj.relativeProj, Q))) ∧
    (∀ (m n : ℕ) (a : Γ(A.obj.X m, W.1)) (b : Γ(A.obj.X n, W.1)),
      σ (m + n) (GradedMonoid.GMul.mul (A := fun n => Γ(A.obj.X n, W.1)) a b) =
        (TauCeti.tensorPowAddIso M n m).hom.app Q
          (tmulRight (TauCeti.tensorPow M n) (L := TauCeti.tensorPow M m) (U := Q)
            (σ m a) (σ n b))) ∧
    ∀ a : Γ(A.obj.X 1, W.1),
      σ 1 a = tmulRight M (L := TauCeti.tensorPow M 0) (U := Q)
        (1 : Γ(A.obj.relativeProj, Q)) (toTw 1 a)
  have hσ : ∀ (d : ℕ) (a : Γ(A.obj.X d, W.1)), (μ d).hom.app Q (σ d a) = toTw d a := by
    intro d a
    exact congr($((μ d).inv_hom_id).app Q (toTw d a))
  have hinj : ∀ (d : ℕ) (x y : Γ(TauCeti.tensorPow M d, Q)),
      (μ d).hom.app Q x = (μ d).hom.app Q y → x = y := by
    intro d x y hxy
    have h' := congrArg ((μ d).inv.app Q) hxy
    have hz : ∀ z, (μ d).inv.app Q ((μ d).hom.app Q z) = z := fun z =>
      congr($((μ d).hom_inv_id).app Q z)
    rwa [hz, hz] at h'
  have hcast : ∀ (j : ℕ) {k k' : ℤ} (hk : k = k') (h1 : (j : ℤ) = k) (x : Γ(A.obj.X j, W.1)),
      (eqToHom (congrArg A.obj.relativeProjTwistingSheaf hk)).app Q
          ((A.obj.relativeProjToTwistingSheaf h1).app W.1 x) =
        (A.obj.relativeProjToTwistingSheaf (h1.trans hk)).app W.1 x := by
    intro j k k' hk h1 x
    subst hk
    rfl
  refine ⟨?_, fun m n a b => ?_, fun a => ?_⟩
  · refine hinj 0 _ _ ((hσ 0 _).trans (Eq.trans ?_ (hμ0 Q (1 : Γ(A.obj.relativeProj, Q))).symm))
    let U : Y.AffineZariskiSite := ⟨W.1, W.2⟩
    have hrange : Q ≤ (colimit.ι A.obj.relativeProjGluingData.functor U).opensRange :=
      (A.obj.relativeProjToBase_preimage U).le
    refine ((A.obj.relativeProjTwistingSheafGlueData 0).bijective_π_app
      (A.obj.bijective_relativeProjTwistingSheafGlueData_map_app 0) hrange).1 ?_
    refine (A.obj.π_app_relativeProjToTwistingSheaf_app (j := 0) (n := 0) rfl U _).trans
      (Eq.trans ?_ (relativeProjTwistingSheafUnit_pi_app A U Q 1).symm)
    refine Proj.twistingSheaf.ext fun x => ?_
    refine Eq.trans ?_ (Proj.sectionsLinearEquivTwistingSheafZero_apply_apply _ _ x).symm
    refine Eq.trans ?_ (congrArg (fun a => HomogeneousLocalization.val (a.val x)) (map_one
      (Scheme.Hom.app (colimit.ι A.obj.relativeProjGluingData.functor U) Q).hom)).symm
    change Localization.mk (DirectSum.of (fun n => Γ(A.obj.X n, W.1)) 0
      (GradedMonoid.GOne.one (A := fun n => Γ(A.obj.X n, W.1)))) 1 =
        HomogeneousLocalization.val 1
    rw [HomogeneousLocalization.val_one, ← DirectSum.one_def]
    exact Localization.mk_one
  · refine hinj (m + n) _ _ ((hσ (m + n) _).trans (Eq.symm ?_))
    refine (hμ n m Q (σ n b) (σ m a)).trans ?_
    have hmul := A.obj.relativeProjTwistingSheafMul_relativeProjToTwistingSheaf_app (i := n)
      (j := m) (m := (n : ℤ)) (n := (m : ℤ)) rfl rfl W.1 b a
    refine (congrArg₂ (fun s t => (eqToHom (congrArg A.obj.relativeProjTwistingSheaf
        (show (n : ℤ) + m = ((m + n : ℕ) : ℤ) by push_cast; ring))).app Q
      (A.obj.relativeProjTwistingSheafMul Q n m s t)) (hσ n b) (hσ m a)).trans ?_
    refine (congrArg _ hmul).trans ?_
    refine (hcast (n + m) (show (n : ℤ) + m = ((m + n : ℕ) : ℤ) by push_cast; ring)
      (show ((n + m : ℕ) : ℤ) = (n : ℤ) + m by push_cast; ring)
      (GradedMonoid.GMul.mul (A := fun n => Γ(A.obj.X n, W.1)) b a)).trans ?_
    have hc : (GradedMonoid.mk (A := fun n => Γ(A.obj.X n, W.1)) (n + m)
          (GradedMonoid.GMul.mul (A := fun n => Γ(A.obj.X n, W.1)) b a)) =
        GradedMonoid.mk (A := fun n => Γ(A.obj.X n, W.1)) (m + n)
          (GradedMonoid.GMul.mul (A := fun n => Γ(A.obj.X n, W.1)) a b) :=
      mul_comm (GradedMonoid.mk (A := fun n => Γ(A.obj.X n, W.1)) n b)
        (GradedMonoid.mk (A := fun n => Γ(A.obj.X n, W.1)) m a)
    have hgen : ∀ (q r : GradedMonoid (fun n => Γ(A.obj.X n, W.1))), q = r →
        ∀ (k : ℤ) (hq : (q.1 : ℤ) = k) (hr : (r.1 : ℤ) = k),
        (A.obj.relativeProjToTwistingSheaf hq).app W.1 q.2 =
          (A.obj.relativeProjToTwistingSheaf hr).app W.1 r.2 := by
      rintro q r rfl k hq hr
      rfl
    exact hgen _ _ hc _ _ rfl
  · refine hinj 1 _ _ ((hσ 1 a).trans (hμ1 Q (toTw 1 a)).symm)

end HodgeAtoms
