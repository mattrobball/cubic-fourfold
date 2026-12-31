module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.unit
public import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.multiplication
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.multiplication.api
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.laws.assoc_sections
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.laws.unit_sections
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.laws.tensorExt_tmulRight
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.laws.tensorExt3_tmulRight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.tensorCompat
import TauCeti.AlgebraicGeometry.Modules.Sheaf

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

namespace HodgeAtoms

/-- The unit `𝒪 ⟶ 𝒪(0)` of a relative `Proj` is an isomorphism. -/
@[blueprint "HodgeAtoms.isIso_relativeProjTwistingSheafUnit"]
theorem isIso_relativeProjTwistingSheafUnit {S : Scheme.{u}} (A : QuasiCoherentGradedAlgebra S) :
    IsIso (relativeProjTwistingSheafUnit A) := by
  refine Scheme.Modules.Hom.isIso_of_isBasis _
    (B := fun V : {V : A.obj.relativeProj.Opens //
      ∃ U : S.AffineZariskiSite, V ≤ A.obj.relativeProjToBase ⁻¹ᵁ U.toOpens} => V.1) ?_ ?_
  · refine TopologicalSpace.Opens.isBasis_iff_nbhd.2 fun {W x} hx => ?_
    obtain ⟨U, hU, hxU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 S.isBasis_affineOpens
      (show A.obj.relativeProjToBase x ∈ (⊤ : S.Opens) from trivial)
    refine ⟨W ⊓ A.obj.relativeProjToBase ⁻¹ᵁ U, ⟨⟨_, ⟨⟨U, hU⟩, inf_le_right⟩⟩, rfl⟩,
      ⟨hx, hxU⟩, inf_le_left⟩
  · rintro ⟨V, U, hV⟩
    have hrange : V ≤ (colimit.ι A.obj.relativeProjGluingData.functor U).opensRange :=
      hV.trans (A.obj.relativeProjToBase_preimage U).le
    have hπ := (A.obj.relativeProjTwistingSheafGlueData 0).bijective_π_app
      (A.obj.bijective_relativeProjTwistingSheafGlueData_map_app 0) hrange
    have hι : Function.Bijective ((colimit.ι A.obj.relativeProjGluingData.functor U).app V) := by
      have := (colimit.ι A.obj.relativeProjGluingData.functor U).isIso_app V hrange
      exact ConcreteCategory.bijective_of_isIso _
    rw [ConcreteCategory.isIso_iff_bijective]
    refine (Function.Bijective.of_comp_iff' hπ _).1 ?_
    have key : (fun r => ((A.obj.relativeProjTwistingSheafGlueData 0).π U).app V
          ((relativeProjTwistingSheafUnit A).app V r)) =
        fun r => Proj.sectionsLinearEquivTwistingSheafZero (A.obj.gradedSectionsGrading U.toOpens)
          (colimit.ι A.obj.relativeProjGluingData.functor U ⁻¹ᵁ V)
          ((colimit.ι A.obj.relativeProjGluingData.functor U).app V r) :=
      funext fun r => relativeProjTwistingSheafUnit_pi_app A U V r
    change Function.Bijective (fun r => ((A.obj.relativeProjTwistingSheafGlueData 0).π U).app V
      ((relativeProjTwistingSheafUnit A).app V r))
    rw [key]
    exact (LinearEquiv.bijective _).comp hι

/-- Multiplication `𝒪(m) ⊗ 𝒪(n) ⟶ 𝒪(m + n)` on a relative `Proj` whose charts are covered by the
degree-one standard opens is an isomorphism. -/
@[blueprint "HodgeAtoms.isIso_relativeProjTwistingSheafMultiplication"]
theorem isIso_relativeProjTwistingSheafMultiplication {S : Scheme.{u}}
    (A : QuasiCoherentGradedAlgebra S)
    (h : ∀ U : S.Opens, IsAffineOpen U →
      ⨆ f : A.obj.gradedSectionsGrading U 1,
        Proj.basicOpen (A.obj.gradedSectionsGrading U) f = ⊤)
    (m n : ℤ) : IsIso (relativeProjTwistingSheafMultiplication A m n) := by
  let E : A.obj.relativeProjTwistingSheaf m ⊗ A.obj.relativeProjTwistingSheaf n ≅
      A.obj.relativeProjTwistingSheaf (m + n) :=
    (A.obj.relativeProjTwistingSheaf m).tensorUnderlyingIso (A.obj.relativeProjTwistingSheaf n) ≪≫
      (TauCeti.SheafOfModules.tensorProductIso A.obj.relativeProj.sheaf _ _).symm ≪≫
      A.obj.relativeProjTwistingSheafTensorProductIso m n h
  have hE : relativeProjTwistingSheafMultiplication A m n = E.hom := by
    refine tensorExt_tmulRight fun W t s => ?_
    refine (relativeProjTwistingSheafMultiplication_pureTensor A m n W s t).trans ?_
    have h' := Scheme.Modules.tensorUnderlyingIso_hom_comp_app_tmulRight
      (A.obj.relativeProjTwistingSheaf m)
      ((TauCeti.SheafOfModules.tensorProductIso A.obj.relativeProj.sheaf
        (A.obj.relativeProjTwistingSheaf m) (A.obj.relativeProjTwistingSheaf n)).inv ≫
          (A.obj.relativeProjTwistingSheafTensorProductIso m n h).hom) t s
    exact (h'.trans
      (A.obj.relativeProjTwistingSheafTensorProductIso_hom_tmul m n h W s t)).symm
  rw [hE]
  infer_instance

/-- Transport of sections of twisting sheaves along an equality of degrees. -/
private abbrev twistCast {S : Scheme.{u}} (A : QuasiCoherentGradedAlgebra S) {m n : ℤ}
    (h : m = n) : A.obj.relativeProjTwistingSheaf m ⟶ A.obj.relativeProjTwistingSheaf n :=
  eqToHom (congrArg A.obj.relativeProjTwistingSheaf h)

private theorem twistCast_twistCast {S : Scheme.{u}} (A : QuasiCoherentGradedAlgebra S)
    {m n k : ℤ} (h : m = n) (h' : n = k) (W : A.obj.relativeProj.Opens)
    (s : Γ(A.obj.relativeProjTwistingSheaf m, W)) :
    (twistCast A h').app W ((twistCast A h).app W s) = (twistCast A (h.trans h')).app W s := by
  subst h h'
  simp [twistCast]

private theorem mul_twistCast_left {S : Scheme.{u}} (A : QuasiCoherentGradedAlgebra S)
    {m m' n : ℤ} (h : m = m') (W : A.obj.relativeProj.Opens)
    (s : Γ(A.obj.relativeProjTwistingSheaf m, W)) (t : Γ(A.obj.relativeProjTwistingSheaf n, W)) :
    A.obj.relativeProjTwistingSheafMul W m' n ((twistCast A h).app W s) t =
      (twistCast A (congrArg (· + n) h)).app W
        (A.obj.relativeProjTwistingSheafMul W m n s t) := by
  subst h
  simp [twistCast]

private theorem mul_twistCast_right {S : Scheme.{u}} (A : QuasiCoherentGradedAlgebra S)
    {m n n' : ℤ} (h : n = n') (W : A.obj.relativeProj.Opens)
    (s : Γ(A.obj.relativeProjTwistingSheaf m, W)) (t : Γ(A.obj.relativeProjTwistingSheaf n, W)) :
    A.obj.relativeProjTwistingSheafMul W m n' s ((twistCast A h).app W t) =
      (twistCast A (congrArg (m + ·) h)).app W
        (A.obj.relativeProjTwistingSheafMul W m n s t) := by
  subst h
  simp [twistCast]

/-- On a relative `Proj` whose charts are covered by the degree-one standard opens, the tensor
powers of `𝒪(1)` are the twisting sheaves `𝒪(d)`, compatibly with the unit and with
multiplication of sections. -/
@[blueprint "HodgeAtoms.exists_tensorPow_twistingSheaf_iso"]
theorem exists_tensorPow_twistingSheaf_iso {S : Scheme.{u}} (A : QuasiCoherentGradedAlgebra S)
    (h : ∀ U : S.Opens, IsAffineOpen U →
      ⨆ f : A.obj.gradedSectionsGrading U 1,
        Proj.basicOpen (A.obj.gradedSectionsGrading U) f = ⊤) :
    ∃ μ : ∀ d : ℕ, TauCeti.tensorPow (A.obj.relativeProjTwistingSheaf 1) d ≅
        A.obj.relativeProjTwistingSheaf (d : ℤ),
      (∀ (W : A.obj.relativeProj.Opens) (r : Γ(A.obj.relativeProj, W)),
        (μ 0).hom.app W r = (relativeProjTwistingSheafUnit A).app W r) ∧
      (∀ (W : A.obj.relativeProj.Opens) (x : Γ(A.obj.relativeProjTwistingSheaf 1, W)),
        (μ 1).hom.app W (tmulRight (A.obj.relativeProjTwistingSheaf 1)
          (L := TauCeti.tensorPow (A.obj.relativeProjTwistingSheaf 1) 0)
          (1 : Γ(A.obj.relativeProj, W)) x) = x) ∧
      ∀ (m n : ℕ) (W : A.obj.relativeProj.Opens)
        (x : Γ(TauCeti.tensorPow (A.obj.relativeProjTwistingSheaf 1) m, W))
        (y : Γ(TauCeti.tensorPow (A.obj.relativeProjTwistingSheaf 1) n, W)),
        (μ (n + m)).hom.app W
            ((TauCeti.tensorPowAddIso (A.obj.relativeProjTwistingSheaf 1) m n).hom.app W
              (tmulRight (TauCeti.tensorPow (A.obj.relativeProjTwistingSheaf 1) m) y x)) =
          (eqToHom (congrArg A.obj.relativeProjTwistingSheaf
              (show (m : ℤ) + n = ((n + m : ℕ) : ℤ) by push_cast; ring))).app W
            (A.obj.relativeProjTwistingSheafMul W m n ((μ m).hom.app W x) ((μ n).hom.app W y)) := by
  have := isIso_relativeProjTwistingSheafUnit A
  have := isIso_relativeProjTwistingSheafMultiplication A h
  let L := A.obj.relativeProjTwistingSheaf 1
  have hs : ∀ d : ℕ, (1 : ℤ) + d = ((d + 1 : ℕ) : ℤ) := fun d => by push_cast; ring
  let μ : ∀ d : ℕ, TauCeti.tensorPow L d ≅ A.obj.relativeProjTwistingSheaf (d : ℤ) :=
    fun d => Nat.rec (motive := fun d => TauCeti.tensorPow L d ≅
        A.obj.relativeProjTwistingSheaf (d : ℤ))
      (asIso (relativeProjTwistingSheafUnit A))
      (fun d e => whiskerLeftIso L e ≪≫ asIso (relativeProjTwistingSheafMultiplication A 1 d) ≪≫
        eqToIso (congrArg A.obj.relativeProjTwistingSheaf (hs d))) d
  have hμ0 : ∀ (W : A.obj.relativeProj.Opens) (r : Γ(A.obj.relativeProj, W)),
      (μ 0).hom.app W r = (relativeProjTwistingSheafUnit A).app W r := fun _ _ => rfl
  have hμs : ∀ (d : ℕ) (W : A.obj.relativeProj.Opens) (a : Γ(L, W))
      (b : Γ(TauCeti.tensorPow L d, W)),
      (μ (d + 1)).hom.app W (tmulRight L (L := TauCeti.tensorPow L d) b a) =
        (twistCast A (hs d)).app W
          (A.obj.relativeProjTwistingSheafMul W 1 d a ((μ d).hom.app W b)) := by
    intro d W a b
    change (twistCast A (hs d)).app W
      ((relativeProjTwistingSheafMultiplication A 1 d).app W
        ((L ◁ (μ d).hom).app W (tmulRight L b a))) = _
    rw [whiskerLeft_app_tmulRight]
    exact congrArg _ (relativeProjTwistingSheafMultiplication_pureTensor A 1 d W a
      ((μ d).hom.app W b))
  have hμ1 : ∀ (W : A.obj.relativeProj.Opens) (x : Γ(A.obj.relativeProjTwistingSheaf 1, W)),
      (μ 1).hom.app W (tmulRight L (L := TauCeti.tensorPow L 0)
        (1 : Γ(A.obj.relativeProj, W)) x) = x := by
    intro W x
    refine (hμs 0 W x _).trans ?_
    refine (congrArg (fun z => (twistCast A (hs 0)).app W
      (A.obj.relativeProjTwistingSheafMul W 1 (0 : ℕ) x z))
      (hμ0 W (1 : Γ(A.obj.relativeProj, W)))).trans ?_
    refine (congrArg _ (relativeProjTwistingSheafUnit_rightUnit_sections A 1 W x 1)).trans ?_
    refine (twistCast_twistCast A (add_zero (1 : ℤ)).symm (hs 0) W _).trans ?_
    exact (one_smul Γ(A.obj.relativeProj, W) x :)
  refine ⟨μ, hμ0, hμ1, fun m n => ?_⟩
  have hcast : ∀ m n : ℕ, (m : ℤ) + n = ((n + m : ℕ) : ℤ) := fun m n => by push_cast; ring
  have key : ∀ m n : ℕ,
      (TauCeti.tensorPowAddIso L m n).hom ≫ (μ (n + m)).hom =
        ((μ m).hom ⊗ₘ (μ n).hom) ≫ relativeProjTwistingSheafMultiplication A m n ≫
          twistCast A (hcast m n) := by
    intro m n
    induction m with
    | zero =>
      refine tensorExt_tmulRight (F := TauCeti.tensorPow L 0) (L := TauCeti.tensorPow L n)
        fun W e r₀ => ?_
      obtain ⟨r, rfl⟩ : ∃ r : Γ(A.obj.relativeProj, W), r = r₀ := ⟨r₀, rfl⟩
      have hl : (TauCeti.tensorPowAddIso L 0 n).hom.app W
          (tmulRight (TauCeti.tensorPow L 0) e r) = r • e := by
        rw [TauCeti.tensorPowAddIso_zero]
        exact leftUnitor_hom_app_tmulRight r e
      change (μ n).hom.app W ((TauCeti.tensorPowAddIso L 0 n).hom.app W
          (tmulRight (TauCeti.tensorPow L 0) e r)) =
        (twistCast A (hcast 0 n)).app W
          ((relativeProjTwistingSheafMultiplication A (0 : ℕ) n).app W
            (((μ 0).hom ⊗ₘ (μ n).hom).app W (tmulRight (TauCeti.tensorPow L 0) e r)))
      rw [hl]
      refine (Scheme.Modules.Hom.app_smul _ r e).trans ?_
      refine Eq.symm ((congrArg (fun z => (twistCast A (hcast 0 n)).app W z)
        ((congrArg (fun z => (relativeProjTwistingSheafMultiplication A (0 : ℕ) n).app W z)
          (tensorHom_app_tmulRight (μ 0).hom (μ n).hom e r)).trans
          (relativeProjTwistingSheafMultiplication_pureTensor A (0 : ℕ) n W ((μ 0).hom.app W r)
            ((μ n).hom.app W e)))).trans ?_)
      refine (congrArg _ (relativeProjTwistingSheafUnit_leftUnit_sections A n W
        ((μ n).hom.app W e) r)).trans ?_
      refine (twistCast_twistCast A (zero_add (n : ℤ)).symm (hcast 0 n) W _).trans ?_
      simp [twistCast]
    | succ m ih =>
      refine tensorExt3_tmulRight (F := L) (L := TauCeti.tensorPow L m)
        (G := TauCeti.tensorPow L n) fun W a b c => ?_
      have hl : (TauCeti.tensorPowAddIso L (m + 1) n).hom.app W
            (tmulRight (L ⊗ TauCeti.tensorPow L m) c (tmulRight L b a)) =
          tmulRight L (L := TauCeti.tensorPow L (n + m))
            ((TauCeti.tensorPowAddIso L m n).hom.app W
              (tmulRight (TauCeti.tensorPow L m) c b)) a := by
        rw [TauCeti.tensorPowAddIso_succ_hom]
        change (L ◁ (TauCeti.tensorPowAddIso L m n).hom).app W
          ((α_ L (TauCeti.tensorPow L m) (TauCeti.tensorPow L n)).hom.app W
            (tmulRight (L ⊗ TauCeti.tensorPow L m) c (tmulRight L b a))) = _
        rw [associator_hom_app_tmulRight, whiskerLeft_app_tmulRight]
      have ihW : (μ (n + m)).hom.app W ((TauCeti.tensorPowAddIso L m n).hom.app W
            (tmulRight (TauCeti.tensorPow L m) c b)) =
          (twistCast A (hcast m n)).app W
            (A.obj.relativeProjTwistingSheafMul W m n ((μ m).hom.app W b)
              ((μ n).hom.app W c)) := by
        refine (congrArg (fun g => g.app W (tmulRight (TauCeti.tensorPow L m) c b)) ih).trans ?_
        change (twistCast A (hcast m n)).app W
          ((relativeProjTwistingSheafMultiplication A m n).app W
            (((μ m).hom ⊗ₘ (μ n).hom).app W (tmulRight (TauCeti.tensorPow L m) c b))) = _
        rw [tensorHom_app_tmulRight]
        exact congrArg _ (relativeProjTwistingSheafMultiplication_pureTensor A m n W _ _)
      change (μ (n + m + 1)).hom.app W ((TauCeti.tensorPowAddIso L (m + 1) n).hom.app W
          (tmulRight (L ⊗ TauCeti.tensorPow L m) c (tmulRight L b a))) =
        (twistCast A (hcast (m + 1) n)).app W
          ((relativeProjTwistingSheafMultiplication A (m + 1 : ℕ) n).app W
            (((μ (m + 1)).hom ⊗ₘ (μ n).hom).app W
              (tmulRight (L ⊗ TauCeti.tensorPow L m) c (tmulRight L b a))))
      rw [hl, tensorHom_app_tmulRight]
      refine (hμs (n + m) W a _).trans ?_
      refine (congrArg (fun z => (twistCast A (hs (n + m))).app W
        (A.obj.relativeProjTwistingSheafMul W 1 _ a z)) ihW).trans ?_
      refine (congrArg _ (mul_twistCast_right A (hcast m n) W a _)).trans ?_
      refine (twistCast_twistCast A _ _ W _).trans (Eq.symm ?_)
      refine (congrArg _ (relativeProjTwistingSheafMultiplication_pureTensor A (m + 1 : ℕ) n W
        _ _)).trans ?_
      refine (congrArg (fun z => (twistCast A (hcast (m + 1) n)).app W
        (A.obj.relativeProjTwistingSheafMul W _ n z ((μ n).hom.app W c))) (hμs m W a b)).trans ?_
      refine (congrArg _ (mul_twistCast_left A (hs m) W _ _)).trans ?_
      refine (twistCast_twistCast A _ _ W _).trans ?_
      refine (congrArg _ (relativeProjTwistingSheaf_assoc_sections A 1 m n W a
        ((μ m).hom.app W b) ((μ n).hom.app W c))).trans ?_
      exact twistCast_twistCast A (add_assoc (1 : ℤ) m n).symm (by push_cast; ring) W _
  intro W x y
  refine (congrArg (fun g => g.app W (tmulRight (TauCeti.tensorPow L m) y x)) (key m n)).trans ?_
  change (twistCast A (hcast m n)).app W
    ((relativeProjTwistingSheafMultiplication A m n).app W
      (((μ m).hom ⊗ₘ (μ n).hom).app W (tmulRight (TauCeti.tensorPow L m) y x))) = _
  rw [tensorHom_app_tmulRight]
  exact congrArg _ (relativeProjTwistingSheafMultiplication_pureTensor A m n W _ _)

end HodgeAtoms
