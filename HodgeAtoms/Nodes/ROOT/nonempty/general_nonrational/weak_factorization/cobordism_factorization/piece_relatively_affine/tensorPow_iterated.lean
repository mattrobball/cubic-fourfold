module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.tensorCompat
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DifferentialGradedAdmissibleConnecting

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- The iterated tensor power of the `d`-th tensor power of `L` is isomorphic to the
`(k * d)`-th tensor power of `L` by an isomorphism carrying the iterated tensor-power
section of `sectionMap s` to `sectionMap (s ^ k)`. -/
theorem exists_tensorPow_tensorPow_iso_sectionMap_pow
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    [instX : ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [instY : ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y)
    (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
      let pX : X ⟶ Y := p.left
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
        Module.compHom _ (pX.app W.1).hom
      A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
    (sectionMap_one : ∀ (W : Y.affineOpens),
      sectionMap W 0 ⟨1, SetLike.one_mem_graded _⟩ =
        (1 : Γ(X, (p.left : X ⟶ Y) ⁻¹ᵁ W.1)))
    (sectionMap_mul : ∀ (W : Y.affineOpens) (m n : ℕ)
      (s : A.obj.gradedSectionsGrading W.1 m)
      (t : A.obj.gradedSectionsGrading W.1 n),
      sectionMap W (n + m) ⟨t.1 * s.1, SetLike.mul_mem_graded t.2 s.2⟩ =
        (TauCeti.tensorPowAddIso lineBundle.obj m n).hom.app _
          (tmulRight (TauCeti.tensorPow lineBundle.obj m)
            (sectionMap W n t) (sectionMap W m s)))
    (W : Y.affineOpens) (d : ℕ) (s : A.obj.gradedSectionsGrading W.1 d) (k : ℕ) :
    ∃ e : TauCeti.tensorPow (TauCeti.tensorPow lineBundle.obj d) k ≅
        TauCeti.tensorPow lineBundle.obj (k * d),
      e.hom.app (p.left ⁻¹ᵁ W.1) (tensorPowSection (sectionMap W d s) k) =
        sectionMap W (k * d) ⟨s.1 ^ k, SetLike.pow_mem_graded k s.2⟩ := by
  induction k with
  | zero =>
    refine ⟨eqToIso (by simp [TauCeti.tensorPow_zero]), ?_⟩
    rw [tensorPowSection_zero]
    have h1 : sectionMap W (0 * d) ⟨s.1 ^ 0, SetLike.pow_mem_graded 0 s.2⟩ =
        (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj) (Nat.zero_mul d))).inv.app _
          (sectionMap W 0 ⟨1, SetLike.one_mem_graded _⟩) := by
      apply_fun (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj) (Nat.zero_mul d))).hom.app
        (p.left ⁻¹ᵁ W.1) using
        (ConcreteCategory.bijective_of_isIso _).injective
      simp only [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.inv_hom_id,
        Hom.id_app, ConcreteCategory.id_apply]
      refine eq_of_heq ?_
      have hsub : HEq (⟨s.1 ^ 0, SetLike.pow_mem_graded 0 s.2⟩ :
            A.obj.gradedSectionsGrading W.1 (0 * d))
          (⟨1, SetLike.one_mem_graded _⟩ : A.obj.gradedSectionsGrading W.1 0) :=
        (Subtype.heq_iff_coe_eq (fun x => by rw [Nat.zero_mul])).mpr (pow_zero _)
      have hx : HEq (sectionMap W (0 * d) ⟨s.1 ^ 0, SetLike.pow_mem_graded 0 s.2⟩)
          (sectionMap W 0 ⟨1, SetLike.one_mem_graded _⟩) := by
        congr <;> first | exact heq_of_eq (Nat.zero_mul d) | exact hsub | rfl | rw [Nat.zero_mul] | simp [Nat.zero_mul]
      refine HEq.trans ?_ hx
      simp only [Scheme.Modules.Hom.app_apply, eqToIso.hom]
      exact Stacks.SheafOfModules.DifferentialGradedModule.eqToHom_app_heq _ _ _
    rw [h1, sectionMap_one]
    simp
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(Iso.refl _ ⊗ᵢ e) ≪≫ TauCeti.tensorPowAddIso lineBundle.obj d (k * d) ≪≫
      eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj) (Nat.add_one_mul k d).symm), ?_⟩
    rw [tensorPowSection_succ]
    have htens : (Iso.refl _ ⊗ᵢ e).hom.app (p.left ⁻¹ᵁ W.1)
          (tmulRight (TauCeti.tensorPow lineBundle.obj d)
            (tensorPowSection (sectionMap W d s) k) (sectionMap W d s)) =
        tmulRight (TauCeti.tensorPow lineBundle.obj d)
          (sectionMap W (k * d) ⟨s.1 ^ k, SetLike.pow_mem_graded k s.2⟩)
          (sectionMap W d s) := by
      rw [show (Iso.refl _ ⊗ᵢ e).hom =
          (Iso.refl _).hom ⊗ₘ e.hom from rfl,
        tensorHom_app_tmulRight, he]
      simp
    simp only [Iso.trans_hom, Hom.comp_app, ConcreteCategory.comp_apply]
    rw [htens, ← sectionMap_mul W d (k * d) s ⟨s.1 ^ k, SetLike.pow_mem_graded k s.2⟩]
    refine eq_of_heq ?_
    have hsub : HEq (⟨s.1 ^ k * s.1, SetLike.mul_mem_graded (SetLike.pow_mem_graded k s.2) s.2⟩ :
          A.obj.gradedSectionsGrading W.1 (k * d + d))
        (⟨s.1 ^ (k + 1), SetLike.pow_mem_graded (k + 1) s.2⟩ :
          A.obj.gradedSectionsGrading W.1 ((k + 1) * d)) :=
      (Subtype.heq_iff_coe_eq (fun x => by rw [Nat.add_one_mul])).mpr (pow_succ _ _).symm
    have hx : HEq (sectionMap W (k * d + d)
          ⟨s.1 ^ k * s.1, SetLike.mul_mem_graded (SetLike.pow_mem_graded k s.2) s.2⟩)
        (sectionMap W ((k + 1) * d) ⟨s.1 ^ (k + 1), SetLike.pow_mem_graded (k + 1) s.2⟩) := by
      congr <;> first | exact heq_of_eq (Nat.add_one_mul k d).symm | exact hsub | rfl | rw [Nat.add_one_mul] | simp [Nat.add_one_mul]
    refine HEq.trans ?_ hx
    simp only [Scheme.Modules.Hom.app_apply, eqToIso.hom]
    exact Stacks.SheafOfModules.DifferentialGradedModule.eqToHom_app_heq _ _ _
