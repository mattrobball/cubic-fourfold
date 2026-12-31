module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance.cup_trace_coefficient_comparison.cup_coefficient_change
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import HodgeConjecture.Mathlib.AlgebraicTopology.StdSimplex
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.Algebra.TensorProduct.BaseChange

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Algebra
open AlgebraicTopology.Singular
open scoped BigOperators CategoryTheory TensorProduct ContDiff Manifold

namespace HodgeAtoms

/-- The complexified cup product on total Betti cohomology commutes with the Hodge circle. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance.trilinear_circle_invariance.cup_product_circle_equivariance"]
theorem cupProductCircleEquivariance
    (n : ℕ) (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [SmoothOfRelativeDimension n Y.hom] [IsProjective Y.hom] [ConnectedSpace Y.left] :
    letI : AlgebraicGeometry.Smooth Y.hom := SmoothOfRelativeDimension.smooth n Y.hom
    let X := TopCat.of (ComplexPoint Y)
    let HQ : ℕ → Type := fun k =>
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op X) : Type)
    let H := DirectSum ℕ HQ
    letI : FiniteDimensional ℚ H :=
      finiteDimensional_smoothProjectiveTotalRationalBetti Y (by infer_instance)
    let D := Classical.choose (smoothProjectiveRealization Y (by infer_instance)).2.2
    let V := ℂ ⊗[ℚ] H
    let HQ' : ℕ → Type := fun k =>
      (X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)
    let eQ : H ≃ₗ[ℚ] DirectSum ℕ HQ' := DirectSum.congrLinearEquiv fun k =>
      (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv
    let cupQ : LinearMap.BilinMap ℚ H H :=
      ((LinearMap.mul ℚ _).compr₂ eQ.symm.toLinearMap).compl₁₂ eQ.toLinearMap eQ.toLinearMap
    let cup : V →ₗ[ℂ] V →ₗ[ℂ] V := LinearMap.BilinMap.baseChange ℂ cupQ
    ∀ (s : Circle) x y,
      D.complexWeightAction s (cup x y) =
        cup (D.complexWeightAction s x) (D.complexWeightAction s y) := by
  intro X HQ H D V HQ' eQ cupQ cup
  letI : AlgebraicGeometry.Smooth Y.hom := SmoothOfRelativeDimension.smooth n Y.hom
  let HCL : ℕ → Type := fun k =>
    ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op X) : Type)
  let HPC : ℕ → Type := fun k =>
    (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)
  let β : V ≃ₗ[ℂ] DirectSum ℕ HCL :=
    (smoothProjectiveTotalBettiCoefficientComparison Y).1
  let hpq : ∀ p q : ℕ, Submodule ℂ (HCL (p + q)) := fun p q =>
    ⨅ (Z : Over (Spec (CommRingCat.of ℂ))) (i : Z ⟶ Y)
      (_ : IsOpenImmersion i.left) (_ : IsClosedImmersion i.left)
      (hI : AlgebraicGeometry.IsIntegral Z.left) (hS : AlgebraicGeometry.Smooth Z.hom)
      (_ : IsProjective Z.hom),
      letI := hI
      letI := hS
      let E := Fin (TopologicalSpace.dim Z.left) → ℂ
      letI : IsManifold (modelWithCornersSelf ℝ E) ∞ (ComplexPoint Z) :=
        IsManifold.restrictScalars ℝ
          (inferInstance : IsManifold (modelWithCornersSelf ℂ E) ∞ (ComplexPoint Z))
      let T := complexAnalytification.obj Z
      let e := (HomologicalComplex.homologyFunctor _ _ (p + q)).mapIso
        (HodgeAtoms.singularCochainULiftIso ℂ T).1.symm
      let piece : Submodule ℂ
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) (p + q)).obj
            (Opposite.op (TopCat.of (ComplexPoint Z))) : Type) :=
        (HodgeAtoms.deRhamClass (E := E) (ComplexPoint Z)).2 p q
      (piece.map e.hom.hom).comap
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) (p + q)).map
          (complexAnalytification.map i).op).hom
  have hDspec : ∀ pq : ℤ × ℤ,
      D.piece pq = Submodule.comap β.toLinearMap
        (if 0 ≤ pq.1 ∧ 0 ≤ pq.2 then
          (hpq pq.1.toNat pq.2.toNat).map
            (DirectSum.lof ℂ ℕ HCL (pq.1.toNat + pq.2.toNat))
        else ⊥) :=
    Classical.choose_spec (smoothProjectiveRealization Y (by infer_instance)).2.2
  -- The complex cup product on the lifted complex Betti groups, transported from the
  -- unlifted complex cup product.
  let eCtot : DirectSum ℕ HCL ≃ₗ[ℂ] DirectSum ℕ HPC :=
    DirectSum.congrLinearEquiv fun k =>
      (actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv
  let cupC : LinearMap.BilinMap ℂ (DirectSum ℕ HCL) (DirectSum ℕ HCL) :=
    ((LinearMap.mul ℂ _).compr₂ eCtot.symm.toLinearMap).compl₁₂
      eCtot.toLinearMap eCtot.toLinearMap
  -- Membership in an `hpq` piece gives membership in every clopen component piece.
  have hmemhpq : ∀ (u v : ℕ) (x : HCL (u + v)), x ∈ hpq u v →
      ∀ (Z : Over (Spec (CommRingCat.of ℂ))) (i : Z ⟶ Y)
        (_ : IsOpenImmersion i.left) (_ : IsClosedImmersion i.left)
        (hI : AlgebraicGeometry.IsIntegral Z.left) (hS : AlgebraicGeometry.Smooth Z.hom)
        (_ : IsProjective Z.hom),
      x ∈ letI := hI
        letI := hS
        let E := Fin (TopologicalSpace.dim Z.left) → ℂ
        letI : IsManifold (modelWithCornersSelf ℝ E) ∞ (ComplexPoint Z) :=
          IsManifold.restrictScalars ℝ
            (inferInstance : IsManifold (modelWithCornersSelf ℂ E) ∞ (ComplexPoint Z))
        let T := complexAnalytification.obj Z
        let e := (HomologicalComplex.homologyFunctor _ _ (u + v)).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ T).1.symm
        let piece : Submodule ℂ
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) (u + v)).obj
              (Opposite.op (TopCat.of (ComplexPoint Z))) : Type) :=
          (HodgeAtoms.deRhamClass (E := E) (ComplexPoint Z)).2 u v
        (piece.map e.hom.hom).comap
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
            (ModuleCat.of ℂ (ULift.{0} ℂ)) (u + v)).map
            (complexAnalytification.map i).op).hom := by
    intro u v x hx Z i ho hc hI hS hP
    exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp
      ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp
      ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp
      ((Submodule.mem_iInf _).mp hx Z) i) ho) hc) hI) hS) hP
  have heCof : ∀ (m : ℕ) (U : HCL m), eCtot (DirectSum.of HCL m U) =
      DirectSum.of HPC m
        ((actualComplexPointSingularCohomologyULiftIso Y ℂ m).toLinearEquiv U) := by
    intro m U
    show (DirectSum.congrLinearEquiv fun k =>
      (actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv)
      (DirectSum.of HCL m U) = _
    rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of]
    rfl
  have hULC : ∀ (m : ℕ) (w : HPC m),
      (actualComplexPointSingularCohomologyULiftIso Y ℂ m).toLinearEquiv
        ((actualComplexPointSingularCohomologyULiftIso Y ℂ m).symm.toLinearEquiv w) = w :=
    fun m w => (LinearEquiv.eq_symm_apply
      (actualComplexPointSingularCohomologyULiftIso Y ℂ m).toLinearEquiv).mp rfl
  have hsymmC : ∀ (m : ℕ) (w : HPC m), eCtot.symm (DirectSum.of HPC m w) =
      DirectSum.of HCL m
        ((actualComplexPointSingularCohomologyULiftIso Y ℂ m).symm.toLinearEquiv w) := by
    intro m w
    apply eCtot.injective
    rw [LinearEquiv.apply_symm_apply, heCof, hULC]
  have hmulC : ∀ (p q : ℕ) (U : HPC p) (W : HPC q),
      DirectSum.mulHom HPC (DirectSum.of HPC p U) (DirectSum.of HPC q W) =
        DirectSum.of HPC (p + q)
          (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
            (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
            (P := ModuleCat.of ℂ ℂ)
            (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
            p q (p + q) rfl U W) := by
    intro p q U W
    rw [DirectSum.mulHom_of_of]
    exact congrArg (DirectSum.of HPC (p + q)) (singularCohomology_gMul_eq X ℂ U W)
  have hcupC : ∀ (p q : ℕ) (A : HCL p) (B : HCL q),
      cupC (DirectSum.of HCL p A) (DirectSum.of HCL q B) =
        DirectSum.of HCL (p + q)
          ((actualComplexPointSingularCohomologyULiftIso Y ℂ (p + q)).symm.toLinearEquiv
            (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
              (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
              (P := ModuleCat.of ℂ ℂ)
              (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
              p q (p + q) rfl
              ((actualComplexPointSingularCohomologyULiftIso Y ℂ p).toLinearEquiv A)
              ((actualComplexPointSingularCohomologyULiftIso Y ℂ q).toLinearEquiv B))) := by
    intro p q A B
    show eCtot.symm (DirectSum.mulHom HPC (eCtot (DirectSum.of HCL p A))
      (eCtot (DirectSum.of HCL q B))) = _
    rw [heCof, heCof, hmulC p q
      ((actualComplexPointSingularCohomologyULiftIso Y ℂ p).toLinearEquiv A)
      ((actualComplexPointSingularCohomologyULiftIso Y ℂ q).toLinearEquiv B)]
    exact hsymmC _ _
  -- `β` intertwines the two cup products.
  have hInter : ∀ u v : V, β (cup u v) = cupC (β u) (β v) := by
    letI : ∀ m : ℕ, Module ℚ (HCL m) :=
      fun m => Module.compHom (HCL m) (algebraMap ℚ ℂ)
    let j : ∀ m : ℕ, HQ m →ₗ[ℚ] HCL m := fun m =>
      (@complexCoefficients.{0} (ComplexPoint Y) inferInstance m).1.1
    have hβf : ∀ (z : ℂ) (a : H), β (z ⊗ₜ[ℚ] a) =
        z • DirectSum.lmap j a :=
      fun z a => (smoothProjectiveTotalBettiCoefficientComparison Y).2 z a
    have heQof : ∀ (m : ℕ) (A : HQ m), eQ (DirectSum.of HQ m A) =
        DirectSum.of HQ' m ((actualComplexPointSingularCohomologyULiftIso Y ℚ m).toLinearEquiv A) := by
      intro m A
      show (DirectSum.congrLinearEquiv fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv)
        (DirectSum.of HQ m A) = _
      rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of]
      rfl
    have hULQ : ∀ (m : ℕ) (w : HQ' m),
        (actualComplexPointSingularCohomologyULiftIso Y ℚ m).toLinearEquiv
          ((actualComplexPointSingularCohomologyULiftIso Y ℚ m).symm.toLinearEquiv w) = w :=
      fun m w => (LinearEquiv.eq_symm_apply
        (actualComplexPointSingularCohomologyULiftIso Y ℚ m).toLinearEquiv).mp rfl
    have hsymmQ : ∀ (m : ℕ) (w : HQ' m), eQ.symm (DirectSum.of HQ' m w) =
        DirectSum.of HQ m
          ((actualComplexPointSingularCohomologyULiftIso Y ℚ m).symm.toLinearEquiv w) := by
      intro m w
      apply eQ.injective
      rw [LinearEquiv.apply_symm_apply, heQof, hULQ]
    have hmulQ : ∀ (p q : ℕ) (U : HQ' p) (W : HQ' q),
        DirectSum.mulHom HQ' (DirectSum.of HQ' p U) (DirectSum.of HQ' q W) =
          DirectSum.of HQ' (p + q)
            (X.singularCup ℚ (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ)
              (T := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ)
              (P := ModuleCat.of ℚ ℚ)
              (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
              p q (p + q) rfl U W) := by
      intro p q U W
      rw [DirectSum.mulHom_of_of]
      exact congrArg (DirectSum.of HQ' (p + q)) (singularCohomology_gMul_eq X ℚ U W)
    have hcupQ : ∀ (p q : ℕ) (A : HQ p) (B : HQ q),
        cupQ (DirectSum.of HQ p A) (DirectSum.of HQ q B) =
          DirectSum.of HQ (p + q)
            ((actualComplexPointSingularCohomologyULiftIso Y ℚ (p + q)).symm.toLinearEquiv
              (X.singularCup ℚ (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ)
                (T := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ)
                (P := ModuleCat.of ℚ ℚ)
                (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
                p q (p + q) rfl
                ((actualComplexPointSingularCohomologyULiftIso Y ℚ p).toLinearEquiv A)
                ((actualComplexPointSingularCohomologyULiftIso Y ℚ q).toLinearEquiv B))) := by
      intro p q A B
      show eQ.symm (DirectSum.mulHom HQ' (eQ (DirectSum.of HQ p A))
        (eQ (DirectSum.of HQ q B))) = _
      rw [heQof, heQof, hmulQ p q
        ((actualComplexPointSingularCohomologyULiftIso Y ℚ p).toLinearEquiv A)
        ((actualComplexPointSingularCohomologyULiftIso Y ℚ q).toLinearEquiv B)]
      exact hsymmQ _ _
    have keyOf : ∀ (p q : ℕ) (A : HQ p) (B : HQ q),
        DirectSum.lmap j (cupQ (DirectSum.of HQ p A) (DirectSum.of HQ q B)) =
          cupC (DirectSum.lmap j (DirectSum.of HQ p A))
            (DirectSum.lmap j (DirectSum.of HQ q B)) := by
      intro p q A B
      rw [hcupQ, DirectSum.lmap_of, DirectSum.lmap_of, DirectSum.lmap_of, hcupC]
      congr 1
      apply
        (actualComplexPointSingularCohomologyULiftIso Y ℂ (p + q)).toLinearEquiv.injective
      rw [hULC]
      exact cup_coefficient_change n Y p q A B
    have key1 : ∀ a b : H, DirectSum.lmap j (cupQ a b) =
        cupC (DirectSum.lmap j a) (DirectSum.lmap j b) := by
      intro a
      induction a using DirectSum.induction_on with
      | zero => intro b; simp
      | of p A =>
        intro b
        induction b using DirectSum.induction_on with
        | zero => simp
        | of q B => exact keyOf p q A B
        | add b₁ b₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | add a₁ a₂ ih₁ ih₂ =>
        intro b
        simp only [map_add, LinearMap.add_apply, ih₁ b, ih₂ b]
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul z a =>
      intro v
      induction v using TensorProduct.inductionOn with
      | tmul w b =>
        rw [LinearMap.BilinMap.baseChange_tmul, hβf (z * w) (cupQ a b),
          hβf z a, hβf w b, key1 a b,
          map_smul cupC z (DirectSum.lmap j a), LinearMap.smul_apply,
          map_smul (cupC (DirectSum.lmap j a)) w (DirectSum.lmap j b), smul_smul]
      | add v₁ v₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | add u₁ u₂ ih₁ ih₂ =>
      intro v
      simp only [map_add, LinearMap.add_apply, ih₁ v, ih₂ v]
  -- The `hpq` pieces are closed under the complex cup product.
  have hHpqCup : ∀ (p q r s : ℕ) (a : HCL (p + q)), a ∈ hpq p q →
      ∀ (b : HCL (r + s)), b ∈ hpq r s →
      Nat.add_add_add_comm p q r s ▸
        ((actualComplexPointSingularCohomologyULiftIso Y ℂ ((p + q) + (r + s))).symm.toLinearEquiv
          (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
            (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
            (P := ModuleCat.of ℂ ℂ)
            (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
            (p + q) (r + s) ((p + q) + (r + s)) rfl
            ((actualComplexPointSingularCohomologyULiftIso Y ℂ (p + q)).toLinearEquiv a)
            ((actualComplexPointSingularCohomologyULiftIso Y ℂ (r + s)).toLinearEquiv b))) ∈
        hpq (p + r) (q + s) := by
    intro p q r s a ha b hb
    refine (Submodule.mem_iInf _).mpr (fun Z => ?_)
    refine (Submodule.mem_iInf _).mpr (fun i => ?_)
    refine (Submodule.mem_iInf _).mpr (fun ho => ?_)
    refine (Submodule.mem_iInf _).mpr (fun hc => ?_)
    refine (Submodule.mem_iInf _).mpr (fun hI => ?_)
    refine (Submodule.mem_iInf _).mpr (fun hS => ?_)
    refine (Submodule.mem_iInf _).mpr (fun hP => ?_)
    letI := hI
    letI := hS
    letI := hP
    have haZ := hmemhpq p q a ha Z i ho hc hI hS hP
    have hbZ := hmemhpq r s b hb Z i ho hc hI hS hP
    dsimp only at haZ hbZ ⊢
    let TZ : TopCat := complexAnalytification.obj Z
    let f : TZ ⟶ X := complexAnalytification.map i
    let RL : ∀ m : ℕ, HCL m →ₗ[ℂ]
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) m).obj (Opposite.op TZ) : Type) :=
      fun m => ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) m).map f.op).hom
    let RP : ∀ m : ℕ, HPC m →ₗ[ℂ]
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) m).obj (Opposite.op TZ) : Type) :=
      fun m => ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) m).map f.op).hom
    let φZ : ∀ m : ℕ,
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) m).obj (Opposite.op TZ)) ≅
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) m).obj (Opposite.op TZ)) :=
      fun m => (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) m).mapIso
        (singularCochainULiftIso ℂ TZ).1
    let φY : ∀ m : ℕ,
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) m).obj (Opposite.op X)) ≅
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) m).obj (Opposite.op X)) :=
      fun m => (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) m).mapIso
        (singularCochainULiftIso ℂ X).1
    letI : ∀ m : ℕ, Module ℂ
        ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) m).obj (Opposite.op TZ)) := fun m =>
      inferInstanceAs (Module ℂ
        ↥((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) m).obj
          (TZ.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
            (ModuleCat.of ℂ (ULift.{0} ℂ)))))
    letI : ∀ m : ℕ, Module ℂ
        ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) m).obj (Opposite.op TZ)) := fun m =>
      inferInstanceAs (Module ℂ
        ↥((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) m).obj
          (TZ.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ))))
    have heφ : ∀ m : ℕ,
        (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) m).mapIso
          (singularCochainULiftIso ℂ TZ).1.symm = (φZ m).symm :=
      fun m => Functor.mapIso_symm _ _
    have hφYA : ∀ m : ℕ, (φY m).toLinearEquiv =
        (actualComplexPointSingularCohomologyULiftIso Y ℂ m).toLinearEquiv :=
      fun m => congrArg Iso.toLinearEquiv
        (actualComplexPointSingularCohomologyULiftIso_eq_mapIso Y ℂ m).symm
    have hnatφ : ∀ (m : ℕ) (u : HCL m),
        (φZ m).hom.hom (RL m u) = RP m ((φY m).hom.hom u) := by
      intro m u
      have h := (singularCochainULiftIso_naturality ℂ f).2 m
      have happ := congrArg (fun F => F.hom u) h
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
      exact happ
    have hcastRL : ∀ {m m' : ℕ} (h : m = m') (u : HCL m),
        RL m' (h ▸ u) = h ▸ RL m u := by
      intro m m' h u
      cases h
      rfl
    have hcastφZ : ∀ {m m' : ℕ} (h : m = m')
        (u : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) m).obj (Opposite.op TZ) : Type)),
        (φZ m').hom.hom (h ▸ u) = h ▸ (φZ m).hom.hom u := by
      intro m m' h u
      cases h
      rfl
    haveI : IsManifold 𝓘(ℂ, Fin (TopologicalSpace.dim Z.left) → ℂ) ω
        (ComplexPoint Z) := inferInstance
    haveI : IsManifold 𝓘(ℝ, Fin (TopologicalSpace.dim Z.left) → ℂ) ω
        (ComplexPoint Z) :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin (TopologicalSpace.dim Z.left) → ℂ) ω
          (ComplexPoint Z))
    haveI : IsManifold 𝓘(ℝ, Fin (TopologicalSpace.dim Z.left) → ℂ) ∞
        (ComplexPoint Z) :=
      IsManifold.of_le (n := ω) le_top
    obtain ⟨ua, hua, huaeq⟩ := haZ
    obtain ⟨ub, hub, hubeq⟩ := hbZ
    have ha'eq : (φZ (p + q)).hom.hom (RL (p + q) a) = ua := by
      show (φZ (p + q)).hom.hom
          (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
            (ModuleCat.of ℂ (ULift.{0} ℂ)) (p + q)).map
            (complexAnalytification.map i).op).hom a) = ua
      rw [← huaeq]
      erw [heφ (p + q)]
      erw [Iso.symm_hom, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id,
        ModuleCat.hom_id, LinearMap.id_apply]
    have hb'eq : (φZ (r + s)).hom.hom (RL (r + s) b) = ub := by
      show (φZ (r + s)).hom.hom
          (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
            (ModuleCat.of ℂ (ULift.{0} ℂ)) (r + s)).map
            (complexAnalytification.map i).op).hom b) = ub
      rw [← hubeq]
      erw [heφ (r + s)]
      erw [Iso.symm_hom, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id,
        ModuleCat.hom_id, LinearMap.id_apply]
    have ha'mem : (φZ (p + q)).hom.hom (RL (p + q) a) ∈
        (HodgeAtoms.deRhamClass (E := Fin (TopologicalSpace.dim Z.left) → ℂ)
          (ComplexPoint Z)).2 p q := by
      rw [ha'eq]
      exact hua
    have hb'mem : (φZ (r + s)).hom.hom (RL (r + s) b) ∈
        (HodgeAtoms.deRhamClass (E := Fin (TopologicalSpace.dim Z.left) → ℂ)
          (ComplexPoint Z)).2 r s := by
      rw [hb'eq]
      exact hub
    let cupZ' : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) ((p + q) + (r + s))).obj (Opposite.op TZ) : Type) :=
      (TopCat.of (ComplexPoint Z)).singularCup ℂ
        (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ) (T := ModuleCat.of ℂ ℂ)
        (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ) (P := ModuleCat.of ℂ ℂ)
        (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
        (p + q) (r + s) ((p + q) + (r + s)) rfl
        ((φZ (p + q)).hom.hom (RL (p + q) a))
        ((φZ (r + s)).hom.hom (RL (r + s) b))
    have hcupZ := cup_mem_deRhamHodge (ComplexPoint Z) p q r s
      ((φZ (p + q)).hom.hom (RL (p + q) a)) ha'mem
      ((φZ (r + s)).hom.hom (RL (r + s) b)) hb'mem
    have hULY : ∀ (m : ℕ) (w : HPC m),
        (actualComplexPointSingularCohomologyULiftIso Y ℂ m).toLinearEquiv
          ((actualComplexPointSingularCohomologyULiftIso Y ℂ m).symm.toLinearEquiv w) = w :=
      fun m w => (LinearEquiv.eq_symm_apply _).mp rfl
    have hφYcL : (φY ((p + q) + (r + s))).hom.hom
          ((actualComplexPointSingularCohomologyULiftIso Y ℂ ((p + q) + (r + s))).symm.toLinearEquiv
            (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
              (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
              (P := ModuleCat.of ℂ ℂ)
              (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
              (p + q) (r + s) ((p + q) + (r + s)) rfl
              ((actualComplexPointSingularCohomologyULiftIso Y ℂ (p + q)).toLinearEquiv a)
              ((actualComplexPointSingularCohomologyULiftIso Y ℂ (r + s)).toLinearEquiv b))) =
        X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ)
          (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
          (p + q) (r + s) ((p + q) + (r + s)) rfl
          ((φY (p + q)).hom.hom a) ((φY (r + s)).hom.hom b) := by
      simp only [← Iso.toLinearEquiv_apply, hφYA]
      rw [hULY]
    have hcupnat : RP ((p + q) + (r + s))
          (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
            (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
            (P := ModuleCat.of ℂ ℂ)
            (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
            (p + q) (r + s) ((p + q) + (r + s)) rfl
            ((φY (p + q)).hom.hom a) ((φY (r + s)).hom.hom b)) =
        (TopCat.of (ComplexPoint Z)).singularCup ℂ
          (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ) (T := ModuleCat.of ℂ ℂ)
          (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ) (P := ModuleCat.of ℂ ℂ)
          (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
          (p + q) (r + s) ((p + q) + (r + s)) rfl
          ((φZ (p + q)).hom.hom (RL (p + q) a))
          ((φZ (r + s)).hom.hom (RL (r + s) b)) := by
      rw [hnatφ (p + q) a, hnatφ (r + s) b]
      have h := TopCat.singularCup_naturality f ℂ
        (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
        (p + q) (r + s) ((p + q) + (r + s)) rfl
        ((φY (p + q)).hom.hom a) ((φY (r + s)).hom.hom b)
      exact h.symm
    have hφgoal : (φZ ((p + r) + (q + s))).hom.hom
          (RL ((p + r) + (q + s)) (Nat.add_add_add_comm p q r s ▸
            ((actualComplexPointSingularCohomologyULiftIso Y ℂ ((p + q) + (r + s))).symm.toLinearEquiv
              (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
                (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
                (P := ModuleCat.of ℂ ℂ)
                (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
                (p + q) (r + s) ((p + q) + (r + s)) rfl
                ((actualComplexPointSingularCohomologyULiftIso Y ℂ (p + q)).toLinearEquiv a)
                ((actualComplexPointSingularCohomologyULiftIso Y ℂ (r + s)).toLinearEquiv b))))) =
        Nat.add_add_add_comm p q r s ▸ cupZ' := by
      rw [hcastRL, hcastφZ]
      congr 1
      rw [hnatφ, hφYcL]
      exact hcupnat
    erw [Submodule.mem_comap]
    refine ⟨Nat.add_add_add_comm p q r s ▸ cupZ', hcupZ, ?_⟩
    apply (φZ ((p + r) + (q + s))).toLinearEquiv.injective
    simp only [Iso.toLinearEquiv_apply]
    erw [hφgoal, heφ ((p + r) + (q + s))]
    erw [Iso.toLinearEquiv_apply, Iso.symm_hom, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      Iso.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply]
    rfl
  -- The cup product of homogeneous classes is homogeneous of the summed bidegree.
  have hCupPieceNat : ∀ (p q r s : ℕ) (x : V),
      x ∈ D.piece ((p : ℤ), (q : ℤ)) → ∀ (y : V),
      y ∈ D.piece ((r : ℤ), (s : ℤ)) →
      cup x y ∈ D.piece ((p : ℤ) + (r : ℤ), (q : ℤ) + (s : ℤ)) := by
    intro p q r s x hx y hy
    have hx' : β x ∈ (hpq p q).map (DirectSum.lof ℂ ℕ HCL (p + q)) := by
      rw [hDspec] at hx
      simpa using hx
    have hy' : β y ∈ (hpq r s).map (DirectSum.lof ℂ ℕ HCL (r + s)) := by
      rw [hDspec] at hy
      simpa using hy
    have hlofcast : ∀ {m m' : ℕ} (h : m = m') (c : HCL m),
        DirectSum.lof ℂ ℕ HCL m' (h ▸ c) = DirectSum.of HCL m c := by
      intro m m' h c
      cases h
      rfl
    have hgoal : β (cup x y) ∈
        (hpq (p + r) (q + s)).map (DirectSum.lof ℂ ℕ HCL ((p + r) + (q + s))) := by
      obtain ⟨a, ha, hax⟩ := hx'
      obtain ⟨b, hb, hby⟩ := hy'
      rw [hInter, ← hax, ← hby, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
        hcupC (p + q) (r + s) a b]
      refine ⟨_, hHpqCup p q r s a ha b hb, ?_⟩
      rw [DirectSum.lof_eq_of]
      exact hlofcast _ _
    rw [hDspec]
    have hcond : 0 ≤ (p : ℤ) + (r : ℤ) ∧ 0 ≤ (q : ℤ) + (s : ℤ) :=
      ⟨add_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg r),
        add_nonneg (Int.natCast_nonneg q) (Int.natCast_nonneg s)⟩
    rw [if_pos hcond,
      show ((p : ℤ) + (r : ℤ)).toNat = p + r by omega,
      show ((q : ℤ) + (s : ℤ)).toNat = q + s by omega]
    exact hgoal
  -- The identity on homogeneous pieces.
  have hHom : ∀ (s : Circle) (pq rs : ℤ × ℤ) (x : V), x ∈ D.piece pq →
      ∀ (y : V), y ∈ D.piece rs →
      D.complexWeightAction s (cup x y) =
        cup (D.complexWeightAction s x) (D.complexWeightAction s y) := by
    intro s pq rs x hx y hy
    have hzero : ∀ (t : ℤ × ℤ) (z : V), z ∈ D.piece t →
        ¬(0 ≤ t.1 ∧ 0 ≤ t.2) → z = 0 := by
      intro t z hz ht
      rw [hDspec t] at hz
      simp only [ht, ite_false, Submodule.mem_comap, Submodule.mem_bot] at hz
      exact β.injective (by simpa using hz)
    by_cases hpq : 0 ≤ pq.1 ∧ 0 ≤ pq.2
    · by_cases hrs : 0 ≤ rs.1 ∧ 0 ≤ rs.2
      · obtain ⟨hp1, hp2⟩ := hpq
        obtain ⟨hr1, hr2⟩ := hrs
        have hx' : x ∈ D.piece ((pq.1.toNat : ℤ), (pq.2.toNat : ℤ)) := by
          simpa [Int.toNat_of_nonneg hp1, Int.toNat_of_nonneg hp2] using hx
        have hy' : y ∈ D.piece ((rs.1.toNat : ℤ), (rs.2.toNat : ℤ)) := by
          simpa [Int.toNat_of_nonneg hr1, Int.toNat_of_nonneg hr2] using hy
        have hcm := hCupPieceNat pq.1.toNat pq.2.toNat rs.1.toNat rs.2.toNat x hx' y hy'
        have hactcup := D.complexWeightAction_apply_of_mem s hcm
        have hactx := D.complexWeightAction_apply_of_mem s hx
        have hacty := D.complexWeightAction_apply_of_mem s hy
        have hs0 : (s : ℂ) ≠ 0 := by
          intro h
          have h1 := congrArg (fun z : ℂ => ‖z‖) h
          simp [Circle.norm_coe] at h1
        have hexp : ((pq.1.toNat : ℤ) + (rs.1.toNat : ℤ)) -
            ((pq.2.toNat : ℤ) + (rs.2.toNat : ℤ)) =
            (pq.1 - pq.2) + (rs.1 - rs.2) := by
          simp only [Int.toNat_of_nonneg hp1, Int.toNat_of_nonneg hp2,
            Int.toNat_of_nonneg hr1, Int.toNat_of_nonneg hr2]
          ring
        have hsmul : cup ((s : ℂ) ^ (pq.1 - pq.2) • x) ((s : ℂ) ^ (rs.1 - rs.2) • y) =
            ((s : ℂ) ^ (pq.1 - pq.2) * (s : ℂ) ^ (rs.1 - rs.2)) • cup x y := by
          rw [map_smul cup ((s : ℂ) ^ (pq.1 - pq.2)) x, LinearMap.smul_apply,
            map_smul (cup x) ((s : ℂ) ^ (rs.1 - rs.2)) y, smul_smul]
        rw [hactcup, hactx, hacty, hsmul]
        dsimp only
        rw [hexp, zpow_add₀ hs0]
      · have hy0 : y = 0 := hzero rs y hy hrs
        simp [hy0]
    · have hx0 : x = 0 := hzero pq x hx hpq
      simp [hx0]
  intro s x y
  have hxmem : x ∈ ⨆ pq, D.piece pq := by
    rw [D.isInternal.submodule_iSup_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction D.piece
    (motive := fun x => ∀ y, D.complexWeightAction s (cup x y) =
      cup (D.complexWeightAction s x) (D.complexWeightAction s y))
    hxmem (fun pq x hx => ?_) (by simp)
    (fun a b ha hb => by
      intro y
      simp only [map_add, LinearMap.add_apply, ha y, hb y]) y
  intro y
  have hymem : y ∈ ⨆ rs, D.piece rs := by
    rw [D.isInternal.submodule_iSup_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction D.piece
    (motive := fun y => D.complexWeightAction s (cup x y) =
      cup (D.complexWeightAction s x) (D.complexWeightAction s y))
    hymem (fun rs y hy => hHom s pq rs x hx y hy) (by simp)
    (fun a b ha hb => by simp only [map_add, ha, hb])

end HodgeAtoms

end
