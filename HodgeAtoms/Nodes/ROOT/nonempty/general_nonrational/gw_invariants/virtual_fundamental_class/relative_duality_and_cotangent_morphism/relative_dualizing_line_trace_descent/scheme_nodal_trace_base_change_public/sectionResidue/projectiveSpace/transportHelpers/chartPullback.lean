module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BaseChange
public import Mathlib.RingTheory.Regular.RegularSequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces

import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange
import TauCeti.AlgebraicGeometry.Descent.Affine
import StacksFrontier.AlgebraicGeometry.Flatness.QuotientBaseChange
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.RegularOpenIndependence
import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.CodimensionGysinRegularImmersion
import StacksFrontier.AlgebraicGeometry.Perfect.BaseChangeFour.ClosedImmersionBaseChangeOffImage

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open scoped TensorProduct

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

/-- Pulling back an affine Koszul chart of a section of projective space along an affine open base
change yields an affine open chart, a weakly regular pulled-back sequence, a quotient pullback
square isomorphic to the new base, and coordinate-open containment. -/
theorem exists_projectiveResidue_chartPullback
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    {R' M' : Type u} [CommRing R'] [AddCommGroup M'] [Module R' M']
    (b' : Module.Basis (ULift.{u} (Fin (n + 1))) R' M') (φ : R →+* R')
    (ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M')
    (hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
      HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)))
    (hψb : ∀ j, ψ (SymmetricAlgebra.ι R M (b j)) = SymmetricAlgebra.ι R' M' (b' j))
    (sqP : IsPullback (Proj.map ψ hψ) (projToSpec R' M') (projToSpec R M)
      (Spec.map (CommRingCat.ofHom φ)))
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))]
    (σ : Spec (CommRingCat.of R) ⟶ Proj (homogeneousSubmodule R M))
    (σ' : Spec (CommRingCat.of R') ⟶ Proj (homogeneousSubmodule R' M'))
    (sqσ : IsPullback (Spec.map (CommRingCat.ofHom φ)) σ' σ (Proj.map ψ hψ))
    (A₀ : CommRingCat.{u}) (g₀ : Fin n → A₀)
    (a₀ : Spec A₀ ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a₀]
    (k₀ : V[A₀, g₀] ⟶ Spec (CommRingCat.of R)) (sq₀ : IsPullback k₀ quot[A₀, g₀] σ a₀)
    (hg : RingTheory.Sequence.IsWeaklyRegular A₀ (List.ofFn g₀))
    (j : ULift.{u} (Fin (n + 1)))
    (hj : ∀ z, σ (Spec.map (CommRingCat.ofHom φ) z) ∈ Set.range a₀ ∧
        σ (Spec.map (CommRingCat.ofHom φ) z) ∈
          Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b j))) :
    ∃ (A : CommRingCat.{u}) (χ : A₀ →+* A)
      (hI : Ideal.span (Set.range (dotProductEquiv A₀ (Fin n) g₀)) ≤
        (Ideal.span (Set.range (dotProductEquiv A (Fin n) (χ ∘ g₀)))).comap χ)
      (a : Spec A ⟶ Proj (homogeneousSubmodule R' M')) (_ : IsOpenImmersion a)
      (_sqa : IsPullback a (Spec.map (CommRingCat.ofHom χ)) (Proj.map ψ hψ) a₀)
      (k : V[A, χ ∘ g₀] ⟶ Spec (CommRingCat.of R'))
      (_sq : IsPullback k quot[A, χ ∘ g₀] σ' a),
      (k ≫ Spec.map (CommRingCat.ofHom φ) =
        Spec.map (CommRingCat.ofHom (Ideal.quotientMap
          (Ideal.span (Set.range (dotProductEquiv A (Fin n) (χ ∘ g₀)))) χ hI)) ≫ k₀) ∧
      (∀ z, σ' z ∈ Proj.basicOpen (homogeneousSubmodule R' M') (SymmetricAlgebra.ι R' M' (b' j))) ∧
      IsIso k ∧ RingTheory.Sequence.IsWeaklyRegular A (List.ofFn (χ ∘ g₀)) := by
  let v : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R) := Spec.map (CommRingCat.ofHom φ)
  let h : Proj (homogeneousSubmodule R' M') ⟶ Proj (homogeneousSubmodule R M) := Proj.map ψ hψ
  have : IsOpenImmersion h :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqP.flip inferInstance
  let _ : Algebra R R' := φ.toAlgebra
  let α : R →+* A₀ := (Spec.preimage (a₀ ≫ projToSpec R M)).hom
  let _ : Algebra R A₀ := α.toAlgebra
  have hα : Spec.map (CommRingCat.ofHom (algebraMap R A₀)) = a₀ ≫ projToSpec R M :=
    Spec.map_preimage (a₀ ≫ projToSpec R M)
  let A : CommRingCat.{u} := CommRingCat.of (A₀ ⊗[R] R')
  let χ : A₀ →+* A := Algebra.TensorProduct.includeLeftRingHom
  let φ' : R' →+* A := (Algebra.TensorProduct.includeRight : R' →ₐ[R] A₀ ⊗[R] R').toRingHom
  have sqBase0 : IsPullback (Spec.map (CommRingCat.ofHom χ)) (Spec.map (CommRingCat.ofHom φ'))
      (Spec.map (CommRingCat.ofHom (algebraMap R A₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R A₀ R')
  have sqBase : IsPullback (Spec.map (CommRingCat.ofHom χ)) (Spec.map (CommRingCat.ofHom φ'))
      (a₀ ≫ projToSpec R M) v := by
    rw [← hα]
    exact sqBase0
  let a : Spec A ⟶ Proj (homogeneousSubmodule R' M') :=
    sqP.lift (Spec.map (CommRingCat.ofHom χ) ≫ a₀) (Spec.map (CommRingCat.ofHom φ'))
      (by rw [Category.assoc]; exact sqBase.w)
  have ha_h : a ≫ h = Spec.map (CommRingCat.ofHom χ) ≫ a₀ := sqP.lift_fst _ _ _
  have ha_p' : a ≫ projToSpec R' M' = Spec.map (CommRingCat.ofHom φ') := sqP.lift_snd _ _ _
  have sqa_top : IsPullback (Spec.map (CommRingCat.ofHom χ)) a a₀ h :=
    IsPullback.of_bot (v₁₁ := a) (v₁₂ := a₀) (by rw [ha_p']; exact sqBase) ha_h.symm sqP
  have sqa : IsPullback a (Spec.map (CommRingCat.ofHom χ)) h a₀ := sqa_top.flip
  have : IsOpenImmersion a :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqa.flip inferInstance
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom χ)) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqa inferInstance
  let g : Fin n → A := χ ∘ g₀
  have hχ_flat : χ.Flat :=
    Flat.SpecMap_iff.mp (inferInstance : Flat (Spec.map (CommRingCat.ofHom χ)))
  have hg' : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn g) :=
    Stacks.AlgebraicGeometry.isWeaklyRegular_ofFn_map_of_flat χ hχ_flat g₀ hg
  let I₀ : Ideal A₀ := Ideal.span (Set.range (dotProductEquiv A₀ (Fin n) g₀))
  let I : Ideal A := Ideal.span (Set.range (dotProductEquiv A (Fin n) g))
  have hsI : I = I₀.map χ := by
    dsimp only [I, I₀, g]
    rw [koszulSequenceIdeal_eq_functionalRange, koszulSequenceIdeal_eq_functionalRange]
    simp only [Ideal.map_ofList, List.map_ofFn]
  have hI : I₀ ≤ I.comap χ := hsI ▸ Ideal.le_comap_map
  let q : V[A, g] ⟶ V[A₀, g₀] := Spec.map (CommRingCat.ofHom (Ideal.quotientMap I χ hI))
  have sq0_aux : ∀ (J : Ideal A) (hJ : I₀ ≤ J.comap χ), J = I₀.map χ →
      IsPullback (Spec.map (CommRingCat.ofHom (Ideal.quotientMap J χ hJ)))
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I₀)))
        (Spec.map (CommRingCat.ofHom χ)) := by
    rintro J hJ rfl
    exact (Stacks.Flatness.isPullback_SpecMap_quotient (CommRingCat.ofHom χ) I₀).flip
  have sq0 : IsPullback q quot[A, g] quot[A₀, g₀] (Spec.map (CommRingCat.ofHom χ)) :=
    sq0_aux I hI hsI
  have sq1 : IsPullback (q ≫ k₀) quot[A, g] σ (Spec.map (CommRingCat.ofHom χ) ≫ a₀) :=
    sq0.paste_horiz sq₀
  let k : V[A, g] ⟶ Spec (CommRingCat.of R') :=
    sqσ.lift (q ≫ k₀) (quot[A, g] ≫ a) (by rw [sq1.w, Category.assoc, sqa.w])
  have ek : k ≫ v = q ≫ k₀ := sqσ.lift_fst _ _ _
  have hkσ' : k ≫ σ' = quot[A, g] ≫ a := sqσ.lift_snd _ _ _
  have sq : IsPullback k quot[A, g] σ' a := by
    refine IsPullback.of_right (h₁₂ := v) (h₂₂ := h) (v₁₃ := σ) ?_ hkσ' sqσ
    rw [ek, sqa.w]
    exact sq1
  have : IsOpenImmersion k :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  have hk_surj : Function.Surjective k := by
    intro z
    have hrange_a : Set.range (⇑a) = (⇑h) ⁻¹' Set.range (⇑a₀) :=
      Stacks.Cohomology.ClosedImmersionBaseChange.range_eq_preimage_range_of_isPullback sqa
    have hrange_k : Set.range (⇑k) = (⇑σ') ⁻¹' Set.range (⇑a) :=
      Stacks.Cohomology.ClosedImmersionBaseChange.range_eq_preimage_range_of_isPullback sq
    have hz_a : σ' z ∈ Set.range (⇑a) := by
      rw [hrange_a, Set.mem_preimage]
      have hsqz : h (σ' z) = σ (v z) :=
        congrArg (fun f : Spec (CommRingCat.of R') ⟶ Proj (homogeneousSubmodule R M) => f z)
          sqσ.w.symm
      rw [hsqz]
      exact (hj z).1
    have hz_k : z ∈ Set.range (⇑k) := by
      rw [hrange_k, Set.mem_preimage]
      exact hz_a
    exact hz_k
  have hk_iso : IsIso k := Stacks.Chow.isIso_of_isOpenImmersion_of_surjective k hk_surj
  have hj' : ∀ z, σ' z ∈ Proj.basicOpen (homogeneousSubmodule R' M') (SymmetricAlgebra.ι R' M' (b' j)) := by
    intro z
    have hpre : h ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b j)) =
        Proj.basicOpen (homogeneousSubmodule R' M') (SymmetricAlgebra.ι R' M' (b' j)) := by
      dsimp only [h]
      rw [Proj.map_preimage_basicOpen]
      exact congrArg (fun x => Proj.basicOpen (homogeneousSubmodule R' M') x) (hψb j)
    rw [← hpre]
    change h (σ' z) ∈ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b j))
    have hsqz : h (σ' z) = σ (v z) :=
      congrArg (fun f : Spec (CommRingCat.of R') ⟶ Proj (homogeneousSubmodule R M) => f z)
        sqσ.w.symm
    rw [hsqz]
    exact (hj z).2
  exact ⟨A, χ, hI, a, inferInstance, sqa, k, sq, ek, hj', hk_iso, hg'⟩

end HodgeAtoms
