module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

open AlgebraicGeometry CategoryTheory

/-- The analytic complex-point topology of a quasi-compact locally finite type complex scheme has
a countable open cover by second-countable subspaces. -/
@[blueprint "def.general_analytic_line_bundle_of_invertible_sheaf.finite_type_second_countable.finite_type_second_countable_countable_open_cover"]
lemma finiteTypeSecondCountableCountableOpenCover
    (Y : Over (Spec ↧ℂ)) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] :
    ∃ (ι : Type) (hι : Countable ι) (U : ι → Set (ComplexPoint Y)),
      (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = Set.univ ∧
        ∀ i, SecondCountableTopology (U i) := by
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  -- Cover `Y.left` by finitely many affine opens
  have hcover : (Set.univ : Set Y.left) ⊆ ⋃ i : Y.left.affineCover.I₀,
      ((Y.left.affineCover.f i).opensRange : Set Y.left) := by
    intro x _
    obtain ⟨i, y, hy⟩ := Y.left.affineCover.exists_eq x
    exact Set.mem_iUnion.mpr ⟨i, ⟨y, hy⟩⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun i : Y.left.affineCover.I₀ ↦
      ((Y.left.affineCover.f i).opensRange : Set Y.left))
    (fun i ↦ (Y.left.affineCover.f i).opensRange.isOpen)
    hcover
  refine ⟨s, inferInstance,
    fun i ↦ Point.overOpen (Y.left.affineCover.f i.1).opensRange, ?_, ?_, ?_⟩
  · intro i
    exact Point.isOpen_overOpen (X := Y) (Y.left.affineCover.f i.1).opensRange
  · ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hz : z.underlying ∈ ⋃ i ∈ s,
        ((Y.left.affineCover.f i).opensRange : Set Y.left) := hs trivial
    simp only [Set.mem_iUnion] at hz
    obtain ⟨i, hi, hzi⟩ := hz
    exact ⟨⟨i, hi⟩, hzi⟩
  · intro i
    let V : Y.left.Opens := (Y.left.affineCover.f i.1).opensRange
    have hV : IsAffineOpen V := isAffineOpen_opensRange (Y.left.affineCover.f i.1)
    let X : Over (Spec ↧ℂ) := ComplexPoint.openScheme Y V
    have : IsAffine X.left := hV
    have : LocallyOfFiniteType X.hom :=
      inferInstanceAs (LocallyOfFiniteType (V.ι ≫ Y.hom))
    let eOpen : ComplexPoint X ≃ₜ (Point.overOpen V : Set (ComplexPoint Y)) :=
      ComplexPoint.openHomeomorph Y V
    have : SecondCountableTopology (ComplexPoint X) := by
      let R : Type := Γ(X.left, ⊤)
      let fAlg : ℂ →+* R := ((Scheme.ΓSpecIso ↧ℂ).inv ≫ X.hom.appTop).hom
      let : Algebra ℂ R := fAlg.toAlgebra
      have hft : Algebra.FiniteType ℂ R := by
        have h1 : (X.hom.appLE ⊤ ⊤ le_top).hom.FiniteType :=
          LocallyOfFiniteType.finiteType_appLE X.hom
            (isAffineOpen_top (Spec ↧ℂ)) (isAffineOpen_top X.left) le_top
        have h1' : X.hom.appTop.hom.FiniteType := by
          have happ : (X.hom.appLE ⊤ ⊤ le_top).hom = X.hom.appTop.hom := by
            ext x
            simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
            rfl
          rwa [happ] at h1
        have h2 : ((Scheme.ΓSpecIso ↧ℂ).inv).hom.FiniteType :=
          RingHom.FiniteType.of_surjective _
            (Scheme.ΓSpecIso ↧ℂ).commRingCatIsoToRingEquiv.symm.surjective
        have h3 : fAlg.FiniteType := h1'.comp h2
        exact (RingHom.finiteType_algebraMap).mp h3
      have hcomm : X.left.isoSpec.hom ≫ ComplexPoint.affineSpecStructureMap R = X.hom := by
        have hnat := Scheme.isoSpec_hom_naturality X.hom
        change X.left.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso ↧ℂ).inv ≫ X.hom.appTop) = X.hom
        rw [Spec.map_comp, ← Category.assoc, hnat, Category.assoc]
        have hspec : (Spec ↧ℂ).isoSpec.hom ≫ Spec.map (Scheme.ΓSpecIso ↧ℂ).inv = 𝟙 (Spec ↧ℂ) := by
          rw [Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
        rw [hspec, Category.comp_id]
      let eIso : X ≅ Over.mk (ComplexPoint.affineSpecStructureMap R) :=
        Over.isoMk X.left.isoSpec hcomm
      let eHomeo : ComplexPoint X ≃ₜ
          ComplexPoint (Over.mk (ComplexPoint.affineSpecStructureMap R)) :=
        { toFun := Point.map eIso.hom
          invFun := Point.map eIso.inv
          left_inv := fun z ↦ by
            rw [← Point.map_comp_apply, Iso.hom_inv_id]
            exact Over.OverMorphism.ext (by simp [Point.map])
          right_inv := fun z ↦ by
            rw [← Point.map_comp_apply, Iso.inv_hom_id]
            exact Over.OverMorphism.ext (by simp [Point.map])
          continuous_toFun := Point.continuous_map eIso.hom
          continuous_invFun := Point.continuous_map eIso.inv }
      let eSpec := ComplexPoint.affineSpecHomeomorph R
      have : SecondCountableTopology (R →ₐ[ℂ] ℂ) := by
        obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
        let evalCoords : (R →ₐ[ℂ] ℂ) → (Fin n → ℂ) := fun φ j ↦ φ (g (MvPolynomial.X j))
        have hind : Topology.IsInducing evalCoords := by
          rw [Topology.isInducing_iff]
          apply le_antisymm
          · rw [← continuous_iff_le_induced]
            exact continuous_pi fun j ↦
              ComplexPoint.continuous_affineAlgebraHom_apply R (g (MvPolynomial.X j))
          · change TopologicalSpace.induced evalCoords inferInstance ≤
              TopologicalSpace.induced (fun φ : R →ₐ[ℂ] ℂ ↦ (φ : R → ℂ)) inferInstance
            rw [← @continuous_iff_le_induced (R →ₐ[ℂ] ℂ) (R → ℂ)
              (fun φ ↦ (φ : R → ℂ))
              (TopologicalSpace.induced evalCoords inferInstance) inferInstance]
            refine @continuous_pi (R →ₐ[ℂ] ℂ) R (fun _ ↦ ℂ)
              (TopologicalSpace.induced evalCoords inferInstance) _ _ fun r ↦ ?_
            obtain ⟨p, rfl⟩ := hg r
            have hpeq : (fun φ : R →ₐ[ℂ] ℂ ↦ φ (g p)) =
                (fun v : Fin n → ℂ ↦ MvPolynomial.eval v p) ∘ evalCoords := by
              funext φ
              simp only [Function.comp_apply]
              have hcomp : φ.comp g = MvPolynomial.aeval (evalCoords φ) := by
                apply MvPolynomial.algHom_ext
                intro j
                simp [evalCoords]
              exact congrArg (fun (ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) ↦ ψ p) hcomp
            rw [hpeq, @continuous_def (R →ₐ[ℂ] ℂ) ℂ
              (TopologicalSpace.induced evalCoords inferInstance) inferInstance]
            intro U hU
            exact ⟨(fun v : Fin n → ℂ ↦ MvPolynomial.eval v p) ⁻¹' U,
              p.continuous_eval.isOpen_preimage U hU, rfl⟩
        exact hind.secondCountableTopology
      exact (eHomeo.trans eSpec).isInducing.secondCountableTopology
    exact eOpen.symm.isInducing.secondCountableTopology
