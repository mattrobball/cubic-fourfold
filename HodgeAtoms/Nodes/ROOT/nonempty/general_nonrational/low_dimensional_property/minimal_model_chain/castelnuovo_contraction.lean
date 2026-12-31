module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.integral_curve_cartier
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Hironaka.Scheme.Smooth.AdaptedCoordinates
public import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_model_chain.castelnuovo_projective_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_model_chain.castelnuovo_contraction_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
import Hironaka.Algebra.Proj.BaseChange
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Castelnuovo contraction for a smooth connected projective surface over `ℂ`: an integral curve whose
normal line bundle becomes `𝒪_{ℙ¹}(-1)` under an isomorphism with the projective line contracts to a
`ℂ`-rational closed point, with the original surface the blow-up and the curve the scheme-theoretic
exceptional fibre. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_model_chain.castelnuovo_contraction"]
theorem HodgeAtoms.castelnuovo_contraction
    (S : Over (Spec ↧ℂ)) [ConnectedSpace S.left] [IsProjective S.hom]
    [SmoothOfRelativeDimension 2 S.hom]
    (E : Scheme) [AlgebraicGeometry.IsIntegral E]
    (i : E ⟶ S.left) [IsClosedImmersion i]
    (hE : topologicalKrullDim E = 1) :
    letI : Smooth S.hom := SmoothOfRelativeDimension.smooth (n := 2) (f := S.hom)
    let hSpec : IsLocallyNoetherian (Spec ↧ℂ) := inferInstance
    let hPresentation : LocallyOfFinitePresentation S.hom := inferInstance
    let hFiniteType : LocallyOfFiniteType S.hom :=
      (@LocallyOfFinitePresentation.iff_locallyOfFiniteType S.left (Spec ↧ℂ) S.hom hSpec).mp
        hPresentation
    letI : IsLocallyNoetherian S.left :=
      @LocallyOfFiniteType.isLocallyNoetherian S.left (Spec ↧ℂ) S.hom hFiniteType hSpec
    letI : ∀ x : S.left, IsRegularLocalRing (S.left.presheaf.stalk x) :=
      fun x => AlgebraicGeometry.isRegularLocalRing_stalk S.hom x
    letI : AlgebraicGeometry.IsIntegral S.left :=
      TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk S.left
    let A := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ
    let P1 := Proj A
    let p1 : P1 ⟶ Spec ↧ℂ :=
      Proj.toSpecZero A ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    let OE := HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
      i.ker (HodgeAtoms.integral_curve_cartier S E i hE)
    (∃ e : P1 ≅ E,
      e.hom ≫ i ≫ S.hom = p1 ∧
      Nonempty
        ((Scheme.Modules.pullback e.hom).obj
          ((Scheme.Modules.pullback i).obj OE.obj) ≅
          Proj.twistingSheaf A (-1 : ℤ))) →
    ∃ (S' : Over (Spec ↧ℂ)),
      AlgebraicGeometry.IsIntegral S'.left ∧ IsProjective S'.hom ∧
      SmoothOfRelativeDimension 2 S'.hom ∧
      ∃ (p : Spec ↧ℂ ⟶ S'.left),
        IsClosedImmersion p ∧ p ≫ S'.hom = 𝟙 _ ∧
        ∃ (π : S.left ⟶ S'.left),
          π ≫ S'.hom = S.hom ∧
          (∃ e' : S.left ≅
              (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
                S'.left p.ker).1,
            e'.hom ≫
              (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
                S'.left p.ker).2.1 = π) ∧
          i.ker = p.ker.comap π := by
  open Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry in
  intro _ _ _ _ _ _ _ hCurve
  have : Smooth S.hom := SmoothOfRelativeDimension.smooth (n := 2) (f := S.hom)
  have : IsLocallyNoetherian S.left := LocallyOfFiniteType.isLocallyNoetherian S.hom
  have : ∀ x : S.left, IsRegularLocalRing (S.left.presheaf.stalk x) :=
    fun x => AlgebraicGeometry.isRegularLocalRing_stalk S.hom x
  have : AlgebraicGeometry.IsIntegral S.left := isIntegral_of_connected_of_isRegularLocalRing_stalk S.left
  rcases hCurve with ⟨e, heBase, ⟨heNormal⟩⟩
  -- Helper 1: For any `n`, `Proj (MvPolynomial.homogeneousSubmodule (Fin n) ℂ)` is isomorphic
  -- over `Spec ↧ℂ` to `ℙ(Fin n; Spec ↧ℂ)`.
  let projToHC (n : ℕ) :
      Proj (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) ≅ ℙ(Fin n; Spec ↧ℂ) :=
    let : Algebra (ULift.{0} ℤ) ℂ := ULift.algebra' ℤ ℂ
    let a := Spec.map (CommRingCat.ofHom (algebraMap (ULift.{0} ℤ) ℂ))
    let b := Proj.projToSpec (Fin n) (ULift.{0} ℤ)
    let baseIso :
        pullback a b ≅
          pullback (terminal.from (Spec ↧ℂ))
            (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin n) (ULift.{0} ℤ)))) :=
      { hom := pullback.map a b _ _ (𝟙 _) (𝟙 _) (terminal.from _) (by subsingleton) (by subsingleton)
        inv := pullback.map _ _ a b (𝟙 _) (𝟙 _) (specULiftZIsTerminal.from _)
          (specULiftZIsTerminal.hom_ext _ _) (specULiftZIsTerminal.hom_ext _ _)
        hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc, a, b]
        inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc, a, b] }
    Proj.projBaseChangeIso (Fin n) (ULift.{0} ℤ) ℂ ≪≫ baseIso
  have hprojToHC_base (n : ℕ) :
      (projToHC n).hom ≫ ProjectiveSpace.toBase (Fin n) (Spec ↧ℂ) =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) := by
    dsimp only [projToHC, Iso.trans_hom, ProjectiveSpace.toBase]
    erw [Category.assoc, pullback.lift_fst, Category.comp_id, Proj.projBaseChangeIso_hom_fst]
    rw [Proj.toSpecCoeff_def]
    rfl
  -- Helper 2: Graded equivalence `Sym_ℂ(Fin n → ℂ) ≃+*ᵍ ℂ[X_0, ..., X_{n-1}]` and the
  -- induced `Proj` isomorphism over `Spec ↧ℂ`.
  let symToMvGraded (n : ℕ) :
      TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin n → ℂ) →+*ᵍ
        MvPolynomial.homogeneousSubmodule (Fin n) ℂ :=
    (MvPolynomial.symmetricPresentation ℂ (Fin n)).comp
      (_root_.SymmetricAlgebra.gradedMap ℂ (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin n)).symm.toLinearMap)
  let mvToSymGraded (n : ℕ) :
      MvPolynomial.homogeneousSubmodule (Fin n) ℂ →+*ᵍ
        TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin n → ℂ) :=
    { toRingHom := (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℂ (Fin n))).symm.toRingHom
      map_mem := fun {d p} hp => by
        have hcomp : (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℂ (Fin n))).symm p ∈
            TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin n → ℂ) d := by
          have hp' : p.IsHomogeneous d := hp
          refine Submodule.sum_mem _ fun s hs => ?_
          have hdeg : ∑ i ∈ s.support, s i = d := by
            simpa [Finsupp.weight_apply, Finsupp.sum] using
              hp' (by simpa [MvPolynomial.mem_support_iff] using hs)
          dsimp only
          rw [← Algebra.smul_def]
          refine Submodule.smul_mem _ _ ?_
          have hprod : ∀ (t : Finset (Fin n)),
              (∏ i ∈ t, (_root_.SymmetricAlgebra.ι ℂ (Fin n → ℂ) (Pi.basisFun ℂ (Fin n) i)) ^ s i) ∈
                TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin n → ℂ) (∑ i ∈ t, s i) := by
            intro t
            induction t using Finset.cons_induction with
            | empty =>
              simp only [Finset.prod_empty, Finset.sum_empty]
              exact SetLike.GradedOne.one_mem
            | cons a t ha ih =>
              rw [Finset.prod_cons, Finset.sum_cons]
              refine SetLike.GradedMul.mul_mem ?_ ih
              simpa [mul_one] using SetLike.pow_mem_graded (s a)
                (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ (Fin n → ℂ)
                  (Pi.basisFun ℂ (Fin n) a))
          rw [← hdeg]
          exact hprod s.support
        exact hcomp }
  have hsymMv_left (n : ℕ) : Function.LeftInverse (mvToSymGraded n) (symToMvGraded n) := fun x => by
    change (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℂ (Fin n))).symm
      (MvPolynomial.symmetricPresentation ℂ (Fin n)
        (_root_.SymmetricAlgebra.gradedMap ℂ
          (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin n)).symm.toLinearMap x)) = x
    suffices h : (MvPolynomial.symmetricPresentation ℂ (Fin n)).toRingHom.comp
        (_root_.SymmetricAlgebra.gradedMap ℂ
          (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin n)).symm.toLinearMap).toRingHom =
        (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℂ (Fin n))).toRingHom by
      have hx := RingHom.congr_fun h x
      change MvPolynomial.symmetricPresentation ℂ (Fin n)
        (_root_.SymmetricAlgebra.gradedMap ℂ
          (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin n)).symm.toLinearMap x) =
        SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℂ (Fin n)) x at hx
      rw [hx, AlgEquiv.symm_apply_apply]
    apply SymmetricAlgebra.ringHom_ext
    · ext c
      simp [MvPolynomial.symmetricPresentation_algebraMap]
    · intro v
      have hv : v = ∑ j : Fin n, v j • Pi.basisFun ℂ (Fin n) j := by
        ext j; simp [Pi.basisFun_apply, Pi.single_apply]
      rw [hv, map_sum]
      simp only [map_sum, RingHom.comp_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      change MvPolynomial.symmetricPresentation ℂ (Fin n)
        (_root_.SymmetricAlgebra.gradedMap ℂ
          (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin n)).symm.toLinearMap
          (_root_.SymmetricAlgebra.ι ℂ (Fin n → ℂ) (v j • Pi.basisFun ℂ (Fin n) j))) =
        SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℂ (Fin n))
          (_root_.SymmetricAlgebra.ι ℂ (Fin n → ℂ) (v j • Pi.basisFun ℂ (Fin n) j))
      rw [LinearMap.map_smul, Algebra.smul_def, map_mul, map_mul, map_mul]
      have hleft_c : MvPolynomial.symmetricPresentation ℂ (Fin n)
          (_root_.SymmetricAlgebra.gradedMap ℂ
            (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin n)).symm.toLinearMap
            (algebraMap ℂ (_root_.SymmetricAlgebra ℂ (Fin n → ℂ)) (v j))) =
          MvPolynomial.C (v j) := by
        simp [MvPolynomial.symmetricPresentation_algebraMap]
      have hleft_x : MvPolynomial.symmetricPresentation ℂ (Fin n)
          (_root_.SymmetricAlgebra.gradedMap ℂ
            (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin n)).symm.toLinearMap
            (_root_.SymmetricAlgebra.ι ℂ (Fin n → ℂ) (Pi.basisFun ℂ (Fin n) j))) =
          MvPolynomial.X j := by
        simp [MvPolynomial.symmetricPresentation_ι_single]
      rw [hleft_c, hleft_x, AlgEquiv.commutes, SymmetricAlgebra.equivMvPolynomial_ι_apply]
      rfl
  have hsymMv_right (n : ℕ) : Function.RightInverse (mvToSymGraded n) (symToMvGraded n) := fun p => by
    have h1 := hsymMv_left n (mvToSymGraded n p)
    exact (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℂ (Fin n))).symm.injective h1
  let projMvIsoSym (n : ℕ) :
      Proj (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) ≅
        Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin n → ℂ)) :=
    Proj.mapIso (symToMvGraded n) (mvToSymGraded n) (hsymMv_right n) (hsymMv_left n)
  have hprojMvIsoSym_base (n : ℕ) :
      (projMvIsoSym n).hom ≫ TauCeti.SymmetricAlgebra.projToSpec ℂ (Fin n → ℂ) =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) := by
    dsimp only [projMvIsoSym]
    rw [Proj.mapIso_hom, TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def]
    apply Proj.map_toSpecCoeff
    intro c
    apply Subtype.ext
    simp [symToMvGraded, MvPolynomial.symmetricPresentation_algebraMap]
  -- Step 1: Convert `IsProjective S.hom` into TauCeti's `S.left.IsProjectiveOver ℂ`.
  let : S.left.Over (Spec ↧ℂ) := ⟨S.hom⟩
  have hSproj : S.left.IsProjectiveOver ℂ := by
    obtain ⟨P⟩ := (inferInstance : IsProjective S.hom).nonempty_presentation
    let : IsClosedImmersion P.immersion := P.isClosedImmersion
    let fEmb : S.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) ℂ) :=
      P.immersion ≫ (projToHC (P.ambientDimension + 1)).inv
    have hfEmb_over : fEmb.IsOver (Spec ↧ℂ) := by
      refine ⟨?_⟩
      change P.immersion ≫ (projToHC (P.ambientDimension + 1)).inv ≫
        Proj.toSpecCoeff _ = S.hom
      rw [← hprojToHC_base, Iso.inv_hom_id_assoc, P.immersion_toBase]
    exact Scheme.IsProjectiveOver.of_isClosedImmersion ℂ fEmb
  -- Step 2: Convert the `ℂ`-curve hypothesis into TauCeti's
  -- `i.ker.TauCetiIsExceptionalCurveOfFirstKind`.
  have hCartHir : i.ker.IsEffectiveCartierIdeal := HodgeAtoms.integral_curve_cartier S E i hE
  have hCart : i.ker.IsEffectiveCartier := by
    apply (Scheme.IdealSheafData.isEffectiveCartier_iff i.ker).mpr
    intro x
    obtain ⟨U, hx, a, ha, hUa⟩ := hCartHir x
    exact ⟨U, hx, a,
      ((Commute.isRegular_iff (Commute.all _)).mp
        (isRegular_iff_mem_nonZeroDivisors.mpr ha)).isSMulRegular, hUa⟩
  let e_sub : E ≅ i.ker.subscheme := asIso i.toImage
  let e' : projectiveLine ℂ ≅ i.ker.subscheme := (projMvIsoSym 2).symm ≪≫ e ≪≫ e_sub
  have he'_comp : e'.hom ≫ i.ker.subschemeι = (projMvIsoSym 2).inv ≫ e.hom ≫ i := by
    change ((projMvIsoSym 2).inv ≫ e.hom ≫ i.toImage) ≫ i.ker.subschemeι = _
    rw [Category.assoc, Category.assoc, i.toImage_imageι]
  have he'_base : e'.hom ≫ i.ker.subschemeι ≫ S.hom = projectiveLine ℂ ↘ Spec ↧ℂ := by
    rw [← Category.assoc, he'_comp, Category.assoc, Category.assoc, heBase,
      TauCeti.SymmetricAlgebra.over_eq_projToSpec]
    have hinv : (projMvIsoSym 2).inv ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) =
        TauCeti.SymmetricAlgebra.projToSpec ℂ (Fin 2 → ℂ) := by
      rw [← hprojMvIsoSym_base 2, Iso.inv_hom_id_assoc]
    rw [← hinv, Proj.toSpecCoeff_def]
  have hExc : (Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind i.ker) := by
    refine ⟨hCart, ℂ, inferInstance, e', ?_⟩
    -- Identify `OE` with `hCart.toInvertibleSheaf.dual` via `sheafToModulesIso`.
    let OE := HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
      i.ker hCartHir
    have hOE_iso : hCart.toInvertibleSheaf.dual.obj ≅ OE.obj := by
      rw [InvertibleSheaf.dual_obj, hCart.toInvertibleSheaf_obj]
      exact SheafOfModules.dualIso (R := S.left.sheaf) (HodgeAtoms.sheafToModulesIso i.ker)
    -- Pull back `heNormal` along `(projMvIsoSym 2).inv` to get `pullback e' OE ≅ 𝒪_{ℙ¹}(-1)`.
    have hTwistPull :
        (Scheme.Modules.pullback (projMvIsoSym 2).inv).obj
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (-1 : ℤ)) ≅
          Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) (-1 : ℤ) := by
      have hsurj2 : Function.Surjective (symToMvGraded 2) := (hsymMv_right 2).surjective
      let hirr2 := HomogeneousIdeal.irrelevant_le_map_of_surjective (symToMvGraded 2) hsurj2
      let isoHom :
          (Scheme.Modules.pullback (projMvIsoSym 2).hom).obj
              (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) (-1 : ℤ)) ≅
            Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (-1 : ℤ) :=
        (Scheme.Modules.pullbackCongr (Proj.mapIso_hom (symToMvGraded 2) (mvToSymGraded 2)
          (hsymMv_right 2) (hsymMv_left 2))).app _ ≪≫
        asIso (Proj.pullbackTwistingSheafMap (symToMvGraded 2) hirr2 (-1 : ℤ))
      exact (Scheme.Modules.pullback (projMvIsoSym 2).inv).mapIso isoHom.symm ≪≫
        (Scheme.Modules.pullbackComp (projMvIsoSym 2).inv (projMvIsoSym 2).hom).app _ ≪≫
        (Scheme.Modules.pullbackCongr (projMvIsoSym 2).inv_hom_id).app _ ≪≫
        (Scheme.Modules.pullbackId _).app _
    let L_conorm : InvertibleSheaf (projectiveLine ℂ) :=
      (InvertibleSheaf.pullback (e'.hom ≫ i.ker.subschemeι)).obj hCart.toInvertibleSheaf
    let L_norm : InvertibleSheaf (projectiveLine ℂ) :=
      (InvertibleSheaf.pullback (e'.hom ≫ i.ker.subschemeι)).obj OE
    have hLnorm_iso : L_norm.obj ≅
        Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) (-1 : ℤ) := by
      have hpull : L_norm.obj ≅
          (Scheme.Modules.pullback (projMvIsoSym 2).inv).obj
            ((Scheme.Modules.pullback e.hom).obj ((Scheme.Modules.pullback i).obj OE.obj)) := by
        rw [InvertibleSheaf.pullback_obj_obj]
        exact (Scheme.Modules.pullbackCongr he'_comp).app OE.obj ≪≫
          ((Scheme.Modules.pullbackComp (projMvIsoSym 2).inv (e.hom ≫ i)).app OE.obj).symm ≪≫
          (Scheme.Modules.pullback (projMvIsoSym 2).inv).mapIso
            (((Scheme.Modules.pullbackComp e.hom i).app OE.obj).symm)
      exact hpull ≪≫ (Scheme.Modules.pullback (projMvIsoSym 2).inv).mapIso heNormal ≪≫ hTwistPull
    have hdeg_norm : L_norm.eulerDegree ℂ = -1 :=
      (projectiveLine.nonempty_iso_twistingSheaf_iff ℂ L_norm (-1)).mp ⟨hLnorm_iso⟩
    have hmk_inv : LineBundleClass.mk L_norm = (LineBundleClass.mk L_conorm)⁻¹ := by
      dsimp only [L_norm, L_conorm]
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
        ← LineBundleClass.pullback_inv]
      congr 1
      rw [LineBundleClass.inv_mk, LineBundleClass.mk_eq_mk_iff]
      exact ⟨hOE_iso.symm⟩
    have hdeg_conorm : L_conorm.eulerDegree ℂ = 1 := by
      have h := congrArg (LineBundleClass.eulerDegree ℂ) hmk_inv
      rw [LineBundleClass.eulerDegree_mk, projectiveLine.eulerDegree_inv,
        LineBundleClass.eulerDegree_mk, hdeg_norm] at h
      omega
    exact (projectiveLine.nonempty_iso_twistingSheaf_iff ℂ L_conorm 1).mpr hdeg_conorm
  -- Step 3: Apply `castelnuovo_projective_contraction` and `castelnuovo_contraction_blowup`.
  obtain ⟨Y, hYOver, hYProj, π, hπOver, hContr, _hMod, q, hq, _hcentre, hU, hfib⟩ :=
    HodgeAtoms.castelnuovo_projective_contraction (k := ℂ) S.left i.ker hExc
  have hπ_base : π ≫ (Y ↘ Spec ↧ℂ) = S.hom := hπOver.comp_over
  have : Smooth (π ≫ (Y ↘ Spec ↧ℂ)) := hπ_base.symm ▸ inferInstance
  obtain ⟨hYInt, _hregq, _hdimq, hYSmooth2, hBlowupIso⟩ :=
    HodgeAtoms.castelnuovo_contraction_blowup (Y ↘ Spec ↧ℂ) i.ker hExc π q hq hfib hU
  -- Step 4: Convert `Y.IsProjectiveOver ℂ` back to HodgeConjecture `IsProjective (Y ↘ Spec ↧ℂ)`.
  have hYHCProj : IsProjective (Y ↘ Spec ↧ℂ) := by
    obtain ⟨n, j, hjClosed, hjOver⟩ :=
      Scheme.IsProjectiveOver.exists_isClosedImmersion_pi (R := ℂ) (X := Y)
    let jHC : Y ⟶ ℙ(Fin (n + 2); Spec ↧ℂ) :=
      j ≫ (projMvIsoSym (n + 2)).inv ≫ (projToHC (n + 2)).hom
    have hjHC_base : jHC ≫ ProjectiveSpace.toBase (Fin (n + 2)) (Spec ↧ℂ) = Y ↘ Spec ↧ℂ := by
      dsimp only [jHC]
      rw [Category.assoc, Category.assoc, hprojToHC_base, ← hprojMvIsoSym_base (n + 2),
        Iso.inv_hom_id_assoc]
      exact hjOver.comp_over
    exact ⟨⟨ProjectiveSpace.Presentation.mk (n + 1) jHC hjHC_base⟩⟩
  -- Step 5: Construct the `ℂ`-rational closed point `p : Spec ↧ℂ ⟶ Y` as the image of a
  -- `ℂ`-point of `E ≅ ℙ¹_ℂ`.
  let x₀ : Spec ↧ℂ ⟶ projectiveLine ℂ := projectiveLine.polynomialPoint ℂ (RingHom.id ℂ) 0 (0 : ℂ)
  have hx₀_base : x₀ ≫ (projectiveLine ℂ ↘ Spec ↧ℂ) = 𝟙 (Spec ↧ℂ) := by
    have h := projectiveLine.polynomialPoint_over ℂ (RingHom.id ℂ) 0 (0 : ℂ)
    simpa [x₀] using h
  let p : Spec ↧ℂ ⟶ Y := x₀ ≫ e'.hom ≫ i.ker.subschemeι ≫ π
  have hp_base : p ≫ (Y ↘ Spec ↧ℂ) = 𝟙 (Spec ↧ℂ) := by
    dsimp only [p]
    rw [Category.assoc, Category.assoc, Category.assoc, hπ_base, he'_base, hx₀_base]
  have hp_closed : IsClosedImmersion p := by
    have : IsClosedImmersion (p ≫ (Y ↘ Spec ↧ℂ)) := by rw [hp_base]; infer_instance
    exact IsClosedImmersion.of_comp p (Y ↘ Spec ↧ℂ)
  have hp_ker : p.ker = (Y.fromSpecResidueField q).ker := by
    have hrange_p : Set.range p = {q} := by
      have huniq : ∀ z : Spec ↧ℂ, p z = q := fun z => by
        have hmemE : (e'.hom ≫ i.ker.subschemeι) (x₀ z) ∈ (i.ker.support : Set S.left) := by
          rw [← i.ker.range_subschemeι]
          exact ⟨e'.hom (x₀ z), rfl⟩
        have hmemI : p z ∈ ((Y.fromSpecResidueField q).ker.support : Set Y) := by
          have : (e'.hom ≫ i.ker.subschemeι) (x₀ z) ∈
              (((Y.fromSpecResidueField q).ker.comap π).support : Set S.left) := hfib.symm ▸ hmemE
          simpa [p, Scheme.IdealSheafData.support_comap] using this
        have hsupp : ((Y.fromSpecResidueField q).ker.support : Set Y) = {q} := by
          rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range,
            Scheme.range_fromSpecResidueField,
            Scheme.IdealSheafData.coe_support_vanishingIdeal]
          exact hq.closure_eq
        exact Set.mem_singleton_iff.mp (hsupp ▸ hmemI)
      exact Set.range_eq_singleton huniq
    rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range,
      Scheme.Hom.ker_eq_vanishingIdeal_closure_range, hrange_p,
      Scheme.range_fromSpecResidueField]
  let S' : Over (Spec ↧ℂ) := Over.mk (Y ↘ Spec ↧ℂ)
  refine ⟨S', hYInt, hYHCProj, hYSmooth2, p, hp_closed, hp_base, π, hπ_base, ?_, ?_⟩
  · rw [hp_ker]
    exact hBlowupIso
  · rw [hp_ker]
    exact hfib.symm
