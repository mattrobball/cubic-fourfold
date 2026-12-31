module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.d0_gen
import Mathlib.AlgebraicGeometry.Pullbacks
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.BaseChangeCohomologyFunctor
import Oka.RingTheory.MvPolynomial.HomogeneousLocalization

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MvPolynomial
open scoped AlgebraicGeometry MonObj TensorProduct
open _root_.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "D0" => π₂ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))


/-- The element `X₀ / X₀ = 1` of the degree-zero localization of `ℤ[X₀, X₁]` at `X₀`,
as a fraction with numerator and denominator both `X₀`. -/
noncomputable def plChartMkX0 : HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)) :=
  HomogeneousLocalization.Away.mk 𝒜
    ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X _ (0 : Fin 2))) 1
    (X (0 : Fin 2)) ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X _ (0 : Fin 2)))

/-- The fraction `X₀ / X₀` in the degree-zero localization is `1`. -/
theorem plChartMkX0_eq_one : plChartMkX0 = 1 := by
  have h : HomogeneousLocalization.val plChartMkX0 =
      HomogeneousLocalization.val (1 : HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) := by
    rw [plChartMkX0, HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one,
      localizationMkEqAlgebraMapMulInvSelfPow, pow_one,
      IsLocalization.Away.mul_invSelf]
  exact HomogeneousLocalization.val_injective
    (Submonoid.powers (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))) h

/-- The chart coordinate `X₁ / X₀` on the standard affine chart of `ℙ¹`. -/
noncomputable def plChartTA : HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)) :=
  HomogeneousLocalization.Away.mk 𝒜
    ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X _ (0 : Fin 2))) 1
    (X (1 : Fin 2)) ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X _ (1 : Fin 2)))

/-- The ungraded ring map `ℤ[X₀, X₁] → ℤ[X₀, X₁]₍₀₎` sending `X₀ ↦ 1` and `X₁ ↦ -X₁/X₀`:
the `t = -1` specialization of the scaling action on the chart. -/
noncomputable def plChartAwayNegPhi :
    MvPolynomial (Fin 2) (ULift.{0} ℤ) →+* HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)) :=
  eval₂Hom ((Int.castRingHom (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))).comp
      ULift.ringEquiv.toRingHom)
    (fun t => if t = (0 : Fin 2) then plChartMkX0 else -plChartTA)

theorem plChartAwayNegPhi_X0 : plChartAwayNegPhi (X (0 : Fin 2)) = plChartMkX0 := by
  simp [plChartAwayNegPhi]

theorem plChartAwayNegPhi_X1 : plChartAwayNegPhi (X (1 : Fin 2)) = -plChartTA := by
  simp [plChartAwayNegPhi]

theorem plChartAwayNegPhi_hf : IsUnit (plChartAwayNegPhi (X (0 : Fin 2))) := by
  rw [plChartAwayNegPhi_X0, plChartMkX0_eq_one]
  exact isUnit_one

/-- The `t = -1` specialization of the scaling action on the degree-zero localization:
`X₁ / X₀ ↦ -(X₁ / X₀)`. -/
noncomputable def plChartAwayNeg : HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)) →+*
    HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)) :=
  HomogeneousLocalization.Away.lift 𝒜 plChartAwayNegPhi plChartAwayNegPhi_hf

theorem plChartAwayNeg_TA : plChartAwayNeg plChartTA = -plChartTA := by
  have hf1 : ((plChartAwayNegPhi_hf.unit) : HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) = 1 := by
    rw [IsUnit.unit_spec, plChartAwayNegPhi_X0, plChartMkX0_eq_one]
  have hu : plChartAwayNegPhi_hf.unit = 1 := by
    apply Units.ext
    rw [hf1]
    rfl
  rw [plChartAwayNeg, plChartTA, HomogeneousLocalization.Away.lift_mk, plChartAwayNegPhi_X1, hu]
  simp only [pow_one, inv_one, Units.val_one, mul_one]
  rw [plChartTA]

theorem plChartHomFst : (PL).hom =
    pullback.fst (terminal.from S) (terminal.from (Proj 𝒜)) := rfl

/-- The standard chart of `ℙ¹` over `ℂ` is the fibre product of `S` with the standard
chart over `ℤ` over `Spec ℤ`. -/
noncomputable def plChartD0PullbackIso : (D0).toScheme ≅
    pullback (terminal.from S) ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫
      terminal.from (Proj 𝒜)) where
  hom := pullback.lift ((D0).ι ≫ (PL).hom) (π₂ ∣_ Proj.basicOpen 𝒜 (X (0 : Fin 2))) (by
    rw [← Category.assoc (π₂ ∣_ Proj.basicOpen 𝒜 (X (0 : Fin 2)))
        (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι (terminal.from (Proj 𝒜)),
      morphismRestrict_ι, Category.assoc ((D0).ι) (PL).hom (terminal.from S),
      plChartHomFst, pullback.condition,
      Category.assoc ((D0).ι) π₂ (terminal.from (Proj 𝒜))])
  inv := IsOpenImmersion.lift (D0).ι
    (pullback.lift (pullback.fst (terminal.from S)
        ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)))
      (pullback.snd (terminal.from S)
        ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) ≫
        (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι)
      (by simp only [Category.assoc, pullback.condition]))
    (by
      rintro _ ⟨p, rfl⟩
      rw [Scheme.Opens.range_ι]
      show π₂ (pullback.lift (pullback.fst (terminal.from S)
            ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)))
          (pullback.snd (terminal.from S)
            ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) ≫
            (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι) _ p) ∈ Proj.basicOpen 𝒜 (X (0 : Fin 2))
      rw [← Scheme.Hom.comp_apply, pullback.lift_snd, Scheme.Hom.comp_apply]
      have hmem : (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι
          (pullback.snd (terminal.from S)
            ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) p) ∈
          Set.range (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι := Set.mem_range_self _
      rw [Scheme.Opens.range_ι] at hmem
      exact hmem)
  hom_inv_id := by
    set innerM : pullback (terminal.from S)
        ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) ⟶ (PL).left :=
      pullback.lift (pullback.fst (terminal.from S)
        ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)))
      (pullback.snd (terminal.from S)
        ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) ≫
        (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι)
      (by simp only [Category.assoc, pullback.condition]) with hinnerMdef
    set homM := pullback.lift ((D0).ι ≫ (PL).hom)
      (π₂ ∣_ Proj.basicOpen 𝒜 (X (0 : Fin 2))) (by
        rw [← Category.assoc (π₂ ∣_ Proj.basicOpen 𝒜 (X (0 : Fin 2)))
            (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι (terminal.from (Proj 𝒜)),
          morphismRestrict_ι, Category.assoc ((D0).ι) (PL).hom (terminal.from S),
          plChartHomFst, pullback.condition,
          Category.assoc ((D0).ι) π₂ (terminal.from (Proj 𝒜))]) with hhomMdef
    set invM := IsOpenImmersion.lift (D0).ι innerM (by
      rintro _ ⟨p, rfl⟩
      rw [Scheme.Opens.range_ι]
      show π₂ (pullback.lift (pullback.fst (terminal.from S)
            ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)))
          (pullback.snd (terminal.from S)
            ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) ≫
            (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι) _ p) ∈ Proj.basicOpen 𝒜 (X (0 : Fin 2))
      rw [← Scheme.Hom.comp_apply, pullback.lift_snd, Scheme.Hom.comp_apply]
      have hmem : (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι
          (pullback.snd (terminal.from S)
            ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) p) ∈
          Set.range (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι := Set.mem_range_self _
      rw [Scheme.Opens.range_ι] at hmem
      exact hmem) with hinvMdef
    have hhom_fst : homM ≫ pullback.fst (terminal.from S)
          ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) =
        (D0).ι ≫ (PL).hom := by rw [hhomMdef]; exact pullback.lift_fst _ _ _
    have hhom_snd : homM ≫ pullback.snd (terminal.from S)
          ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) =
        π₂ ∣_ Proj.basicOpen 𝒜 (X (0 : Fin 2)) := by
      rw [hhomMdef]; exact pullback.lift_snd _ _ _
    have hinv_fac : invM ≫ (D0).ι = innerM := by
      rw [hinvMdef]; exact IsOpenImmersion.lift_fac _ _ _
    have hinner_fst : innerM ≫ pullback.fst (terminal.from S) (terminal.from (Proj 𝒜)) =
        pullback.fst (terminal.from S)
          ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) := by
      rw [hinnerMdef]; exact pullback.lift_fst _ _ _
    have hinner_snd : innerM ≫ pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) =
        pullback.snd (terminal.from S)
          ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) ≫
          (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι := by
      rw [hinnerMdef]; exact pullback.lift_snd _ _ _
    apply (cancel_mono (D0).ι).mp
    refine ((Category.assoc homM invM (D0).ι).trans ((congrArg (homM ≫ ·) hinv_fac).trans ?_)).trans
      (Category.id_comp _).symm
    apply pullback.hom_ext
    · exact (Category.assoc homM innerM _).trans ((congrArg (homM ≫ ·) hinner_fst).trans
        (hhom_fst.trans (congrArg ((D0).ι ≫ ·) plChartHomFst)))
    · exact (Category.assoc homM innerM _).trans ((congrArg (homM ≫ ·) hinner_snd).trans (by
        rw [← Category.assoc, hhom_snd, morphismRestrict_ι]))
  inv_hom_id := by
    set innerM : pullback (terminal.from S)
        ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) ⟶ (PL).left :=
      pullback.lift (pullback.fst (terminal.from S)
        ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)))
      (pullback.snd (terminal.from S)
        ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) ≫
        (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι)
      (by simp only [Category.assoc, pullback.condition]) with hinnerMdef
    set homM := pullback.lift ((D0).ι ≫ (PL).hom)
      (π₂ ∣_ Proj.basicOpen 𝒜 (X (0 : Fin 2))) (by
        rw [← Category.assoc (π₂ ∣_ Proj.basicOpen 𝒜 (X (0 : Fin 2)))
            (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι (terminal.from (Proj 𝒜)),
          morphismRestrict_ι, Category.assoc ((D0).ι) (PL).hom (terminal.from S),
          plChartHomFst, pullback.condition,
          Category.assoc ((D0).ι) π₂ (terminal.from (Proj 𝒜))]) with hhomMdef
    set invM := IsOpenImmersion.lift (D0).ι innerM (by
      rintro _ ⟨p, rfl⟩
      rw [Scheme.Opens.range_ι]
      show π₂ (pullback.lift (pullback.fst (terminal.from S)
            ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)))
          (pullback.snd (terminal.from S)
            ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) ≫
            (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι) _ p) ∈ Proj.basicOpen 𝒜 (X (0 : Fin 2))
      rw [← Scheme.Hom.comp_apply, pullback.lift_snd, Scheme.Hom.comp_apply]
      have hmem : (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι
          (pullback.snd (terminal.from S)
            ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) p) ∈
          Set.range (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι := Set.mem_range_self _
      rw [Scheme.Opens.range_ι] at hmem
      exact hmem) with hinvMdef
    have hhom_fst : homM ≫ pullback.fst (terminal.from S)
          ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) =
        (D0).ι ≫ (PL).hom := by rw [hhomMdef]; exact pullback.lift_fst _ _ _
    have hhom_snd : homM ≫ pullback.snd (terminal.from S)
          ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) =
        π₂ ∣_ Proj.basicOpen 𝒜 (X (0 : Fin 2)) := by
      rw [hhomMdef]; exact pullback.lift_snd _ _ _
    have hinv_fac : invM ≫ (D0).ι = innerM := by
      rw [hinvMdef]; exact IsOpenImmersion.lift_fac _ _ _
    have hinner_fst : innerM ≫ pullback.fst (terminal.from S) (terminal.from (Proj 𝒜)) =
        pullback.fst (terminal.from S)
          ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) := by
      rw [hinnerMdef]; exact pullback.lift_fst _ _ _
    have hinner_snd : innerM ≫ pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) =
        pullback.snd (terminal.from S)
          ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) ≫
          (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι := by
      rw [hinnerMdef]; exact pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · exact (Category.assoc invM homM _).trans ((congrArg (invM ≫ ·) hhom_fst).trans
        ((congrArg (invM ≫ ·) (congrArg ((D0).ι ≫ ·) plChartHomFst)).trans
          ((Category.assoc invM (D0).ι _).symm.trans
            ((congrArg (· ≫ pullback.fst (terminal.from S) (terminal.from (Proj 𝒜)))
              hinv_fac).trans (hinner_fst.trans (Category.id_comp _).symm)))))
    · apply (cancel_mono (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι).mp
      exact (Category.assoc (invM ≫ homM) _ _).trans ((Category.assoc invM homM _).trans
        ((congrArg (invM ≫ ·) (Category.assoc homM _ _).symm).trans
          ((congrArg (fun f => invM ≫ (f ≫ (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι)) hhom_snd).trans
            ((congrArg (invM ≫ ·) (morphismRestrict_ι π₂ (Proj.basicOpen 𝒜 (X (0 : Fin 2))))).trans
              (((Category.assoc invM (D0).ι π₂).symm.trans (congrArg (· ≫ π₂) hinv_fac)).trans
                (hinner_snd.trans (by rw [Category.id_comp])))))))

/-- The fibre product `S ×_{Spec ℤ} Spec(Away)` reparametrised with `Spec` maps. -/
noncomputable def plChartPullbackSpecIso :
    pullback (terminal.from S) ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫
        terminal.from (Proj 𝒜)) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℂ)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ
          (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))))) where
  hom := pullback.lift (pullback.fst (terminal.from S)
        ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)))
      (pullback.snd (terminal.from S)
        ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) ≫
        (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2)) (isHomogeneous_X _ (0 : Fin 2))
          Nat.zero_lt_one).hom)
      (specZIsTerminal.hom_ext _ _)
  inv := pullback.lift (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℂ)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ
          (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))))))
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℂ)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ
          (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))))) ≫
        (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2)) (isHomogeneous_X _ (0 : Fin 2))
          Nat.zero_lt_one).inv)
      (terminal.hom_ext _ _)
  hom_inv_id := by
    apply pullback.hom_ext <;> simp
  inv_hom_id := by
    apply pullback.hom_ext <;> simp

/-- The standard chart of `ℙ¹` over `ℂ` is `Spec (ℂ ⊗_ℤ ℤ[X₀,X₁]₍₀₎)`. -/
noncomputable def plChartD0Iso : (D0).toScheme ≅
    Spec (CommRingCat.of (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))) :=
  plChartD0PullbackIso ≪≫ plChartPullbackSpecIso ≪≫
    pullbackSpecIso ℤ ℂ (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))

theorem plChartImageTop : (D0).ι ''ᵁ ⊤ = D0 := by
  rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]

/-- Global sections on the standard chart of `ℙ¹` over `ℂ`, identified with
`ℂ ⊗_ℤ ℤ[X₀,X₁]₍₀₎`. -/
noncomputable def plChartPsi : (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) ≃+*
    Γ((PL).left, D0) :=
  (((Scheme.ΓSpecIso (CommRingCat.of
      (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))).symm ≪≫
    (show Γ(Spec (CommRingCat.of
        (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))), ⊤) ≅
      Γ((D0).toScheme, ⊤) from Scheme.Γ.mapIso plChartD0Iso.op) ≪≫
    ((D0).ι.appIso ⊤).symm ≪≫
    eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop))).commRingCatIsoToRingEquiv

/-- The `ℂ`-algebra structure on global sections of the standard chart, transported
from `ℂ ⊗_ℤ ℤ[X₀,X₁]₍₀₎`. -/
noncomputable instance plChartAlgebra : Algebra ℂ Γ((PL).left, D0) :=
  (plChartPsi.toRingHom.comp (algebraMap ℂ
    (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))).toAlgebra

/-- The identification of `ℂ ⊗_ℤ ℤ[X₀,X₁]₍₀₎` with global sections of the standard
chart, as `ℂ`-algebras. -/
noncomputable def plChartPsiAlgEquiv :
    (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) ≃ₐ[ℂ] Γ((PL).left, D0) :=
  AlgEquiv.ofCommutes plChartPsi (fun _ => rfl)

/-- The chart coordinate `s = X₁/X₀` as a global section on the standard chart of `ℙ¹`. -/
noncomputable def plChartS0 : Γ((PL).left, D0) :=
  plChartPsi (1 ⊗ₜ[ℤ] plChartTA)

theorem plChartPsiAlgEquiv_s0 :
    plChartPsiAlgEquiv (1 ⊗ₜ[ℤ] plChartTA) = plChartS0 := by
  simp [plChartPsiAlgEquiv, plChartS0]

/-- Every global section on the standard chart of `ℙ¹` is a polynomial over `ℂ` in
the chart coordinate `s = X₁/X₀`. -/
theorem plChartS0_aeval_surjective (d : Γ((PL).left, D0)) :
    ∃ p : Polynomial ℂ, d = Polynomial.aeval plChartS0 p := by
  obtain ⟨y, rfl⟩ := plChartPsiAlgEquiv.surjective d
  induction y using TensorProduct.inductionOn with
  | tmul c a =>
      obtain ⟨p, hp⟩ := awayGen a
      refine ⟨Polynomial.C c * p.map (algebraMap ℤ ℂ), ?_⟩
      have h1 : (1 : ℂ) ⊗ₜ[ℤ] a =
          Polynomial.aeval ((1 : ℂ) ⊗ₜ[ℤ] plChartTA) (p.map (algebraMap ℤ ℂ)) := by
        rw [hp, Polynomial.aeval_map_algebraMap, ← Algebra.TensorProduct.includeRight_apply,
          ← Polynomial.aeval_algHom_apply (Algebra.TensorProduct.includeRight (R := ℤ)
            (A := ℂ) (B := HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))]
        simp [plChartTA, Algebra.TensorProduct.includeRight_apply]
      have h2 : (c ⊗ₜ[ℤ] a) = algebraMap ℂ
            (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) c *
          ((1 : ℂ) ⊗ₜ[ℤ] a) := by
        rw [Algebra.TensorProduct.algebraMap_apply]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        exact Stacks.RingTheory.TorIndependence.tmul_eq_includeLeft_mul_includeRight c a
      rw [h2, h1]
      simp only [← plChartPsiAlgEquiv_s0, Polynomial.aeval_algHom_apply, map_mul,
        Polynomial.aeval_C, AlgEquiv.commutes]
  | add y₁ y₂ ih₁ ih₂ =>
      obtain ⟨p₁, hp₁⟩ := ih₁
      obtain ⟨p₂, hp₂⟩ := ih₂
      exact ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂, Polynomial.aeval_add]⟩

/-- The ring map `ℤ[X₀, X₁] → ℂ` for the endpoint `0`: `X₀ ↦ 1`, `X₁ ↦ 0`. -/
noncomputable def plChartFEps : MvPolynomial (Fin 2) (ULift.{0} ℤ) →+* Γ(S, ⊤) :=
  eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
    (fun t => if t = (0 : Fin 2) then 1 else 0)

theorem plChartFEps_hf : Ideal.map plChartFEps (HomogeneousIdeal.irrelevant 𝒜).toIdeal = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← show plChartFEps (X (0 : Fin 2)) = 1 from by simp [plChartFEps]]
  exact Ideal.mem_map_of_mem plChartFEps
    (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one (isHomogeneous_X _ (0 : Fin 2)))

/-- The endpoint `0` factored through the standard chart, as a map to `Spec` of the
degree-zero localization. -/
noncomputable def plChartFac : S ⟶ Spec ↧(HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) :=
  (Scheme.topIso S).inv ≫
    (Scheme.isoOfEq S (show (S).basicOpen (plChartFEps (X (0 : Fin 2))) = ⊤ by
      simp [plChartFEps, Scheme.basicOpen_one])).inv ≫
    Proj.toBasicOpenOfGlobalSections 𝒜 plChartFEps rfl Nat.zero_lt_one
      (isHomogeneous_X _ (0 : Fin 2)) ≫
    (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2)) (isHomogeneous_X _ (0 : Fin 2))
      Nat.zero_lt_one).hom

/-- The endpoint `0` sends the chart coordinate `X₁/X₀` to `0`. -/
theorem plChartFac_appTop_TA : plChartFac.appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of
      (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))).inv.hom plChartTA) = 0 := by
  simp only [plChartFac, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
    Proj.toBasicOpenOfGlobalSections]
  set φ : HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)) →+*
      Localization.Away (plChartFEps (X (0 : Fin 2))) :=
    (IsLocalization.map (Localization.Away (plChartFEps (X (0 : Fin 2)))) plChartFEps
    (show Submonoid.powers (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ)) ≤
      Submonoid.comap plChartFEps (Submonoid.powers (plChartFEps (X (0 : Fin 2)))) by
        rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers])).comp
      (algebraMap (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))
        (Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ)))) with hφdef
  have hφ0 : φ plChartTA = 0 := by
    rw [hφdef]
    simp only [RingHom.comp_apply]
    have h1 : HomogeneousLocalization.val plChartTA =
        Localization.mk (X (1 : Fin 2))
          (⟨(X (0 : Fin 2)) ^ 1, ⟨1, rfl⟩⟩ :
            ↥(Submonoid.powers (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ)))) :=
      HomogeneousLocalization.Away.val_mk 𝒜 1 _ _ _
    show IsLocalization.map _ plChartFEps _ (HomogeneousLocalization.val plChartTA) = 0
    rw [h1, Localization.mk_eq_mk', IsLocalization.map_mk']
    have hX1 : plChartFEps (X (1 : Fin 2)) = 0 := by simp [plChartFEps]
    rw [hX1, IsLocalization.mk'_eq_mul_mk'_one, map_zero, zero_mul]
  have hcancel : ∀ x : Γ(Spec ↧(HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))), ⊤),
      (Scheme.Hom.appTop (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2))
        (isHomogeneous_X _ (0 : Fin 2)) Nat.zero_lt_one).inv).hom
        ((Scheme.Hom.appTop (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2))
          (isHomogeneous_X _ (0 : Fin 2)) Nat.zero_lt_one).hom).hom x) = x := by
    intro x
    have hcomp : (Scheme.Hom.appTop (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2))
        (isHomogeneous_X _ (0 : Fin 2)) Nat.zero_lt_one).inv).hom.comp
        (Scheme.Hom.appTop (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2))
          (isHomogeneous_X _ (0 : Fin 2)) Nat.zero_lt_one).hom).hom =
        RingHom.id Γ(Spec ↧(HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))), ⊤) := by
      rw [← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
      rfl
    have hx := RingHom.congr_fun hcomp x
    simpa using hx
  rw [hcancel]
  have hnat : (Spec.map (CommRingCat.ofHom φ)).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of
        (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))).inv.hom plChartTA) =
      (Scheme.ΓSpecIso (CommRingCat.of
        (Localization.Away (plChartFEps (X (0 : Fin 2)))))).inv.hom (φ plChartTA) := by
    have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm) plChartTA
    simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] using h2
  rw [hnat, hφ0]
  simp

/-- The endpoint `0` of `ℙ¹` lies in the standard chart. -/
theorem plChartEndpointZeroPreimage :
    ⊤ ≤ (scalingActionEndpoint (B := S) (0 : Fin 2)).left ⁻¹ᵁ D0 := by
  intro x _
  have hpre : ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫ π₂) ⁻¹ᵁ
      Proj.basicOpen 𝒜 (X (0 : Fin 2)) = ⊤ := by
    rw [scalingActionEndpoint_preimage_basicOpen]
    simp [Scheme.basicOpen_one]
  have hx : x ∈ ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫ π₂) ⁻¹ᵁ
      Proj.basicOpen 𝒜 (X (0 : Fin 2)) := by
    rw [hpre]
    exact TopologicalSpace.Opens.mem_top x
  exact hx

/-- The endpoint `0` factored through the standard chart of `ℙ¹`. -/
noncomputable def plChartEndpoint : S ⟶ (D0).toScheme :=
  IsOpenImmersion.lift (D0).ι (scalingActionEndpoint (B := S) (0 : Fin 2)).left (by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hpre : ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫ π₂) ⁻¹ᵁ
        Proj.basicOpen 𝒜 (X (0 : Fin 2)) = ⊤ := by
      rw [scalingActionEndpoint_preimage_basicOpen]
      simp [Scheme.basicOpen_one]
    have hx : p ∈ ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫ π₂) ⁻¹ᵁ
        Proj.basicOpen 𝒜 (X (0 : Fin 2)) := by
      rw [hpre]
      exact TopologicalSpace.Opens.mem_top p
    exact hx)

theorem plChartEndpointIota : plChartEndpoint ≫ (D0).ι =
    (scalingActionEndpoint (B := S) (0 : Fin 2)).left :=
  IsOpenImmersion.lift_fac _ _ _

/-- The endpoint `0` sends the chart coordinate `s = X₁/X₀` to `0`. -/
theorem plChartEndpoint_appTop_s0 :
    plChartEndpoint.appTop.hom
      (plChartD0Iso.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of
        (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))).inv.hom
        (1 ⊗ₜ[ℤ] plChartTA))) = 0 := by
  have hεsec : (scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫ π₂ =
      Proj.fromOfGlobalSections 𝒜 plChartFEps plChartFEps_hf := by
    have hε : scalingActionEndpoint (B := S) (0 : Fin 2) =
        Over.homMk (pullback.lift (𝟙 S)
          (Proj.fromOfGlobalSections 𝒜 plChartFEps plChartFEps_hf)
          (terminal.hom_ext _ _)) (by exact pullback.lift_fst _ _ _) := by
      rw [scalingActionEndpoint]
      rfl
    rw [hε]
    change (pullback.lift (𝟙 S)
      (Proj.fromOfGlobalSections 𝒜 plChartFEps plChartFEps_hf) _) ≫ π₂ = _
    exact pullback.lift_snd _ _ _
  have hpre0 : Proj.fromOfGlobalSections 𝒜 plChartFEps plChartFEps_hf ⁻¹ᵁ
      Proj.basicOpen 𝒜 (X (0 : Fin 2)) = (S).basicOpen (plChartFEps (X (0 : Fin 2))) :=
    Proj.fromOfGlobalSections_preimage_basicOpen (X := S) 𝒜 plChartFEps plChartFEps_hf
      Nat.zero_lt_one (isHomogeneous_X _ (0 : Fin 2))
  have hpre1 : (S).basicOpen (plChartFEps (X (0 : Fin 2))) = ⊤ := by
    have h1 : plChartFEps (X (0 : Fin 2)) = 1 := by simp [plChartFEps]
    rw [h1]
    exact Scheme.basicOpen_one S
  have hstep : ((S).basicOpen (plChartFEps (X (0 : Fin 2)))).ι ≫
        Proj.fromOfGlobalSections 𝒜 plChartFEps plChartFEps_hf =
      Proj.toBasicOpenOfGlobalSections 𝒜 plChartFEps rfl Nat.zero_lt_one
        (isHomogeneous_X _ (0 : Fin 2)) ≫ (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι := by
    apply (cancel_epi (Scheme.isoOfEq S hpre0).hom).mp
    simp only [← Category.assoc, Scheme.isoOfEq_hom_ι,
      ← Proj.fromOfGlobalSections_morphismRestrict (X := S) 𝒜 plChartFEps plChartFEps_hf
        Nat.zero_lt_one (isHomogeneous_X _ (0 : Fin 2)), morphismRestrict_ι]
  have hkey : (Scheme.topIso S).hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫ π₂ =
      (Scheme.isoOfEq S hpre1).inv ≫
        Proj.toBasicOpenOfGlobalSections 𝒜 plChartFEps rfl Nat.zero_lt_one
          (isHomogeneous_X _ (0 : Fin 2)) ≫ (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι := by
    have hι : ((S).basicOpen (plChartFEps (X (0 : Fin 2)))).ι =
        (Scheme.isoOfEq S hpre1).hom ≫ (Scheme.topIso S).hom :=
      (Scheme.isoOfEq_hom_ι S hpre1).symm
    rw [← hstep, hι]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, hεsec]
  have hfacinv : plChartFac ≫
        (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2)) (isHomogeneous_X _ (0 : Fin 2))
          Nat.zero_lt_one).inv =
      (Scheme.topIso S).inv ≫ (Scheme.isoOfEq S hpre1).inv ≫
        Proj.toBasicOpenOfGlobalSections 𝒜 plChartFEps rfl Nat.zero_lt_one
          (isHomogeneous_X _ (0 : Fin 2)) := by
    show ((Scheme.topIso S).inv ≫ (Scheme.isoOfEq S hpre1).inv ≫
        Proj.toBasicOpenOfGlobalSections 𝒜 plChartFEps rfl Nat.zero_lt_one
          (isHomogeneous_X _ (0 : Fin 2)) ≫
        (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2)) (isHomogeneous_X _ (0 : Fin 2))
          Nat.zero_lt_one).hom) ≫
      (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2)) (isHomogeneous_X _ (0 : Fin 2))
        Nat.zero_lt_one).inv = _
    exact (Category.assoc _ _ _).trans
      ((congrArg ((Scheme.topIso S).inv ≫ (Scheme.isoOfEq S hpre1).inv ≫
          Proj.toBasicOpenOfGlobalSections 𝒜 plChartFEps rfl Nat.zero_lt_one
            (isHomogeneous_X _ (0 : Fin 2)) ≫ ·)
        (Iso.hom_inv_id (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2))
          (isHomogeneous_X _ (0 : Fin 2)) Nat.zero_lt_one))).trans
        (Category.comp_id ((Scheme.topIso S).inv ≫ (Scheme.isoOfEq S hpre1).inv ≫
          Proj.toBasicOpenOfGlobalSections 𝒜 plChartFEps rfl Nat.zero_lt_one
            (isHomogeneous_X _ (0 : Fin 2)))))
  have hfacU : plChartFac ≫
        (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2)) (isHomogeneous_X _ (0 : Fin 2))
          Nat.zero_lt_one).inv ≫ (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι =
      (scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫ π₂ := by
    calc plChartFac ≫
          (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2)) (isHomogeneous_X _ (0 : Fin 2))
            Nat.zero_lt_one).inv ≫ (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι
        = (plChartFac ≫
            (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2)) (isHomogeneous_X _ (0 : Fin 2))
              Nat.zero_lt_one).inv) ≫ (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι :=
          (Category.assoc _ _ _).symm
      _ = ((Scheme.topIso S).inv ≫ (Scheme.isoOfEq S hpre1).inv ≫
            Proj.toBasicOpenOfGlobalSections 𝒜 plChartFEps rfl Nat.zero_lt_one
              (isHomogeneous_X _ (0 : Fin 2))) ≫ (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι :=
          congrArg (· ≫ (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι) hfacinv
      _ = (Scheme.topIso S).inv ≫ (Scheme.isoOfEq S hpre1).inv ≫
            (Proj.toBasicOpenOfGlobalSections 𝒜 plChartFEps rfl Nat.zero_lt_one
              (isHomogeneous_X _ (0 : Fin 2)) ≫ (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι) :=
          Category.assoc _ _ _
      _ = (scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫ π₂ := by
          rw [← hkey]
          simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hm : plChartEndpoint ≫ plChartD0Iso.hom ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
        (B := HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))).toRingHom) = plChartFac := by
    have hχ : plChartD0Iso.hom ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
          (B := HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))).toRingHom) =
        (π₂ ∣_ Proj.basicOpen 𝒜 (X (0 : Fin 2))) ≫
          (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2)) (isHomogeneous_X _ (0 : Fin 2))
            Nat.zero_lt_one).hom := by
      calc plChartD0Iso.hom ≫
            Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
              (B := HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))).toRingHom)
          = plChartD0PullbackIso.hom ≫ plChartPullbackSpecIso.hom ≫
              ((pullbackSpecIso ℤ ℂ
                (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))).hom ≫
                Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
                  (B := HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))).toRingHom)) :=
            (congrArg (· ≫ Spec.map (CommRingCat.ofHom
                (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
                  (B := HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))).toRingHom))
              ((Iso.trans_hom plChartD0PullbackIso
                  (plChartPullbackSpecIso ≪≫ pullbackSpecIso ℤ ℂ
                    (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))).trans
                (congrArg (plChartD0PullbackIso.hom ≫ ·)
                  (Iso.trans_hom plChartPullbackSpecIso
                    (pullbackSpecIso ℤ ℂ
                      (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))))))).trans
              ((Category.assoc _ _ _).trans
                (congrArg (plChartD0PullbackIso.hom ≫ ·) (Category.assoc _ _ _)))
        _ = plChartD0PullbackIso.hom ≫ plChartPullbackSpecIso.hom ≫
              pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℂ)))
                (Spec.map (CommRingCat.ofHom (algebraMap ℤ
                  (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))))) :=
            congrArg (fun x => plChartD0PullbackIso.hom ≫ plChartPullbackSpecIso.hom ≫ x)
              (pullbackSpecIso_hom_snd ℤ ℂ
                (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))
        _ = plChartD0PullbackIso.hom ≫
              (pullback.snd (terminal.from S)
                ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) ≫
                (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2)) (isHomogeneous_X _ (0 : Fin 2))
                  Nat.zero_lt_one).hom) :=
            congrArg (plChartD0PullbackIso.hom ≫ ·) (pullback.lift_snd _ _ _)
        _ = (π₂ ∣_ Proj.basicOpen 𝒜 (X (0 : Fin 2))) ≫
              (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2)) (isHomogeneous_X _ (0 : Fin 2))
                Nat.zero_lt_one).hom :=
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫
              (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2)) (isHomogeneous_X _ (0 : Fin 2))
                Nat.zero_lt_one).hom) (pullback.lift_snd _ _ _))
    apply (cancel_mono (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2))
      (isHomogeneous_X _ (0 : Fin 2)) Nat.zero_lt_one).inv).mp
    calc (plChartEndpoint ≫ plChartD0Iso.hom ≫
          Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
            (B := HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))).toRingHom)) ≫
          (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2)) (isHomogeneous_X _ (0 : Fin 2))
            Nat.zero_lt_one).inv
        = plChartEndpoint ≫ (π₂ ∣_ Proj.basicOpen 𝒜 (X (0 : Fin 2))) :=
          (Category.assoc _ _ _).trans
            ((congrArg (plChartEndpoint ≫ ·) (congrArg (· ≫
                (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2)) (isHomogeneous_X _ (0 : Fin 2))
                  Nat.zero_lt_one).inv) hχ)).trans
              ((congrArg (plChartEndpoint ≫ ·) (Category.assoc _ _ _)).trans
                (congrArg (plChartEndpoint ≫ ·)
                  ((congrArg ((π₂ ∣_ Proj.basicOpen 𝒜 (X (0 : Fin 2))) ≫ ·)
                    (Iso.hom_inv_id (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2))
                      (isHomogeneous_X _ (0 : Fin 2)) Nat.zero_lt_one))).trans
                    (Category.comp_id _)))))
      _ = (Scheme.topIso S).inv ≫ (Scheme.isoOfEq S hpre1).inv ≫
            Proj.toBasicOpenOfGlobalSections 𝒜 plChartFEps rfl Nat.zero_lt_one
              (isHomogeneous_X _ (0 : Fin 2)) := by
          apply (cancel_mono (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι).mp
          exact ((Category.assoc _ _ _).trans
            ((congrArg (plChartEndpoint ≫ ·) (morphismRestrict_ι π₂ (Proj.basicOpen 𝒜 (X (0 : Fin 2))))).trans
              ((Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ π₂) plChartEndpointIota)))).trans
            (hfacU.symm.trans ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ (Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι) hfacinv)))
      _ = plChartFac ≫ (Proj.basicOpenIsoSpec 𝒜 (X (0 : Fin 2))
            (isHomogeneous_X _ (0 : Fin 2)) Nat.zero_lt_one).inv := hfacinv.symm
  have hnat : (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
          (B := HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))).toRingHom)).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of
        (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))).inv.hom plChartTA) =
      (Scheme.ΓSpecIso (CommRingCat.of
        (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))).inv.hom
        (1 ⊗ₜ[ℤ] plChartTA) := by
    have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
          (B := HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))).toRingHom)).symm) plChartTA
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h2
    rw [show (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
        (B := HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))).toRingHom plChartTA =
        1 ⊗ₜ[ℤ] plChartTA from Algebra.TensorProduct.includeRight_apply plChartTA] at h2
    exact h2
  calc plChartEndpoint.appTop.hom
        (plChartD0Iso.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of
          (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))).inv.hom
          (1 ⊗ₜ[ℤ] plChartTA)))
      = (plChartEndpoint ≫ plChartD0Iso.hom).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of
            (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))).inv.hom
            (1 ⊗ₜ[ℤ] plChartTA)) := by
        simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
    _ = ((plChartEndpoint ≫ plChartD0Iso.hom) ≫
          Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
            (B := HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))).toRingHom)).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of
            (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))).inv.hom plChartTA) := by
        rw [← hnat]
        simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
    _ = plChartFac.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))).inv.hom plChartTA) :=
        congrArg (fun f => f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))).inv.hom plChartTA)) hm
    _ = 0 := plChartFac_appTop_TA

/-- The `t = -1` specialization of the scaling action on the degree-zero localization,
as a `ℤ`-algebra map. -/
noncomputable def plChartAwayNegAlg :
    HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)) →ₐ[ℤ]
      HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)) :=
  AlgHom.mk' plChartAwayNeg (fun n x => by simp [Algebra.smul_def, map_mul])

/-- The `t = -1` specialization of the scaling action on `ℂ ⊗_ℤ ℤ[X₀,X₁]₍₀₎`. -/
noncomputable def plChartNuTensor :
    (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) →ₐ[ℂ]
      (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) :=
  AlgHom.mk' (Algebra.TensorProduct.map (AlgHom.id ℤ ℂ) plChartAwayNegAlg).toRingHom (by
    intro c x
    simp [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.map_tmul])

/-- The `t = -1` specialization of the scaling action on global sections of the
standard chart of `ℙ¹`. -/
noncomputable def plChartNu : Γ((PL).left, D0) →ₐ[ℂ] Γ((PL).left, D0) :=
  plChartPsiAlgEquiv.toAlgHom.comp (plChartNuTensor.comp
    plChartPsiAlgEquiv.symm.toAlgHom)

/-- The `t = -1` specialization negates the chart coordinate `s = X₁/X₀`. -/
theorem plChartNu_s0 : plChartNu plChartS0 = -plChartS0 := by
  have h1 : plChartPsiAlgEquiv.symm plChartS0 = 1 ⊗ₜ[ℤ] plChartTA := by
    simp [← plChartPsiAlgEquiv_s0]
  have h2 : plChartNuTensor (1 ⊗ₜ[ℤ] plChartTA) = -(1 ⊗ₜ[ℤ] plChartTA) := by
    simp [plChartNuTensor, plChartAwayNegAlg, plChartAwayNeg_TA]
    exact TensorProduct.tmul_neg (1 : ℂ) plChartTA
  simp only [plChartNu, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    h1, h2, map_neg, plChartPsiAlgEquiv_s0]

/-- The algebra map for the transported `ℂ`-algebra structure on sections of the
standard chart is `Ψ` composed with the tensor product algebra map. -/
theorem plChartAlgebraMapPsi (c : ℂ) :
    @algebraMap ℂ Γ((PL).left, D0) _ _ plChartAlgebra c =
      plChartPsi (algebraMap ℂ (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) c) :=
  rfl

/-- `Ψ` sends the tensor product algebra map to the structure algebra map:
the identification of sections of the standard chart is over `ℂ`. -/
theorem plChartPsi_algebraMap_struct (c : ℂ) :
    plChartPsi (algebraMap ℂ (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) c) =
      ((PL).hom.appLE ⊤ D0 le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) := by
  have hχS : plChartD0Iso.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ
        (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))) = (D0).ι ≫ (PL).hom := by
    have halg : algebraMap ℂ (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) =
        Algebra.TensorProduct.includeLeftRingHom (R := ℤ) (A := ℂ)
          (B := HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) := by
      ext x
      show algebraMap ℂ (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) x =
        x ⊗ₜ[ℤ] (1 : HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))
      simp [Algebra.TensorProduct.algebraMap_apply]
    calc plChartD0Iso.hom ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ
            (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))))
        = plChartD0PullbackIso.hom ≫ plChartPullbackSpecIso.hom ≫
            ((pullbackSpecIso ℤ ℂ
              (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))).hom ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ
                (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))))) := by
          rw [plChartD0Iso]
          simp only [Iso.trans_hom, Category.assoc]
      _ = plChartD0PullbackIso.hom ≫ plChartPullbackSpecIso.hom ≫
            pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℂ)))
              (Spec.map (CommRingCat.ofHom (algebraMap ℤ
                (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))))) :=
          congrArg (fun x => plChartD0PullbackIso.hom ≫ plChartPullbackSpecIso.hom ≫ x)
            (by rw [halg]; exact pullbackSpecIso_hom_fst ℤ ℂ (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))
      _ = plChartD0PullbackIso.hom ≫
            (pullback.fst (terminal.from S)
              ((Proj.basicOpen 𝒜 (X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜))) :=
          congrArg (plChartD0PullbackIso.hom ≫ ·) (pullback.lift_fst _ _ _)
      _ = (D0).ι ≫ (PL).hom := pullback.lift_fst _ _ _
  have hinj : Function.Injective
      ((eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm) ≪≫
        ((D0).ι.appIso ⊤)).hom).hom :=
    Function.LeftInverse.injective
      (g := ((eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm) ≪≫
        ((D0).ι.appIso ⊤)).inv).hom) (fun x => by
      have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Iso.hom_inv_id (eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm) ≪≫
          ((D0).ι.appIso ⊤)))) x
      simpa only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.comp_apply,
        RingHom.id_apply] using h)
  have hnat2 : (Scheme.ΓSpecIso (CommRingCat.of
        (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))).inv.hom
      (algebraMap ℂ (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) c) =
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ
        (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))))).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) := by
    have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ
        (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))))).symm) c
    simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] using h2.symm
  have heq : eqToHom ((congrArg (fun U => Γ((PL).left, U)) plChartImageTop).trans
        (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm)) =
      𝟙 Γ((PL).left, (D0).ι ''ᵁ ⊤) := eqToHom_refl _ _
  apply hinj
  calc ((eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm) ≪≫
          ((D0).ι.appIso ⊤)).hom).hom
        (plChartPsi (algebraMap ℂ (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) c))
      = plChartD0Iso.hom.appTop.hom
          ((Spec.map (CommRingCat.ofHom (algebraMap ℂ
            (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))))).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) := by
        show ((eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm) ≪≫
            ((D0).ι.appIso ⊤)).hom).hom
          ((((Scheme.ΓSpecIso (CommRingCat.of
              (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))).symm ≪≫
            Scheme.Γ.mapIso plChartD0Iso.op ≪≫
            ((D0).ι.appIso ⊤).symm ≪≫
            eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop)).hom).hom
            (algebraMap ℂ (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) c)) = _
        simp only [Iso.trans_hom, Scheme.Γ.mapIso_hom, Iso.symm_hom, Iso.op_hom,
          Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
          Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl, hnat2]
        have key : ((Scheme.Γ.mapIso plChartD0Iso.op ≪≫ ((D0).ι.appIso ⊤).symm ≪≫
              eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop)).hom ≫
            (eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm) ≪≫
              ((D0).ι.appIso ⊤)).hom) = (Scheme.Γ.mapIso plChartD0Iso.op).hom := by
          have hpair : ∀ y : Γ((PL).left, (D0).ι ''ᵁ ⊤),
              (eqToHom (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm)).hom
                ((eqToHom (congrArg (fun U => Γ((PL).left, U)) plChartImageTop)).hom y) = y := by
            intro y
            refine (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
              (eqToHom_trans (congrArg (fun U => Γ((PL).left, U)) plChartImageTop)
                (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm))) y).trans ?_
            simpa only [CommRingCat.hom_id, RingHom.id_apply] using
              RingHom.congr_fun (congrArg CommRingCat.Hom.hom heq) y
          have hinv : ∀ z : Γ((D0).toScheme, ⊤), ((D0).ι.appIso ⊤).hom.hom
              (((D0).ι.appIso ⊤).symm.hom.hom z) = z := by
            intro z
            simpa only [CommRingCat.hom_comp, RingHom.comp_apply, Iso.symm_hom,
              CommRingCat.hom_id, RingHom.id_apply] using
              RingHom.congr_fun (congrArg CommRingCat.Hom.hom
                (Iso.inv_hom_id ((D0).ι.appIso ⊤))) z
          ext x
          show ((D0).ι.appIso ⊤).hom.hom
              ((eqToHom (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm)).hom
                ((eqToHom (congrArg (fun U => Γ((PL).left, U)) plChartImageTop)).hom
                  (((D0).ι.appIso ⊤).symm.hom.hom ((Scheme.Γ.mapIso plChartD0Iso.op).hom.hom x)))) =
            (Scheme.Γ.mapIso plChartD0Iso.op).hom.hom x
          exact (congrArg ((D0).ι.appIso ⊤).hom.hom (hpair _)).trans (hinv _)
        have hy := RingHom.congr_fun (congrArg CommRingCat.Hom.hom key)
          ((Spec.map (CommRingCat.ofHom (algebraMap ℂ
            (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2)))))).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))
        simp only [CommRingCat.hom_comp, RingHom.comp_apply, Scheme.Γ.mapIso_hom, Iso.op_hom] at hy
        exact hy.trans rfl
    _ = ((eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm) ≪≫
          ((D0).ι.appIso ⊤)).hom).hom
          (((PL).hom.appLE ⊤ D0 le_top).hom
            ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) :=
        (congrArg (fun f => f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))
          hχS).trans (by
          have hnat : ∀ z : Γ((PL).left, ⊤), ((D0).ι.appIso ⊤).hom.hom
              ((PL).left.presheaf.map (homOfLE le_top).op z) = (D0).ι.appTop.hom z := by
            intro z
            have step3 : ∀ (e' : (⊤ : (D0).toScheme.Opens) ≤ (D0).ι ⁻¹ᵁ ⊤)
                (w : Γ((PL).left, ⊤)),
                ((D0).ι.appLE ⊤ ⊤ e').hom w = (D0).ι.appTop.hom w := by
              intro e' w
              have hid : (homOfLE e').op =
                  𝟙 (Opposite.op (⊤ : (D0).toScheme.Opens)) := Subsingleton.elim _ _
              show ((D0).toScheme.presheaf.map (homOfLE e').op).hom
                  ((D0).ι.appTop.hom w) = (D0).ι.appTop.hom w
              refine (congrArg (fun m => ((D0).toScheme.presheaf.map m).hom
                ((D0).ι.appTop.hom w)) hid).trans ?_
              simp only [CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_apply]
            have step1 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
              ((D0).ι.appIso_hom' ⊤)) ((PL).left.presheaf.map (homOfLE le_top).op z)
            have step2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
              (Scheme.Hom.map_appLE (f := (D0).ι)
                (e := (Scheme.Hom.preimage_image_eq (D0).ι ⊤).ge)
                (i := (homOfLE le_top).op))) z
            exact step1.trans (step2.trans (step3 _ z))
          have hcast : ∀ (U V : (PL).left.Opens) (h : U = V) (w : Γ((PL).left, ⊤)),
              (eqToHom (congrArg (fun U => Γ((PL).left, U)) h.symm)).hom
                ((PL).left.presheaf.map (homOfLE le_top).op w) =
              (PL).left.presheaf.map (homOfLE le_top).op w := by
            intro U V h w
            cases h
            rfl
          have hnatm : (PL).left.presheaf.map (homOfLE le_top).op ≫ ((D0).ι.appIso ⊤).hom =
              (D0).ι.appTop := by
            ext z
            exact hnat z
          have hcastm : (PL).left.presheaf.map (homOfLE le_top).op ≫
                (eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm)).hom =
              (PL).left.presheaf.map (homOfLE le_top).op := by
            ext z
            simp only [CommRingCat.hom_comp, RingHom.comp_apply, eqToIso.hom]
            exact hcast _ _ plChartImageTop z
          have key2 : ((D0).ι ≫ (PL).hom).appTop =
              ((PL).hom.appLE ⊤ D0 le_top) ≫
                (eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm) ≪≫
                  ((D0).ι.appIso ⊤)).hom := by
            ext w
            show (D0).ι.appTop.hom ((PL).hom.appTop.hom w) =
              ((D0).ι.appIso ⊤).hom.hom
                ((eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm)).hom.hom
                  (((PL).hom.appLE ⊤ D0 le_top).hom w))
            rw [← hnat]
            show ((D0).ι.appIso ⊤).hom.hom
                ((PL).left.presheaf.map (homOfLE le_top).op ((PL).hom.appTop.hom w)) =
              ((D0).ι.appIso ⊤).hom.hom
                ((eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm)).hom.hom
                  ((PL).left.presheaf.map (homOfLE le_top).op ((PL).hom.appTop.hom w)))
            exact congrArg _ (hcast _ _ plChartImageTop _).symm
          have hy := RingHom.congr_fun (congrArg CommRingCat.Hom.hom key2)
            ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)
          simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hy
          exact hy)

theorem plChartPsiAlgEquiv_apply
    (x : ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) :
    plChartPsiAlgEquiv x = plChartPsi x :=
  AlgEquiv.ofCommutes_apply plChartPsi (fun _ => rfl) x

/-- Restricting sections on the standard chart to the chart scheme undoes the
identification `plChartPsi`: the result is the chart ring element pulled back
along the chart isomorphism. -/
theorem plChartRestrictPsi_apply
    (x : ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) :
    ((eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm) ≪≫
        ((D0).ι.appIso ⊤)).hom).hom (plChartPsi x) =
      plChartD0Iso.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of
        (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))).inv.hom x) := by
  have heq : eqToHom ((congrArg (fun U => Γ((PL).left, U)) plChartImageTop).trans
      (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm)) =
      𝟙 Γ((PL).left, (D0).ι ''ᵁ ⊤) := eqToHom_refl _ _
  have hpair : ∀ y : Γ((PL).left, (D0).ι ''ᵁ ⊤),
      (eqToHom (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm)).hom
        ((eqToHom (congrArg (fun U => Γ((PL).left, U)) plChartImageTop)).hom y) = y := by
    intro y
    refine (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (eqToHom_trans (congrArg (fun U => Γ((PL).left, U)) plChartImageTop)
        (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm))) y).trans ?_
    simpa only [CommRingCat.hom_id, RingHom.id_apply] using
      RingHom.congr_fun (congrArg CommRingCat.Hom.hom heq) y
  have hinv : ∀ z : Γ((D0).toScheme, ⊤), ((D0).ι.appIso ⊤).hom.hom
      (((D0).ι.appIso ⊤).symm.hom.hom z) = z := by
    intro z
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply, Iso.symm_hom,
      CommRingCat.hom_id, RingHom.id_apply] using
      RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Iso.inv_hom_id ((D0).ι.appIso ⊤))) z
  have key : ((Scheme.Γ.mapIso plChartD0Iso.op ≪≫ ((D0).ι.appIso ⊤).symm ≪≫
        eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop)).hom ≫
      (eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm) ≪≫
        ((D0).ι.appIso ⊤)).hom) = (Scheme.Γ.mapIso plChartD0Iso.op).hom := by
    ext y
    show ((D0).ι.appIso ⊤).hom.hom
        ((eqToHom (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm)).hom
          ((eqToHom (congrArg (fun U => Γ((PL).left, U)) plChartImageTop)).hom
            (((D0).ι.appIso ⊤).symm.hom.hom
              ((Scheme.Γ.mapIso plChartD0Iso.op).hom.hom y)))) =
      (Scheme.Γ.mapIso plChartD0Iso.op).hom.hom y
    exact (congrArg ((D0).ι.appIso ⊤).hom.hom (hpair _)).trans (hinv _)
  have hy := RingHom.congr_fun (congrArg CommRingCat.Hom.hom key)
    ((Scheme.ΓSpecIso (CommRingCat.of
      (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))).symm.hom.hom x)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, Scheme.Γ.mapIso_hom, Iso.op_hom,
    Iso.symm_hom] at hy
  show ((eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm) ≪≫
          ((D0).ι.appIso ⊤)).hom).hom
        ((((Scheme.ΓSpecIso (CommRingCat.of
            (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))).symm ≪≫
          Scheme.Γ.mapIso plChartD0Iso.op ≪≫
          ((D0).ι.appIso ⊤).symm ≪≫
          eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop)).hom).hom x) = _
  simp only [Iso.trans_hom, CommRingCat.hom_comp, RingHom.comp_apply,
    Scheme.Γ.mapIso_hom, Iso.op_hom, Iso.symm_hom]
  exact hy.trans rfl

end HodgeAtoms