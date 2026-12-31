module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
public import TauCeti.RingTheory.Ideal.AssociatedGraded.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps
public import TauCeti.RingTheory.ReesAlgebra.AssociatedGraded
import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.BaseChange

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

/-- The semilinear map from the sections of `I.toModules` over `U` to the conormal module
`J ⧸ J²`, over the quotient map `Γ(X, U) → Γ(X, U) ⧸ J`: it sends a section to the conormal
class of the corresponding element of `J`. -/
noncomputable def HodgeAtoms.blowupChartCotangentSemilinear
    {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    Γ(I.toModules, U) →ₛₗ[(algebraMap Γ(X, U) (Γ(X, U) ⧸ I.ideal U) :
      Γ(X, U) →+* Γ(X, U) ⧸ I.ideal U)] (I.ideal U).Cotangent :=
  { toFun := fun m => (I.ideal U).toCotangent (I.toModulesSectionsEquiv U m)
    map_add' := fun m₁ m₂ => by simp
    map_smul' := fun a m => by
      simp only [map_smul]
      exact (IsScalarTower.algebraMap_smul (Γ(X, U) ⧸ I.ideal U) a
        ((I.ideal U).toCotangent (I.toModulesSectionsEquiv U m))).symm }

/-- The graded map from the Rees algebra of `J = I(U)` to the associated graded ring of `J`,
sending a monomial `c tⁿ` to its class in degree `n`. -/
noncomputable def HodgeAtoms.blowupChartReesGraded
    {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    reesAlgebra.grading (I.ideal U) →+*ᵍ Ideal.AssociatedGraded.grade (I.ideal U) :=
  { toRingHom := (reesAlgebra.toAssociatedGraded (I.ideal U)).toRingHom
    map_mem := by
      intro n x hx
      obtain ⟨c, hc, he⟩ := reesAlgebra.mem_grading_iff_exists.mp hx
      have hx' : x ∈ reesAlgebra.grade (I.ideal U) n :=
        reesAlgebra.mem_grade_iff.mpr ⟨c, hc, he.symm⟩
      change reesAlgebra.toAssociatedGraded (I.ideal U) x ∈ Ideal.AssociatedGraded.grade (I.ideal U) n
      rw [← reesAlgebra.gradedToAssociatedGraded_apply]
      exact (reesAlgebra.gradedToAssociatedGraded (I.ideal U)).map_mem hx' }

/-- The graded refinement of the canonical map `Sym_{A ⧸ J}(J ⧸ J²) → gr_J(A)`, where
`A = Γ(X, U)` and `J = I(U)`. -/
noncomputable def HodgeAtoms.blowupChartConormalGraded
    {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    SymmetricAlgebra.grading (Γ(X, U) ⧸ I.ideal U) (I.ideal U).Cotangent →+*ᵍ
      Ideal.AssociatedGraded.grade (I.ideal U) :=
  { toRingHom := (Ideal.AssociatedGraded.symmetricAlgebraHom (I.ideal U)).toRingHom
    map_mem := by
      intro n x hx
      have hx' : x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule
          (Γ(X, U) ⧸ I.ideal U) (I.ideal U).Cotangent n := hx
      show Ideal.AssociatedGraded.symmetricAlgebraHom (I.ideal U) x ∈
        Ideal.AssociatedGraded.grade (I.ideal U) n
      rw [Ideal.AssociatedGraded.symmetricAlgebraHom_of_mem_homogeneousSubmodule hx']
      exact Ideal.AssociatedGraded.of_mem_grade n _ }

/-- The extension of Hironaka's graded map defining `blowUpChart U` from `Γ(X, U)` to
`Γ(X, U) ⧸ I(U)`: the base change of the symmetric-algebra grading along the quotient map,
followed by the coefficient inclusion of the Rees algebra grading. -/
noncomputable def HodgeAtoms.blowupChartBaseChangedGraded
    {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    (fun n ↦ ((SymmetricAlgebra.grading Γ(X, U) Γ(I.toModules, U)) n).baseChange
      (Γ(X, U) ⧸ I.ideal U)) →+*ᵍ
    (fun n ↦ ((reesAlgebra.grading (I.ideal U)) n).baseChange (Γ(X, U) ⧸ I.ideal U)) :=
  TauCeti.GradedAlgebra.baseChangeLift _
    ((TauCeti.GradedAlgebra.baseChangeMap _ _).comp (I.symToRees U)) (by
      intro a
      change TauCeti.GradedAlgebra.baseChangeMap (Γ(X, U) ⧸ I.ideal U)
        (reesAlgebra.grading (I.ideal U))
        (I.symToRees U (algebraMap _ _ a)) = _
      rw [I.symToRees_algebraMap]
      simp only [TauCeti.GradedAlgebra.baseChangeMap_apply]
      exact (Algebra.TensorProduct.tmul_one_eq_one_tmul a).symm)

/-- The base-changed graded chart map is the base-change lift of the coefficient inclusion
composed with `symToRees`. -/
theorem HodgeAtoms.blowupChartBaseChangedGraded_eq
    {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    HodgeAtoms.blowupChartBaseChangedGraded I U =
      TauCeti.GradedAlgebra.baseChangeLift
        (SymmetricAlgebra.grading Γ(X, U) Γ(I.toModules, U))
        ((TauCeti.GradedAlgebra.baseChangeMap (Γ(X, U) ⧸ I.ideal U)
          (reesAlgebra.grading (I.ideal U))).comp (I.symToRees U)) (by
          intro a
          change TauCeti.GradedAlgebra.baseChangeMap (Γ(X, U) ⧸ I.ideal U)
            (reesAlgebra.grading (I.ideal U))
            (I.symToRees U (algebraMap _ _ a)) = _
          rw [I.symToRees_algebraMap]
          simp only [TauCeti.GradedAlgebra.baseChangeMap_apply]
          exact (Algebra.TensorProduct.tmul_one_eq_one_tmul a).symm) := by
  simp only [HodgeAtoms.blowupChartBaseChangedGraded]

/-- The canonical identification of the base change of the symmetric algebra of the sections
of `I.toModules` with the symmetric algebra of the conormal module, as graded maps over
`Γ(X, U) ⧸ I(U)`. -/
noncomputable def HodgeAtoms.blowupChartSymTransport
    {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    (fun n ↦ ((SymmetricAlgebra.grading Γ(X, U) Γ(I.toModules, U)) n).baseChange
      (Γ(X, U) ⧸ I.ideal U)) →+*ᵍ
    SymmetricAlgebra.grading (Γ(X, U) ⧸ I.ideal U) (I.ideal U).Cotangent :=
  TauCeti.GradedAlgebra.baseChangeLift _
    (SymmetricAlgebra.hironakaGradedMap _
      (HodgeAtoms.blowupChartCotangentSemilinear I U)) (by
      intro a
      show SymmetricAlgebra.lift
          (SymmetricAlgebra.ιₛₗ (algebraMap Γ(X, U) (Γ(X, U) ⧸ I.ideal U))
            (HodgeAtoms.blowupChartCotangentSemilinear I U))
          (algebraMap _ _ a) = _
      exact AlgHom.commutes _ a)

/-- The canonical identification of the base change of the Rees algebra to `Γ(X, U) ⧸ I(U)`
with the associated graded ring, as graded maps. -/
noncomputable def HodgeAtoms.blowupChartReesTransport
    {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    (fun n ↦ ((reesAlgebra.grading (I.ideal U)) n).baseChange (Γ(X, U) ⧸ I.ideal U)) →+*ᵍ
    Ideal.AssociatedGraded.grade (I.ideal U) :=
  TauCeti.GradedAlgebra.baseChangeLift _ (HodgeAtoms.blowupChartReesGraded I U) (by
      intro a
      show (reesAlgebra.toAssociatedGraded (I.ideal U)) (algebraMap _ _ a) = _
      exact (reesAlgebra.toAssociatedGraded (I.ideal U)).commutes a)

/-- The four irrelevant-ideal bounds needed to form `Proj.map` for the base-changed chart map,
the two transport identifications, and the conormal graded comparison. -/
theorem HodgeAtoms.blowupChartIrrelevantBounds
    {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    (HomogeneousIdeal.irrelevant
        (fun n ↦ ((reesAlgebra.grading (I.ideal U)) n).baseChange (Γ(X, U) ⧸ I.ideal U)) ≤
      HomogeneousIdeal.map (HodgeAtoms.blowupChartBaseChangedGraded I U)
        (HomogeneousIdeal.irrelevant
          (fun n ↦ ((SymmetricAlgebra.grading Γ(X, U) Γ(I.toModules, U)) n).baseChange
            (Γ(X, U) ⧸ I.ideal U)))) ∧
    (HomogeneousIdeal.irrelevant
        (SymmetricAlgebra.grading (Γ(X, U) ⧸ I.ideal U) (I.ideal U).Cotangent) ≤
      HomogeneousIdeal.map (HodgeAtoms.blowupChartSymTransport I U)
        (HomogeneousIdeal.irrelevant
          (fun n ↦ ((SymmetricAlgebra.grading Γ(X, U) Γ(I.toModules, U)) n).baseChange
            (Γ(X, U) ⧸ I.ideal U)))) ∧
    (HomogeneousIdeal.irrelevant (Ideal.AssociatedGraded.grade (I.ideal U)) ≤
      HomogeneousIdeal.map (HodgeAtoms.blowupChartReesTransport I U)
        (HomogeneousIdeal.irrelevant
          (fun n ↦ ((reesAlgebra.grading (I.ideal U)) n).baseChange
            (Γ(X, U) ⧸ I.ideal U)))) ∧
    (HomogeneousIdeal.irrelevant (Ideal.AssociatedGraded.grade (I.ideal U)) ≤
      HomogeneousIdeal.map (HodgeAtoms.blowupChartConormalGraded I U)
        (HomogeneousIdeal.irrelevant
          (SymmetricAlgebra.grading (Γ(X, U) ⧸ I.ideal U)
            (I.ideal U).Cotangent))) := by
  set A := Γ(X, U) with hA
  set J := I.ideal U with hJ
  set S := A ⧸ J with hS
  set M := Γ(I.toModules, U) with hM
  set σ := SymmetricAlgebra.grading A M with hσ
  set ρ := reesAlgebra.grading J with hρ
  set τ := SymmetricAlgebra.grading S J.Cotangent with hτ
  set γ := Ideal.AssociatedGraded.grade J with hγ
  set f := HodgeAtoms.blowupChartBaseChangedGraded I U with hfdef
  set eS := HodgeAtoms.blowupChartSymTransport I U with heSdef
  set eR := HodgeAtoms.blowupChartReesTransport I U with heRdef
  set g := HodgeAtoms.blowupChartConormalGraded I U with hgdef
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine HomogeneousIdeal.irrelevant_le_map_of_surjective f ?_
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul s y =>
      obtain ⟨x, hx⟩ := I.symToRees_surjective U y
      refine ⟨s ⊗ₜ[A] x, ?_⟩
      have hfx : f (s ⊗ₜ[A] x) = s ⊗ₜ[A] (I.symToRees U x) := by
        simp only [hfdef, HodgeAtoms.blowupChartBaseChangedGraded]
        rw [TauCeti.GradedAlgebra.baseChangeLift_tmul]
        simp only [GradedRingHom.comp_apply, TauCeti.GradedAlgebra.baseChangeMap_apply,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rfl
      rw [hfx, hx]
    | add y₁ y₂ h₁ h₂ =>
      obtain ⟨w₁, rfl⟩ := h₁
      obtain ⟨w₂, rfl⟩ := h₂
      exact ⟨w₁ + w₂, map_add _ _ _⟩
  · refine HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range eS ?_
    intro n _hn x hx
    have hι : ∀ m : M, (SymmetricAlgebra.hironakaGradedMap (algebraMap A S)
        (HodgeAtoms.blowupChartCotangentSemilinear I U))
        (SymmetricAlgebra.ι A M m) =
        SymmetricAlgebra.ι S J.Cotangent (J.toCotangent (I.toModulesSectionsEquiv U m)) := by
      intro m
      show SymmetricAlgebra.lift
          (SymmetricAlgebra.ιₛₗ (algebraMap A S)
            (HodgeAtoms.blowupChartCotangentSemilinear I U))
          (SymmetricAlgebra.ι A M m) = _
      rw [SymmetricAlgebra.lift_ι_apply]
      rfl
    have key : ∀ {n : ℕ} {x : SymmetricAlgebra S J.Cotangent}, x ∈ τ n → ∃ w, eS w = x := by
      intro n x hx
      change x ∈ (LinearMap.range (SymmetricAlgebra.ι S J.Cotangent)) ^ n at hx
      induction hx using Submodule.pow_induction_on_left' with
      | algebraMap r =>
        refine ⟨algebraMap S (S ⊗[A] SymmetricAlgebra A M) r, ?_⟩
        simp only [heSdef, HodgeAtoms.blowupChartSymTransport,
          Algebra.TensorProduct.algebraMap_apply]
        rw [TauCeti.GradedAlgebra.baseChangeLift_tmul]
        simp only [map_one, Algebra.smul_def, mul_one]
        rfl
      | add x y i _hx _hy ihx ihy =>
        obtain ⟨wx, rfl⟩ := ihx
        obtain ⟨wy, rfl⟩ := ihy
        exact ⟨wx + wy, map_add _ _ _⟩
      | mem_mul c hc i y _hy ih =>
        obtain ⟨wy, rfl⟩ := ih
        obtain ⟨c₀, rfl⟩ := hc
        obtain ⟨j, hj⟩ := J.toCotangent_surjective c₀
        refine ⟨(1 ⊗ₜ[A] (SymmetricAlgebra.ι A M
          ((I.toModulesSectionsEquiv U).symm j))) * wy, ?_⟩
        rw [map_mul]
        simp only [heSdef, HodgeAtoms.blowupChartSymTransport]
        rw [TauCeti.GradedAlgebra.baseChangeLift_tmul]
        show (1 • (SymmetricAlgebra.hironakaGradedMap (algebraMap A S)
            (HodgeAtoms.blowupChartCotangentSemilinear I U))
            (SymmetricAlgebra.ι A M ((I.toModulesSectionsEquiv U).symm j))) * _ = _
        rw [hι]
        simp [hj]
    exact key hx
  · refine HomogeneousIdeal.irrelevant_le_map_of_surjective eR ?_
    exact (TauCeti.GradedAlgebra.bijective_baseChangeLift
      (f := HodgeAtoms.blowupChartReesGraded I U)
      (reesAlgebra.isBaseChange_toAssociatedGraded J)).surjective
  · refine HomogeneousIdeal.irrelevant_le_map_of_surjective g ?_
    intro y
    obtain ⟨x, hx⟩ := Ideal.AssociatedGraded.symmetricAlgebraHom_surjective (I := J) y
    exact ⟨x, hx⟩

/-- After the canonical transport identifications, the base-changed graded map defining
`blowUpChart U` is the conormal graded comparison. -/
theorem HodgeAtoms.blowupChartTransportComp
    {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    (HodgeAtoms.blowupChartReesTransport I U).comp
        (HodgeAtoms.blowupChartBaseChangedGraded I U) =
      (HodgeAtoms.blowupChartConormalGraded I U).comp
        (HodgeAtoms.blowupChartSymTransport I U) := by
  set A := Γ(X, U) with hA
  set J := I.ideal U with hJ
  set S := A ⧸ J with hS
  set M := Γ(I.toModules, U) with hM
  set σ := SymmetricAlgebra.grading A M with hσ
  set ρ := reesAlgebra.grading J with hρ
  set τ := SymmetricAlgebra.grading S J.Cotangent with hτ
  set γ := Ideal.AssociatedGraded.grade J with hγ
  set f := HodgeAtoms.blowupChartBaseChangedGraded I U with hfdef
  set eS := HodgeAtoms.blowupChartSymTransport I U with heSdef
  set eR := HodgeAtoms.blowupChartReesTransport I U with heRdef
  set g := HodgeAtoms.blowupChartConormalGraded I U with hgdef
  set e := I.toModulesSectionsEquiv U with he
  show eR.comp f = g.comp eS
  have hι : ∀ m : M, (SymmetricAlgebra.hironakaGradedMap (algebraMap A S)
      (HodgeAtoms.blowupChartCotangentSemilinear I U))
      (SymmetricAlgebra.ι A M m) =
      SymmetricAlgebra.ι S J.Cotangent (J.toCotangent (e m)) := by
    intro m
    show SymmetricAlgebra.lift
        (SymmetricAlgebra.ιₛₗ (algebraMap A S)
          (HodgeAtoms.blowupChartCotangentSemilinear I U))
        (SymmetricAlgebra.ι A M m) = _
    rw [SymmetricAlgebra.lift_ι_apply]
    rfl
  have hdeg : ∀ x : J, reesAlgebra.degreeOne J x =
      ⟨Polynomial.monomial 1 (x : A), reesAlgebra.monomial_mem.mpr
        (by rw [pow_one]; exact x.property)⟩ :=
    fun x => Subtype.ext (reesAlgebra.coe_degreeOne x)
  set stAlg : S ⊗[A] SymmetricAlgebra A M ≃ₐ[S] SymmetricAlgebra S (S ⊗[A] M) :=
    (SymmetricAlgebra.scalarTensorBialgEquiv (k := A) (K := S) (M := M)).toAlgEquiv with hst
  letI : CommRing J.AssociatedGraded := by infer_instance
  set fAlg : S ⊗[A] SymmetricAlgebra A M →ₐ[S] S ⊗[A] reesAlgebra J :=
    { toRingHom := f.toRingHom,
      commutes' := fun s => by
        simp [hfdef, HodgeAtoms.blowupChartBaseChangedGraded]
        rw [TauCeti.GradedAlgebra.baseChangeLift_tmul]
        simp only [map_one, Algebra.smul_def, mul_one]
        rfl } with hfAlg
  set eSAlg : S ⊗[A] SymmetricAlgebra A M →ₐ[S] SymmetricAlgebra S J.Cotangent :=
    { toRingHom := eS.toRingHom,
      commutes' := fun s => by
        simp [heSdef, HodgeAtoms.blowupChartSymTransport]
        rw [TauCeti.GradedAlgebra.baseChangeLift_tmul]
        simp only [map_one, Algebra.smul_def, mul_one]
        rfl } with heSAlg
  set eRAlg : S ⊗[A] reesAlgebra J →ₐ[S] J.AssociatedGraded :=
    { toRingHom := eR.toRingHom,
      commutes' := fun s => by
        simp [heRdef, HodgeAtoms.blowupChartReesTransport]
        rw [TauCeti.GradedAlgebra.baseChangeLift_tmul]
        simp only [map_one, Algebra.smul_def, mul_one]
        rfl } with heRAlg
  set gAlg : SymmetricAlgebra S J.Cotangent →ₐ[S] J.AssociatedGraded :=
    { toRingHom := g.toRingHom,
      commutes' := fun s => (Ideal.AssociatedGraded.symmetricAlgebraHom J).commutes s } with hgAlg
  have key : ∀ (s : S) (m : M),
      (gAlg.comp eSAlg) (s ⊗ₜ[A] (SymmetricAlgebra.ι A M m)) =
        (eRAlg.comp fAlg) (s ⊗ₜ[A] (SymmetricAlgebra.ι A M m)) := by
    intro s m
    show g (eS (s ⊗ₜ[A] SymmetricAlgebra.ι A M m)) =
      eR (f (s ⊗ₜ[A] SymmetricAlgebra.ι A M m))
    simp only [heSdef, hfdef, heRdef, hgdef,
      HodgeAtoms.blowupChartSymTransport, HodgeAtoms.blowupChartBaseChangedGraded,
      HodgeAtoms.blowupChartReesTransport, HodgeAtoms.blowupChartConormalGraded]
    rw [TauCeti.GradedAlgebra.baseChangeLift_tmul, TauCeti.GradedAlgebra.baseChangeLift_tmul]
    simp only [GradedRingHom.comp_apply, TauCeti.GradedAlgebra.baseChangeMap_apply,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hι, I.symToRees_ι, TauCeti.GradedAlgebra.baseChangeLift_tmul]
    simp [Algebra.smul_def]
    have hfactor : Ideal.AssociatedGraded.symmetricAlgebraHom (I.ideal U)
        (SymmetricAlgebra.ι S J.Cotangent (J.toCotangent (e m))) =
        HodgeAtoms.blowupChartReesGraded I U (reesAlgebra.degreeOne J (e m)) := by
      rw [Ideal.AssociatedGraded.symmetricAlgebraHom_ι,
        Ideal.AssociatedGraded.ofCotangent_toCotangent, hdeg]
      show _ = (reesAlgebra.toAssociatedGraded (I.ideal U))
        ⟨Polynomial.monomial 1 ((e m : A)), _⟩
      rw [reesAlgebra.toAssociatedGraded_monomial, Ideal.AssociatedGraded.mk_apply]
      rw [pow_one]
      exact (e m).property
    rw [hfactor]
  set LHSAlg := (gAlg.comp eSAlg).comp stAlg.symm.toAlgHom with hLHS
  set RHSAlg := (eRAlg.comp fAlg).comp stAlg.symm.toAlgHom with hRHS
  have hAlg : LHSAlg = RHSAlg := by
    apply SymmetricAlgebra.algHom_ext (F := LHSAlg) (G := RHSAlg)
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add y z hy hz => simp [map_add, hy, hz]
    | tmul s m =>
      simp [hLHS, hRHS]
      erw [SymmetricAlgebra.scalarTensorBialgEquiv_symm_ι_tmul]
      exact key s m
  have hcomp : (gAlg.comp eSAlg) = (eRAlg.comp fAlg) := by
    apply AlgHom.ext
    intro w
    have h := AlgHom.congr_fun hAlg (stAlg w)
    simp [hLHS, hRHS] at h
    exact h
  apply GradedRingHom.ext
  intro z
  have h := AlgHom.congr_fun hcomp z
  exact h.symm

/-- After extending coefficients from `A` to `A ⧸ J`, the `Proj` map of the extended graded
map defining `blowUpChart` commutes with the canonical coefficient projections: it is the base
change of `blowUpChart U` along `Spec (A ⧸ J) → Spec A`. -/
@[blueprint "blowup_chart_basechange_of_associated_graded_bijective"]
theorem HodgeAtoms.blowup_chart_basechange_of_associated_graded_bijective
    {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) :
    let A := Γ(X, U)
    let J := I.ideal U
    let S := A ⧸ J
    let σ := SymmetricAlgebra.grading A Γ(I.toModules, U)
    let ρ := reesAlgebra.grading J
    let f := HodgeAtoms.blowupChartBaseChangedGraded I U
    let hf := (HodgeAtoms.blowupChartIrrelevantBounds I U).1
    Proj.map f hf ≫ Proj.baseChangeProjection σ S =
      Proj.baseChangeProjection ρ S ≫ I.blowUpChart U := by
  intro A J S σ ρ f hf
  rw [Proj.baseChangeProjection_def, Proj.baseChangeProjection_def,
    AlgebraicGeometry.Scheme.IdealSheafData.blowUpChart, ← Proj.map_comp, ← Proj.map_comp]
  apply AlgebraicGeometry.Proj.map_congr
  exact TauCeti.GradedAlgebra.baseChangeLift_comp_baseChangeMap σ _ _
