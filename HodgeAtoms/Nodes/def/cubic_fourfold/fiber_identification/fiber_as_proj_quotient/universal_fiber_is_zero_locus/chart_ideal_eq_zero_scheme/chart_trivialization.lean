module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Membership
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.Topology.Algebra.MvPolynomial.HomogeneousSubmodule
public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_generator
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.twist_chart_generator
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.tensor_generators
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universalCubicChartEquation
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universalCubicChartImmersion

public section

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization Limits
open scoped BigOperators TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem chart_pullback_square
    {X P Y Z : Scheme} (j : Y ⟶ P) (p : P ⟶ X)
    (q : Y ⟶ Z) (u : Z ⟶ X) (h : j ≫ p = q ≫ u) (F : X.Modules) :
    ∃ e : (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback p).obj F) ≅
        (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback u).obj F),
      ∀ s : Γ(F, ⊤), e.hom.app ⊤
        (Scheme.Hom.pullbackSections j ((Scheme.Modules.pullback p).obj F) ⊤
          (Scheme.Hom.pullbackSections p F ⊤ s)) =
        Scheme.Hom.pullbackSections q ((Scheme.Modules.pullback u).obj F) ⊤
          (Scheme.Hom.pullbackSections u F ⊤ s) := by
  let e₀ : (Scheme.Modules.pullback (j ≫ p)).obj F ≅
      (Scheme.Modules.pullback (q ≫ u)).obj F :=
    eqToIso (congrArg (fun f => (Scheme.Modules.pullback f).obj F) h)
  have he₀ (s : Γ(F, ⊤)) : e₀.hom.app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction (j ≫ p)).unit.app F).app ⊤ s) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (q ≫ u)).unit.app F).app ⊤ s := by
    generalize j ≫ p = f at h ⊢
    cases h
    rfl
  let a := (Scheme.Modules.pullbackComp j p).app F
  let b := (Scheme.Modules.pullbackComp q u).app F
  refine ⟨a ≪≫ e₀ ≪≫ b.symm, fun s => ?_⟩
  have keyp : ∀ s : Γ(F, ⊤), Scheme.Hom.pullbackSections j
        ((Scheme.Modules.pullback p).obj F) ⊤ (Scheme.Hom.pullbackSections p F ⊤ s) =
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
        ((Scheme.Modules.pullback p).obj F)).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app ⊤ s) :=
    fun s => (Scheme.Hom.pullbackSections_apply j _ ⊤ _).trans
      (congrArg _ (Scheme.Hom.pullbackSections_apply p F ⊤ s))
  have keyu : ∀ s : Γ(F, ⊤), Scheme.Hom.pullbackSections q
        ((Scheme.Modules.pullback u).obj F) ⊤ (Scheme.Hom.pullbackSections u F ⊤ s) =
      ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
        ((Scheme.Modules.pullback u).obj F)).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction u).unit.app F).app ⊤ s) :=
    fun s => (Scheme.Hom.pullbackSections_apply q _ ⊤ _).trans
      (congrArg _ (Scheme.Hom.pullbackSections_apply u F ⊤ s))
  rw [keyp, keyu]
  have ha := («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_generator» p F).2.2 j s
  have hb := («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_generator» u F).2.2 q s
  change a.inv.app ⊤ _ = _ at ha
  change b.inv.app ⊤ _ = _ at hb
  change b.inv.app ⊤ (e₀.hom.app ⊤ (a.hom.app ⊤ _)) = _
  have hc : ∀ z, a.hom.app ⊤ (a.inv.app ⊤ z) = z := by
    intro z
    exact congrArg (fun f => f.app ⊤ z) a.inv_hom_id
  exact (congrArg (fun z => b.inv.app ⊤ (e₀.hom.app ⊤ (a.hom.app ⊤ z))) ha.symm).trans
    ((congrArg (fun z => b.inv.app ⊤ (e₀.hom.app ⊤ z)) (hc _)).trans
      ((congrArg (fun z => b.inv.app ⊤ z) (he₀ s)).trans hb))

private theorem chart_generator_transport
    {Y : Scheme} {F G : Y.Modules} (e : F ≅ G) (s : Γ(F, ⊤))
    (hs : ∃ φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶ G,
      φ.app ⊤ (1 : Γ(Y, ⊤)) = e.hom.app ⊤ s ∧ IsIso φ) :
    ∃ φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶ F,
      φ.app ⊤ (1 : Γ(Y, ⊤)) = s ∧ IsIso φ := by
  obtain ⟨φ, hφ, hIso⟩ := hs
  refine ⟨φ ≫ e.inv, ?_, inferInstance⟩
  change e.inv.app ⊤ (φ.app ⊤ (1 : Γ(Y, ⊤))) = s
  rw [hφ]
  exact congrArg (fun f => f.app ⊤ s) e.hom_inv_id

private theorem chart_pullback_square_smul
    {X P Y Z : Scheme} (j : Y ⟶ P) (p : P ⟶ X)
    (q : Y ⟶ Z) (u : Z ⟶ X) (h : j ≫ p = q ≫ u) (F : X.Modules)
    (s t : Γ(F, ⊤)) (a : Γ(Z, ⊤))
    (hs : (show Γ((Scheme.Modules.pullback u).obj F, ⊤) from
        Scheme.Hom.pullbackSections u F ⊤ s) =
      a • (show Γ((Scheme.Modules.pullback u).obj F, ⊤) from
        Scheme.Hom.pullbackSections u F ⊤ t)) :
    (show Γ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback p).obj F), ⊤) from
      Scheme.Hom.pullbackSections j ((Scheme.Modules.pullback p).obj F) ⊤
        (Scheme.Hom.pullbackSections p F ⊤ s)) =
      q.appTop a • (show Γ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback p).obj F), ⊤) from
        Scheme.Hom.pullbackSections j ((Scheme.Modules.pullback p).obj F) ⊤
          (Scheme.Hom.pullbackSections p F ⊤ t)) := by
  simp only [Scheme.Hom.pullbackSections_apply] at hs
  obtain ⟨e, he⟩ := chart_pullback_square j p q u h F
  have keyp : ∀ s : Γ(F, ⊤), Scheme.Hom.pullbackSections j
        ((Scheme.Modules.pullback p).obj F) ⊤ (Scheme.Hom.pullbackSections p F ⊤ s) =
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
        ((Scheme.Modules.pullback p).obj F)).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app ⊤ s) :=
    fun s => (Scheme.Hom.pullbackSections_apply j _ ⊤ _).trans
      (congrArg _ (Scheme.Hom.pullbackSections_apply p F ⊤ s))
  have keyu : ∀ s : Γ(F, ⊤), Scheme.Hom.pullbackSections q
        ((Scheme.Modules.pullback u).obj F) ⊤ (Scheme.Hom.pullbackSections u F ⊤ s) =
      ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
        ((Scheme.Modules.pullback u).obj F)).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction u).unit.app F).app ⊤ s) :=
    fun s => (Scheme.Hom.pullbackSections_apply q _ ⊤ _).trans
      (congrArg _ (Scheme.Hom.pullbackSections_apply u F ⊤ s))
  have he' : ∀ s : Γ(F, ⊤), e.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
          ((Scheme.Modules.pullback p).obj F)).app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app ⊤ s)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
        ((Scheme.Modules.pullback u).obj F)).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction u).unit.app F).app ⊤ s) := by
    intro s
    rw [← keyp s, ← keyu s]
    exact he s
  rw [keyp s, keyp t]
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).1
  rw [Scheme.Modules.Hom.app_smul, he', he']
  have H := («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_generator»
    q ((Scheme.Modules.pullback u).obj F)).2.1
      (((Scheme.Modules.pullbackPushforwardAdjunction u).unit.app F).app ⊤ t)
      (((Scheme.Modules.pullbackPushforwardAdjunction u).unit.app F).app ⊤ t) a
  exact (congrArg (fun z => ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
    ((Scheme.Modules.pullback u).obj F)).app ⊤ z) hs).trans H.2

private theorem chart_product_fst (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {X Z T : Scheme}
    (f : X ⟶ T) (g : Z ⟶ T) (w : Spec (.of R) ⟶ T)
    (u : Spec (.of A) ⟶ X) (v : Spec (.of B) ⟶ Z)
    (hu : Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ w = u ≫ f)
    (hv : Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ w = v ≫ g) :
    ((pullbackSpecIso R A B).inv ≫ pullback.map _ _ f g u v w hu hv) ≫
      pullback.fst f g =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ u := by
  rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullbackSpecIso_inv_fst]

private theorem chart_product_snd (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {X Z T : Scheme}
    (f : X ⟶ T) (g : Z ⟶ T) (w : Spec (.of R) ⟶ T)
    (u : Spec (.of A) ⟶ X) (v : Spec (.of B) ⟶ Z)
    (hu : Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ w = u ≫ f)
    (hv : Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ w = v ≫ g) :
    ((pullbackSpecIso R A B).inv ≫ pullback.map _ _ f g u v w hu hv) ≫
      pullback.snd f g =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) ≫ v := by
  rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullbackSpecIso_inv_snd]
  rfl

private theorem chart_pullback_square_generator
    {X P Y Z : Scheme} (j : Y ⟶ P) (p : P ⟶ X)
    (q : Y ⟶ Z) (u : Z ⟶ X) (h : j ≫ p = q ≫ u) (F : X.Modules)
    (s : Γ(F, ⊤))
    (hs : ∃ φ : (show Z.Modules from SheafOfModules.unit Z.ringCatSheaf) ⟶
      (Scheme.Modules.pullback u).obj F,
      φ.app ⊤ (1 : Γ(Z, ⊤)) =
        Scheme.Hom.pullbackSections u F ⊤ s ∧ IsIso φ) :
    ∃ φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶
      (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback p).obj F),
      φ.app ⊤ (1 : Γ(Y, ⊤)) =
        Scheme.Hom.pullbackSections j ((Scheme.Modules.pullback p).obj F) ⊤
          (Scheme.Hom.pullbackSections p F ⊤ s) ∧ IsIso φ := by
  rw [Scheme.Hom.pullbackSections_apply] at hs
  obtain ⟨e, he⟩ := chart_pullback_square j p q u h F
  apply chart_generator_transport e
  rw [he]
  have key : Scheme.Hom.pullbackSections q ((Scheme.Modules.pullback u).obj F) ⊤
        (Scheme.Hom.pullbackSections u F ⊤ s) =
      ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
        ((Scheme.Modules.pullback u).obj F)).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction u).unit.app F).app ⊤ s) :=
    (Scheme.Hom.pullbackSections_apply q _ ⊤ _).trans
      (congrArg _ (Scheme.Hom.pullbackSections_apply u F ⊤ s))
  rw [key]
  have hh := («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_generator»
    q ((Scheme.Modules.pullback u).obj F)).1 _ hs
  obtain ⟨φ, hφ⟩ := hh.1
  exact ⟨φ, hφ, hh.2 φ hφ⟩

private theorem cubic_chart_fst
    (k : {d : Fin 6 →₀ ℕ // d.degree = 3}) (i : Fin 6) :
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    let Vdual := V →ₗ[ℂ] ℂ
    let S := SymmetricAlgebra ℂ Vdual
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    let P := pullback PV.hom P5.hom
    let p1 : P ⟶ Proj 𝒜 := pullback.fst PV.hom P5.hom
    let _p2 : P ⟶ Proj ℬ := pullback.snd PV.hom P5.hom
    let ιS : Vdual →ₗ[ℂ] S := SymmetricAlgebra.ι ℂ Vdual
    let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
      (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
    letI : Algebra ℂ (Away 𝒜 (ιS (dualForm k.1))) :=
      HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
    letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
      HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
    let j := universalCubicChartImmersion k i
    let Y := Spec (.of (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ] Away ℬ (MvPolynomial.X i)))
    let q : Y ⟶ Spec (.of (Away 𝒜 (ιS (dualForm k.1)))) :=
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)
    let u := Proj.awayι 𝒜 (ιS (dualForm k.1)) (by
      exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual (dualForm k.1)) Nat.one_pos
    j ≫ p1 = q ≫ u := by
  intro V Vdual S 𝒜 ℬ PV P5 P p1 p2 ιS dualForm j Y q u

  let : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  let : GradedRing ℬ := inferInstance
  have memS (ψ : Vdual) : ιS ψ ∈ 𝒜 1 := by
    exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ
  let A := Away 𝒜 (ιS (dualForm k.1))
  let B := Away ℬ (MvPolynomial.X i)
  let : Algebra ℂ A :=
    HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
  let : Algebra ℂ B :=
    HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
  let v := Proj.awayι ℬ (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X _ _) Nat.one_pos
  change universalCubicChartImmersion k i ≫ p1 = _
  rw [universalCubicChartImmersion_eq_pullback_map]
  apply chart_product_fst ℂ A B PV.hom P5.hom (𝟙 _) u v

private theorem cubic_chart_snd
    (k : {d : Fin 6 →₀ ℕ // d.degree = 3}) (i : Fin 6) :
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    let Vdual := V →ₗ[ℂ] ℂ
    let S := SymmetricAlgebra ℂ Vdual
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    let P := pullback PV.hom P5.hom
    let _p1 : P ⟶ Proj 𝒜 := pullback.fst PV.hom P5.hom
    let p2 : P ⟶ Proj ℬ := pullback.snd PV.hom P5.hom
    let ιS : Vdual →ₗ[ℂ] S := SymmetricAlgebra.ι ℂ Vdual
    let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
      (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
    letI : Algebra ℂ (Away 𝒜 (ιS (dualForm k.1))) :=
      HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
    letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
      HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
    let j := universalCubicChartImmersion k i
    let Y := Spec (.of (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ] Away ℬ (MvPolynomial.X i)))
    let q : Y ⟶ Spec (.of (Away ℬ (MvPolynomial.X i))) :=
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)
    let u := Proj.awayι ℬ (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X _ _) Nat.one_pos
    j ≫ p2 = q ≫ u := by
  intro V Vdual S 𝒜 ℬ PV P5 P p1 p2 ιS dualForm j Y q u

  let : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  let : GradedRing ℬ := inferInstance
  have memS (ψ : Vdual) : ιS ψ ∈ 𝒜 1 := by
    exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ
  let A := Away 𝒜 (ιS (dualForm k.1))
  let B := Away ℬ (MvPolynomial.X i)
  let : Algebra ℂ A :=
    HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
  let : Algebra ℂ B :=
    HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
  let v := Proj.awayι 𝒜 (ιS (dualForm k.1)) (memS _) Nat.one_pos
  change universalCubicChartImmersion k i ≫ p2 = _
  rw [universalCubicChartImmersion_eq_pullback_map]
  apply chart_product_snd ℂ A B PV.hom P5.hom (𝟙 _) v u

private theorem chart_pullback_twist
    {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} (hf : f ∈ 𝒜 1) (r : ℕ)
    {P Y : Scheme} (j : Y ⟶ P) (p : P ⟶ Proj 𝒜)
    (q : Y ⟶ Spec (.of (Away 𝒜 f)))
    (h : j ≫ p = q ≫ Proj.awayι 𝒜 f hf Nat.one_pos) :
    let F := Proj.twistingSheaf 𝒜 ((r * 1 : ℕ) : ℤ)
    let s := AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := (r * 1)) rfl ⊤
      ⟨f ^ r, by simpa only [smul_eq_mul] using SetLike.pow_mem_graded r hf⟩
    (∃ φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶
      (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback p).obj F),
      φ.app ⊤ (1 : Γ(Y, ⊤)) =
        Scheme.Hom.pullbackSections j ((Scheme.Modules.pullback p).obj F) ⊤
          (Scheme.Hom.pullbackSections p F ⊤ s) ∧ IsIso φ) ∧
    ∀ (a : A) (ha : a ∈ 𝒜 (r * 1)),
      (show Γ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback p).obj F), ⊤) from
        Scheme.Hom.pullbackSections j ((Scheme.Modules.pullback p).obj F) ⊤
          (Scheme.Hom.pullbackSections p F ⊤
            (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := (r * 1)) rfl ⊤ ⟨a, ha⟩))) =
      q.appTop ((Scheme.ΓSpecIso (.of (Away 𝒜 f))).inv
        (Away.mk 𝒜 hf r a (by simpa only [smul_eq_mul] using ha))) •
      (show Γ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback p).obj F), ⊤) from
        Scheme.Hom.pullbackSections j ((Scheme.Modules.pullback p).obj F) ⊤
          (Scheme.Hom.pullbackSections p F ⊤ s)) := by
  intro F s
  let u := Proj.awayι 𝒜 f hf Nat.one_pos
  have hc := HodgeAtoms.«def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.twist_chart_generator»
    𝒜 hf (by decide) r
  refine ⟨?_, fun a ha => ?_⟩
  · obtain ⟨φ, hφ⟩ := hc.1.1
    have hs : ∃ φ : (show (Spec (.of (Away 𝒜 f))).Modules from
        SheafOfModules.unit (Spec (.of (Away 𝒜 f))).ringCatSheaf) ⟶
        (Scheme.Modules.pullback u).obj F,
        φ.app ⊤ (1 : Γ(Spec (.of (Away 𝒜 f)), ⊤)) =
          Scheme.Hom.pullbackSections u F ⊤ s ∧ IsIso φ := by
      simp only [Scheme.Hom.pullbackSections_apply] at ⊢
      exact ⟨φ, hφ, hc.1.2 φ hφ⟩
    exact chart_pullback_square_generator j p q u h F s hs
  · have hs : (show Γ((Scheme.Modules.pullback u).obj F, ⊤) from
        Scheme.Hom.pullbackSections u F ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := (r * 1)) rfl ⊤ ⟨a, ha⟩)) =
        ((Scheme.ΓSpecIso (.of (Away 𝒜 f))).inv
          (Away.mk 𝒜 hf r a (by simpa only [smul_eq_mul] using ha))) •
        (show Γ((Scheme.Modules.pullback u).obj F, ⊤) from
          Scheme.Hom.pullbackSections u F ⊤ s) := by
      simp only [Scheme.Hom.pullbackSections_apply] at ⊢
      exact hc.2 a ha
    exact chart_pullback_square_smul j p q u h F
      (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := (r * 1)) rfl ⊤ ⟨a, ha⟩) s _ hs

private theorem chart_tensor_generator {X Y : Scheme} (j : Y ⟶ X)
    (F G : X.Modules) (s : Γ(F, ⊤)) (t : Γ(G, ⊤))
    (hs : ∃ φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶
      (Scheme.Modules.pullback j).obj F,
      φ.app ⊤ (1 : Γ(Y, ⊤)) =
        Scheme.Hom.pullbackSections j F ⊤ s ∧ IsIso φ)
    (ht : ∃ φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶
      (Scheme.Modules.pullback j).obj G,
      φ.app ⊤ (1 : Γ(Y, ⊤)) =
        Scheme.Hom.pullbackSections j G ⊤ t ∧ IsIso φ) :
    let T := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor» X F G
    ∃ φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶
      (Scheme.Modules.pullback j).obj T.1,
      φ.app ⊤ (1 : Γ(Y, ⊤)) =
        Scheme.Hom.pullbackSections j T.1 ⊤ (T.2 ⊤ s t) ∧ IsIso φ := by
  intro T
  simp only [Scheme.Hom.pullbackSections_apply] at hs ht ⊢
  obtain ⟨θ, hθ⟩ := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor» j F G
  apply chart_generator_transport θ
    (show Γ((Scheme.Modules.pullback j).obj T.1, ⊤) from
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app T.1).app ⊤ (T.2 ⊤ s t))
  rw [hθ s t]
  have hh := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.tensor_generators»
    Y ((Scheme.Modules.pullback j).obj F) ((Scheme.Modules.pullback j).obj G) _ _ hs ht
  obtain ⟨φ, hφ⟩ := hh.1.1
  exact ⟨φ, hφ, hh.1.2 φ hφ⟩

set_option backward.isDefEq.respectTransparency false in
private theorem chart_pullback_twist_one
    {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} (hf : f ∈ 𝒜 1)
    {P Y : Scheme} (j : Y ⟶ P) (p : P ⟶ Proj 𝒜)
    (q : Y ⟶ Spec (.of (Away 𝒜 f)))
    (h : j ≫ p = q ≫ Proj.awayι 𝒜 f hf Nat.one_pos) :
    let F := Proj.twistingSheaf 𝒜 1
    let s := AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤ ⟨f, hf⟩
    ∃ φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶
      (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback p).obj F),
      φ.app ⊤ (1 : Γ(Y, ⊤)) =
        Scheme.Hom.pullbackSections j ((Scheme.Modules.pullback p).obj F) ⊤
          (Scheme.Hom.pullbackSections p F ⊤ s) ∧ IsIso φ := by
  intro F s
  have H := (chart_pullback_twist 𝒜 hf 1 j p q h).1
  have hs : AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := (1 * 1)) rfl ⊤
      ⟨f ^ 1, by simpa only [smul_eq_mul] using SetLike.pow_mem_graded 1 hf⟩ =
      AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤ ⟨f, hf⟩ := by
    congr 1
    exact Subtype.ext (pow_one f)
  rw [hs] at H
  exact H

private theorem chart_pullback_twist_one_formula
    {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} (hf : f ∈ 𝒜 1)
    {P Y : Scheme} (j : Y ⟶ P) (p : P ⟶ Proj 𝒜)
    (q : Y ⟶ Spec (.of (Away 𝒜 f)))
    (h : j ≫ p = q ≫ Proj.awayι 𝒜 f hf Nat.one_pos) (a : A) (ha : a ∈ 𝒜 1) :
    let F := Proj.twistingSheaf 𝒜 1
    (show Γ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback p).obj F), ⊤) from
      Scheme.Hom.pullbackSections j ((Scheme.Modules.pullback p).obj F) ⊤
        (Scheme.Hom.pullbackSections p F ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤ ⟨a, ha⟩))) =
      q.appTop ((Scheme.ΓSpecIso (.of (Away 𝒜 f))).inv (Away.mk 𝒜 hf 1 a ha)) •
      (show Γ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback p).obj F), ⊤) from
        Scheme.Hom.pullbackSections j ((Scheme.Modules.pullback p).obj F) ⊤
          (Scheme.Hom.pullbackSections p F ⊤
            (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤ ⟨f, hf⟩))) := by
  intro F
  have H := (chart_pullback_twist 𝒜 hf 1 j p q h).2 a ha
  have hs : AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := (1 * 1)) rfl ⊤
      ⟨f ^ 1, by simpa only [smul_eq_mul] using SetLike.pow_mem_graded 1 hf⟩ =
      AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤ ⟨f, hf⟩ := by
    congr 1
    exact Subtype.ext (pow_one f)
  rw [hs] at H
  exact H

private theorem cubic_generator_fst
    (k : {d : Fin 6 →₀ ℕ // d.degree = 3}) (i : Fin 6) :
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    let Vdual := V →ₗ[ℂ] ℂ
    let S := SymmetricAlgebra ℂ Vdual
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    let P := pullback PV.hom P5.hom
    let p1 : P ⟶ Proj 𝒜 := pullback.fst PV.hom P5.hom
    let _p2 : P ⟶ Proj ℬ := pullback.snd PV.hom P5.hom
    let ιS : Vdual →ₗ[ℂ] S := SymmetricAlgebra.ι ℂ Vdual
    let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
      (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
    letI : Algebra ℂ (Away 𝒜 (ιS (dualForm k.1))) :=
      HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
    letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
      HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
    let j := universalCubicChartImmersion k i
    let Y := Spec (.of (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ] Away ℬ (MvPolynomial.X i)))
    let F : P.Modules :=
      (Scheme.Modules.pullback p1).obj (Proj.twistingSheaf 𝒜 1)
    let sₖ : Γ(F, ⊤) :=
      Scheme.Hom.pullbackSections p1 (Proj.twistingSheaf 𝒜 1) ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
            ⟨ιS (dualForm k.1), by
              exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual (dualForm k.1)⟩)
    ∃ φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶
      (Scheme.Modules.pullback j).obj F,
      φ.app ⊤ (1 : Γ(Y, ⊤)) =
        Scheme.Hom.pullbackSections j F ⊤ sₖ ∧ IsIso φ := by
  classical
  intro V Vdual S 𝒜 ℬ PV P5 P p1 _p2 ιS dualForm j Y F sₖ
  let : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  let : GradedRing ℬ := inferInstance
  have memS (ψ : Vdual) : ιS ψ ∈ 𝒜 1 := by
    exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ
  let A := Away 𝒜 (ιS (dualForm k.1))
  let B := Away ℬ (MvPolynomial.X i)
  let : Algebra ℂ A :=
    HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
  let : Algebra ℂ B :=
    HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
  let q1 : Y ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)
  let u1 := Proj.awayι 𝒜 (ιS (dualForm k.1)) (memS _) Nat.one_pos
  have hj1 : j ≫ p1 = q1 ≫ u1 := cubic_chart_fst k i
  have hsₖ : sₖ = ((Scheme.Modules.pullbackPushforwardAdjunction p1).unit.app
      (Proj.twistingSheaf 𝒜 1)).app ⊤
        (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
          ⟨ιS (dualForm k.1), memS (dualForm k.1)⟩) :=
    Scheme.Hom.pullbackSections_apply p1 (Proj.twistingSheaf 𝒜 1) ⊤ _
  have H := chart_pullback_twist_one (P := P) (Y := Y) 𝒜 (memS (dualForm k.1)) j p1 q1 hj1
  obtain ⟨φ, hφ, hIso⟩ := H
  have key : Scheme.Hom.pullbackSections j
        ((Scheme.Modules.pullback p1).obj (Proj.twistingSheaf 𝒜 1)) ⊤
        (Scheme.Hom.pullbackSections p1 (Proj.twistingSheaf 𝒜 1) ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
            ⟨ιS (dualForm k.1), memS (dualForm k.1)⟩)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
        ((Scheme.Modules.pullback p1).obj (Proj.twistingSheaf 𝒜 1))).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction p1).unit.app
          (Proj.twistingSheaf 𝒜 1)).app ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
            ⟨ιS (dualForm k.1), memS (dualForm k.1)⟩)) :=
    (Scheme.Hom.pullbackSections_apply j _ ⊤ _).trans
      (congrArg _ (Scheme.Hom.pullbackSections_apply p1 _ ⊤ _))
  rw [key] at hφ
  rw [Scheme.Hom.pullbackSections_apply, hsₖ]
  exact ⟨φ, hφ, hIso⟩

private theorem cubic_generator_snd
    (k : {d : Fin 6 →₀ ℕ // d.degree = 3}) (i : Fin 6) :
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    let Vdual := V →ₗ[ℂ] ℂ
    let S := SymmetricAlgebra ℂ Vdual
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    let P := pullback PV.hom P5.hom
    let _p1 : P ⟶ Proj 𝒜 := pullback.fst PV.hom P5.hom
    let p2 : P ⟶ Proj ℬ := pullback.snd PV.hom P5.hom
    let ιS : Vdual →ₗ[ℂ] S := SymmetricAlgebra.ι ℂ Vdual
    let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
      (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
    letI : Algebra ℂ (Away 𝒜 (ιS (dualForm k.1))) :=
      HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
    letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
      HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
    let j := universalCubicChartImmersion k i
    let Y := Spec (.of (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ] Away ℬ (MvPolynomial.X i)))
    let G : P.Modules :=
      (Scheme.Modules.pullback p2).obj (Proj.twistingSheaf ℬ 3)
    let xi_mem : MvPolynomial.X (R := ℂ) i ∈ ℬ 1 :=
      MvPolynomial.isHomogeneous_X _ _
    let xi3_mem : (MvPolynomial.X (R := ℂ) i) ^ 3 ∈ ℬ 3 := by
      simpa only [smul_eq_mul] using SetLike.pow_mem_graded 3 xi_mem
    let tᵢ : Γ(G, ⊤) :=
      Scheme.Hom.pullbackSections p2 (Proj.twistingSheaf ℬ 3) ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf ℬ (j := 3) rfl ⊤
            ⟨(MvPolynomial.X (R := ℂ) i) ^ 3, xi3_mem⟩)
    ∃ φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶
      (Scheme.Modules.pullback j).obj G,
      φ.app ⊤ (1 : Γ(Y, ⊤)) =
        Scheme.Hom.pullbackSections j G ⊤ tᵢ ∧ IsIso φ := by
  classical
  intro V Vdual S 𝒜 ℬ PV P5 P _p1 p2 ιS dualForm j Y G xi_mem xi3_mem tᵢ
  let : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  let : GradedRing ℬ := inferInstance
  have memS (ψ : Vdual) : ιS ψ ∈ 𝒜 1 := by
    exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ
  let A := Away 𝒜 (ιS (dualForm k.1))
  let B := Away ℬ (MvPolynomial.X i)
  let : Algebra ℂ A :=
    HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
  let : Algebra ℂ B :=
    HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
  let q2 : Y ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom))
  let u2 := Proj.awayι ℬ (MvPolynomial.X i) xi_mem Nat.one_pos
  have hj2 : j ≫ p2 = q2 ≫ u2 := cubic_chart_snd k i
  have htᵢ : tᵢ = ((Scheme.Modules.pullbackPushforwardAdjunction p2).unit.app
      (Proj.twistingSheaf ℬ 3)).app ⊤
        (AlgebraicGeometry.Proj.toTwistingSheaf ℬ (j := 3) rfl ⊤
          ⟨(MvPolynomial.X (R := ℂ) i) ^ 3, xi3_mem⟩) :=
    Scheme.Hom.pullbackSections_apply p2 (Proj.twistingSheaf ℬ 3) ⊤ _
  have H := (chart_pullback_twist (P := P) (Y := Y) ℬ xi_mem 3 j p2 q2 hj2).1
  obtain ⟨φ, hφ, hIso⟩ := H
  have key : Scheme.Hom.pullbackSections j
        ((Scheme.Modules.pullback p2).obj (Proj.twistingSheaf ℬ ((3 * 1 : ℕ) : ℤ))) ⊤
        (Scheme.Hom.pullbackSections p2 (Proj.twistingSheaf ℬ ((3 * 1 : ℕ) : ℤ)) ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf ℬ (j := (3 * 1)) rfl ⊤
            ⟨(MvPolynomial.X (R := ℂ) i) ^ 3, xi3_mem⟩)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
        ((Scheme.Modules.pullback p2).obj (Proj.twistingSheaf ℬ ((3 * 1 : ℕ) : ℤ)))).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction p2).unit.app
          (Proj.twistingSheaf ℬ ((3 * 1 : ℕ) : ℤ))).app ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf ℬ (j := (3 * 1)) rfl ⊤
            ⟨(MvPolynomial.X (R := ℂ) i) ^ 3, xi3_mem⟩)) :=
    (Scheme.Hom.pullbackSections_apply j _ ⊤ _).trans
      (congrArg _ (Scheme.Hom.pullbackSections_apply p2 _ ⊤ _))
  rw [key] at hφ
  rw [Scheme.Hom.pullbackSections_apply, htᵢ]
  exact ⟨φ, hφ, hIso⟩

private theorem cubic_section_fst
    (k : {d : Fin 6 →₀ ℕ // d.degree = 3}) (i : Fin 6)
    (e : {d : Fin 6 →₀ ℕ // d.degree = 3}) :
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    let Vdual := V →ₗ[ℂ] ℂ
    let S := SymmetricAlgebra ℂ Vdual
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    let P := pullback PV.hom P5.hom
    let p1 : P ⟶ Proj 𝒜 := pullback.fst PV.hom P5.hom
    let _p2 : P ⟶ Proj ℬ := pullback.snd PV.hom P5.hom
    let ιS : Vdual →ₗ[ℂ] S := SymmetricAlgebra.ι ℂ Vdual
    let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
      (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
    letI : Algebra ℂ (Away 𝒜 (ιS (dualForm k.1))) :=
      HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
    letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
      HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
    let j := universalCubicChartImmersion k i
    let Y := Spec (.of (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ] Away ℬ (MvPolynomial.X i)))
    let F : P.Modules :=
      (Scheme.Modules.pullback p1).obj (Proj.twistingSheaf 𝒜 1)
    let sₖ : Γ(F, ⊤) :=
      ((Scheme.Modules.pullbackPushforwardAdjunction p1).unit.app
        (Proj.twistingSheaf 𝒜 1)).app ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
            ⟨ιS (dualForm k.1), by
              exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual (dualForm k.1)⟩)
    let sₑ : Γ(F, ⊤) :=
      ((Scheme.Modules.pullbackPushforwardAdjunction p1).unit.app
        (Proj.twistingSheaf 𝒜 1)).app ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
            ⟨ιS (dualForm e.1), by
              exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual (dualForm e.1)⟩)
    let a := Away.mk 𝒜
      (show ιS (dualForm k.1) ∈ 𝒜 1 from by
        exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual (dualForm k.1)) 1 (ιS (dualForm e.1))
      (by
        exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual (dualForm e.1))
    let q1 : Y ⟶ Spec (.of (Away 𝒜 (ιS (dualForm k.1)))) :=
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)
    (show Γ((Scheme.Modules.pullback j).obj F, ⊤) from
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app F).app ⊤ sₑ) =
      q1.appTop ((Scheme.ΓSpecIso (.of (Away 𝒜 (ιS (dualForm k.1))))).inv a) •
      (show Γ((Scheme.Modules.pullback j).obj F, ⊤) from
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app F).app ⊤ sₖ) := by
  classical
  intro V Vdual S 𝒜 ℬ PV P5 P p1 _p2 ιS dualForm j Y F sₖ sₑ a q1
  let : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  let : GradedRing ℬ := inferInstance
  have memS (ψ : Vdual) : ιS ψ ∈ 𝒜 1 := by
    exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ
  let A := Away 𝒜 (ιS (dualForm k.1))
  let B := Away ℬ (MvPolynomial.X i)
  let : Algebra ℂ A :=
    HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
  let : Algebra ℂ B :=
    HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
  let u1 := Proj.awayι 𝒜 (ιS (dualForm k.1)) (memS _) Nat.one_pos
  have hj1 : j ≫ p1 = q1 ≫ u1 := cubic_chart_fst k i
  have H := chart_pullback_twist_one_formula (P := P) (Y := Y)
    𝒜 (memS (dualForm k.1)) j p1 q1 hj1 (ιS (dualForm e.1)) (memS _)
  have keye : Scheme.Hom.pullbackSections j
        ((Scheme.Modules.pullback p1).obj (Proj.twistingSheaf 𝒜 1)) ⊤
        (Scheme.Hom.pullbackSections p1 (Proj.twistingSheaf 𝒜 1) ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
            ⟨ιS (dualForm e.1), memS (dualForm e.1)⟩)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
        ((Scheme.Modules.pullback p1).obj (Proj.twistingSheaf 𝒜 1))).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction p1).unit.app
          (Proj.twistingSheaf 𝒜 1)).app ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
            ⟨ιS (dualForm e.1), memS (dualForm e.1)⟩)) :=
    (Scheme.Hom.pullbackSections_apply j _ ⊤ _).trans
      (congrArg _ (Scheme.Hom.pullbackSections_apply p1 _ ⊤ _))
  have keyk : Scheme.Hom.pullbackSections j
        ((Scheme.Modules.pullback p1).obj (Proj.twistingSheaf 𝒜 1)) ⊤
        (Scheme.Hom.pullbackSections p1 (Proj.twistingSheaf 𝒜 1) ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
            ⟨ιS (dualForm k.1), memS (dualForm k.1)⟩)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
        ((Scheme.Modules.pullback p1).obj (Proj.twistingSheaf 𝒜 1))).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction p1).unit.app
          (Proj.twistingSheaf 𝒜 1)).app ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
            ⟨ιS (dualForm k.1), memS (dualForm k.1)⟩)) :=
    (Scheme.Hom.pullbackSections_apply j _ ⊤ _).trans
      (congrArg _ (Scheme.Hom.pullbackSections_apply p1 _ ⊤ _))
  dsimp only at H
  rw [keye, keyk] at H
  exact H

private theorem cubic_section_snd
    (k : {d : Fin 6 →₀ ℕ // d.degree = 3}) (i : Fin 6)
    (e : {d : Fin 6 →₀ ℕ // d.degree = 3}) :
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    let Vdual := V →ₗ[ℂ] ℂ
    let S := SymmetricAlgebra ℂ Vdual
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    let P := pullback PV.hom P5.hom
    let _p1 : P ⟶ Proj 𝒜 := pullback.fst PV.hom P5.hom
    let p2 : P ⟶ Proj ℬ := pullback.snd PV.hom P5.hom
    let ιS : Vdual →ₗ[ℂ] S := SymmetricAlgebra.ι ℂ Vdual
    let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
      (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
    letI : Algebra ℂ (Away 𝒜 (ιS (dualForm k.1))) :=
      HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
    letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
      HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
    let j := universalCubicChartImmersion k i
    let Y := Spec (.of (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ] Away ℬ (MvPolynomial.X i)))
    let G : P.Modules :=
      (Scheme.Modules.pullback p2).obj (Proj.twistingSheaf ℬ 3)
    let xi_mem : MvPolynomial.X (R := ℂ) i ∈ ℬ 1 :=
      MvPolynomial.isHomogeneous_X _ _
    let xi3_mem : (MvPolynomial.X (R := ℂ) i) ^ 3 ∈ ℬ 3 := by
      simpa only [smul_eq_mul] using SetLike.pow_mem_graded 3 xi_mem
    let tᵢ : Γ(G, ⊤) :=
      ((Scheme.Modules.pullbackPushforwardAdjunction p2).unit.app
        (Proj.twistingSheaf ℬ 3)).app ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf ℬ (j := 3) rfl ⊤
            ⟨(MvPolynomial.X (R := ℂ) i) ^ 3, xi3_mem⟩)
    let sₑ : Γ(G, ⊤) :=
      ((Scheme.Modules.pullbackPushforwardAdjunction p2).unit.app
        (Proj.twistingSheaf ℬ 3)).app ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf ℬ (j := 3) rfl ⊤
            ⟨MvPolynomial.monomial e.1 (1 : ℂ), MvPolynomial.isHomogeneous_monomial 1 e.2⟩)
    let a := Away.mk ℬ xi_mem 3 (MvPolynomial.monomial e.1 (1 : ℂ))
      (MvPolynomial.isHomogeneous_monomial 1 e.2)
    let q2 : Y ⟶ Spec (.of (Away ℬ (MvPolynomial.X i))) :=
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)
    (show Γ((Scheme.Modules.pullback j).obj G, ⊤) from
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app G).app ⊤ sₑ) =
      q2.appTop ((Scheme.ΓSpecIso (.of (Away ℬ (MvPolynomial.X i)))).inv a) •
      (show Γ((Scheme.Modules.pullback j).obj G, ⊤) from
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app G).app ⊤ tᵢ) := by
  classical
  intro V Vdual S 𝒜 ℬ PV P5 P _p1 p2 ιS dualForm j Y G xi_mem xi3_mem tᵢ sₑ a q2
  let : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  let : GradedRing ℬ := inferInstance
  have memS (ψ : Vdual) : ιS ψ ∈ 𝒜 1 := by
    exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ
  let A := Away 𝒜 (ιS (dualForm k.1))
  let B := Away ℬ (MvPolynomial.X i)
  let : Algebra ℂ A :=
    HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
  let : Algebra ℂ B :=
    HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
  let u2 := Proj.awayι ℬ (MvPolynomial.X i) xi_mem Nat.one_pos
  have hj2 : j ≫ p2 = q2 ≫ u2 := cubic_chart_snd k i
  have H := (chart_pullback_twist (P := P) (Y := Y) ℬ xi_mem 3 j p2 q2 hj2).2
    (MvPolynomial.monomial e.1 (1 : ℂ)) (MvPolynomial.isHomogeneous_monomial 1 e.2)
  have keye : Scheme.Hom.pullbackSections j
        ((Scheme.Modules.pullback p2).obj (Proj.twistingSheaf ℬ ((3 * 1 : ℕ) : ℤ))) ⊤
        (Scheme.Hom.pullbackSections p2 (Proj.twistingSheaf ℬ ((3 * 1 : ℕ) : ℤ)) ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf ℬ (j := (3 * 1)) rfl ⊤
            ⟨MvPolynomial.monomial e.1 (1 : ℂ), MvPolynomial.isHomogeneous_monomial 1 e.2⟩)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
        ((Scheme.Modules.pullback p2).obj (Proj.twistingSheaf ℬ ((3 * 1 : ℕ) : ℤ)))).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction p2).unit.app
          (Proj.twistingSheaf ℬ ((3 * 1 : ℕ) : ℤ))).app ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf ℬ (j := (3 * 1)) rfl ⊤
            ⟨MvPolynomial.monomial e.1 (1 : ℂ), MvPolynomial.isHomogeneous_monomial 1 e.2⟩)) :=
    (Scheme.Hom.pullbackSections_apply j _ ⊤ _).trans
      (congrArg _ (Scheme.Hom.pullbackSections_apply p2 _ ⊤ _))
  have keyi : Scheme.Hom.pullbackSections j
        ((Scheme.Modules.pullback p2).obj (Proj.twistingSheaf ℬ ((3 * 1 : ℕ) : ℤ))) ⊤
        (Scheme.Hom.pullbackSections p2 (Proj.twistingSheaf ℬ ((3 * 1 : ℕ) : ℤ)) ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf ℬ (j := (3 * 1)) rfl ⊤
            ⟨(MvPolynomial.X (R := ℂ) i) ^ 3, xi3_mem⟩)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
        ((Scheme.Modules.pullback p2).obj (Proj.twistingSheaf ℬ ((3 * 1 : ℕ) : ℤ)))).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction p2).unit.app
          (Proj.twistingSheaf ℬ ((3 * 1 : ℕ) : ℤ))).app ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf ℬ (j := (3 * 1)) rfl ⊤
            ⟨(MvPolynomial.X (R := ℂ) i) ^ 3, xi3_mem⟩)) :=
    (Scheme.Hom.pullbackSections_apply j _ ⊤ _).trans
      (congrArg _ (Scheme.Hom.pullbackSections_apply p2 _ ⊤ _))
  rw [keye, keyi] at H
  exact H

private theorem chart_tensor_sum {X Y : Scheme} (j : Y ⟶ X)
    (F G : X.Modules) (s : Γ(F, ⊤)) (t : Γ(G, ⊤))
    (hs : ∃ φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶
      (Scheme.Modules.pullback j).obj F,
      φ.app ⊤ (1 : Γ(Y, ⊤)) =
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app F).app ⊤ s ∧ IsIso φ)
    (ht : ∃ φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶
      (Scheme.Modules.pullback j).obj G,
      φ.app ⊤ (1 : Γ(Y, ⊤)) =
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app G).app ⊤ t ∧ IsIso φ)
    {E : Type} [Fintype E] (se : E → Γ(F, ⊤)) (te : E → Γ(G, ⊤))
    (c d : E → Γ(Y, ⊤))
    (hse : ∀ e, (show Γ((Scheme.Modules.pullback j).obj F, ⊤) from
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app F).app ⊤ (se e)) =
      c e • (show Γ((Scheme.Modules.pullback j).obj F, ⊤) from
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app F).app ⊤ s))
    (hte : ∀ e, (show Γ((Scheme.Modules.pullback j).obj G, ⊤) from
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app G).app ⊤ (te e)) =
      d e • (show Γ((Scheme.Modules.pullback j).obj G, ⊤) from
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app G).app ⊤ t)) :
    let T := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor» X F G
    (show Γ((Scheme.Modules.pullback j).obj T.1, ⊤) from
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app T.1).app ⊤
        (∑ e, T.2 ⊤ (se e) (te e))) =
      (∑ e, c e * d e) • (show Γ((Scheme.Modules.pullback j).obj T.1, ⊤) from
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app T.1).app ⊤ (T.2 ⊤ s t)) := by
  intro T
  obtain ⟨θ, hθ⟩ := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor» j F G
  have hb := («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.tensor_generators»
    Y ((Scheme.Modules.pullback j).obj F) ((Scheme.Modules.pullback j).obj G) _ _ hs ht).2
  have hterm (e : E) : θ.hom.app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app T.1).app ⊤ (T.2 ⊤ (se e) (te e))) =
      (c e * d e) • θ.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app T.1).app ⊤ (T.2 ⊤ s t)) := by
    let TY := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
      Y ((Scheme.Modules.pullback j).obj F) ((Scheme.Modules.pullback j).obj G)
    let sp : Γ((Scheme.Modules.pullback j).obj F, ⊤) :=
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app F).app ⊤ s
    let tp : Γ((Scheme.Modules.pullback j).obj G, ⊤) :=
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app G).app ⊤ t
    exact (hθ (se e) (te e)).trans
      ((congrArg₂ (TY.2 ⊤) (hse e) (hte e)).trans
        (((hb (c e) (d e) sp sp tp tp).1).trans
          (congrArg (fun z => (c e * d e) • z) (hθ s t).symm)))
  apply (ConcreteCategory.bijective_of_isIso (θ.hom.app ⊤)).1
  erw [Scheme.Modules.Hom.app_smul, map_sum, map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl (fun e _ => hterm e)

private theorem chart_coefficient_sum (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {E : Type} [Fintype E] (a : E → A) (b : E → B) :
    (∑ e, (Scheme.ΓSpecIso (.of (A ⊗[R] B))).inv (a e ⊗ₜ[R] (1 : B)) *
      (Scheme.ΓSpecIso (.of (A ⊗[R] B))).inv ((1 : A) ⊗ₜ[R] b e)) =
      (Scheme.ΓSpecIso (.of (A ⊗[R] B))).inv (∑ e, a e ⊗ₜ[R] b e) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem chart_coefficient_sum_spec (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {E : Type} [Fintype E] (a : E → A) (b : E → B) :
    (∑ e, (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] B))).appTop
      ((Scheme.ΓSpecIso (.of A)).inv (a e)) *
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : B →+* A ⊗[R] B))).appTop
        ((Scheme.ΓSpecIso (.of B)).inv (b e))) =
      (Scheme.ΓSpecIso (.of (A ⊗[R] B))).inv (∑ e, a e ⊗ₜ[R] b e) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  exact (congrArg₂ (fun (x y : Γ(Spec (.of (A ⊗[R] B)), ⊤)) => x * y)
    (AlgebraicGeometry.appTop_Spec_map_apply
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] B)) (a e))
    (AlgebraicGeometry.appTop_Spec_map_apply
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : B →+* A ⊗[R] B)) (b e))).trans (by
      rw [← map_mul]
      congr 1
      change (a e ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b e) = a e ⊗ₜ[R] b e
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])

@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.chart_trivialization_iso"]
theorem «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.chart_trivialization_iso»
    (k : {d : Fin 6 →₀ ℕ // d.degree = 3}) (i : Fin 6) :
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    let Vdual := V →ₗ[ℂ] ℂ
    let S := SymmetricAlgebra ℂ Vdual
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    let P := pullback PV.hom P5.hom
    let p1 : P ⟶ Proj 𝒜 := pullback.fst PV.hom P5.hom
    let p2 : P ⟶ Proj ℬ := pullback.snd PV.hom P5.hom
    let ιS : Vdual →ₗ[ℂ] S := SymmetricAlgebra.ι ℂ Vdual
    let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
      (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
    letI : Algebra ℂ (Away 𝒜 (ιS (dualForm k.1))) :=
      HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
    letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
      HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
    let j := universalCubicChartImmersion k i
    let Y := Spec (.of (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ] Away ℬ (MvPolynomial.X i)))
    let F : P.Modules :=
      (Scheme.Modules.pullback p1).obj (Proj.twistingSheaf 𝒜 1)
    let G : P.Modules :=
      (Scheme.Modules.pullback p2).obj (Proj.twistingSheaf ℬ 3)
    let T :=
      «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
        P F G
    let L :=
      «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1
    let _σ :=
      «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».2
    let sₖ : Γ(F, ⊤) :=
      Scheme.Hom.pullbackSections p1 (Proj.twistingSheaf 𝒜 1) ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
            ⟨ιS (dualForm k.1), by
              exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual (dualForm k.1)⟩)
    let xi_mem : MvPolynomial.X (R := ℂ) i ∈ ℬ 1 :=
      MvPolynomial.isHomogeneous_X _ _
    let xi3_mem : (MvPolynomial.X (R := ℂ) i) ^ 3 ∈ ℬ 3 := by
      simpa only [smul_eq_mul] using SetLike.pow_mem_graded 3 xi_mem
    let tᵢ : Γ(G, ⊤) :=
      Scheme.Hom.pullbackSections p2 (Proj.twistingSheaf ℬ 3) ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf ℬ (j := 3) rfl ⊤
            ⟨(MvPolynomial.X (R := ℂ) i) ^ 3, xi3_mem⟩)
    let τ : Γ(L, ⊤) := T.2 ⊤ sₖ tᵢ
    let η : Γ((Scheme.Modules.pullback j).obj L, ⊤) :=
      Scheme.Hom.pullbackSections j L ⊤ τ
    ∃ φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶
        (Scheme.Modules.pullback j).obj L,
      φ.app ⊤ (1 : Γ(Y, ⊤)) = η ∧ IsIso φ := by
  dsimp only
  exact chart_tensor_generator (universalCubicChartImmersion k i) _ _ _ _
    (cubic_generator_fst k i) (cubic_generator_snd k i)

@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.chart_section_formula"]
theorem «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.chart_section_formula»
    (k : {d : Fin 6 →₀ ℕ // d.degree = 3}) (i : Fin 6) :
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    let Vdual := V →ₗ[ℂ] ℂ
    let S := SymmetricAlgebra ℂ Vdual
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    let P := pullback PV.hom P5.hom
    let p1 : P ⟶ Proj 𝒜 := pullback.fst PV.hom P5.hom
    let p2 : P ⟶ Proj ℬ := pullback.snd PV.hom P5.hom
    let ιS : Vdual →ₗ[ℂ] S := SymmetricAlgebra.ι ℂ Vdual
    let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
      (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
    letI : Algebra ℂ (Away 𝒜 (ιS (dualForm k.1))) :=
      HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
    letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
      HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
    let j := universalCubicChartImmersion k i
    let _Y := Spec (.of (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ] Away ℬ (MvPolynomial.X i)))
    let F : P.Modules :=
      (Scheme.Modules.pullback p1).obj (Proj.twistingSheaf 𝒜 1)
    let G : P.Modules :=
      (Scheme.Modules.pullback p2).obj (Proj.twistingSheaf ℬ 3)
    let T :=
      «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
        P F G
    let L :=
      «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1
    let σ :=
      «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».2
    let sₖ : Γ(F, ⊤) :=
      ((Scheme.Modules.pullbackPushforwardAdjunction p1).unit.app
        (Proj.twistingSheaf 𝒜 1)).app ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
            ⟨ιS (dualForm k.1), by
              exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual (dualForm k.1)⟩)
    let xi_mem : MvPolynomial.X (R := ℂ) i ∈ ℬ 1 :=
      MvPolynomial.isHomogeneous_X _ _
    let xi3_mem : (MvPolynomial.X (R := ℂ) i) ^ 3 ∈ ℬ 3 := by
      simpa only [smul_eq_mul] using SetLike.pow_mem_graded 3 xi_mem
    let tᵢ : Γ(G, ⊤) :=
      ((Scheme.Modules.pullbackPushforwardAdjunction p2).unit.app
        (Proj.twistingSheaf ℬ 3)).app ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf ℬ (j := 3) rfl ⊤
            ⟨(MvPolynomial.X (R := ℂ) i) ^ 3, xi3_mem⟩)
    let τ : Γ(L, ⊤) := T.2 ⊤ sₖ tᵢ
    let η : Γ((Scheme.Modules.pullback j).obj L, ⊤) :=
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app L).app ⊤ τ
    let ησ : Γ((Scheme.Modules.pullback j).obj L, ⊤) :=
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app L).app ⊤ σ
    let f := universalCubicChartEquation k i
    ησ =
      (Scheme.ΓSpecIso
        (CommRingCat.of (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ]
          Away ℬ (MvPolynomial.X i)))).inv f • η := by
  let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
  let Vdual := V →ₗ[ℂ] ℂ
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
  let : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  let ℬ := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let : GradedRing ℬ := inferInstance
  let ιS := SymmetricAlgebra.ι ℂ Vdual
  let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
    (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
  let : Algebra ℂ (Away 𝒜 (ιS (dualForm k.1))) :=
    HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
  let : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
    HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
  let : Fintype {d : Fin 6 →₀ ℕ // d.degree = 3} :=
    (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype
  dsimp only
  have hf := cubic_generator_fst k i
  dsimp only at hf
  erw [Scheme.Hom.pullbackSections_apply, Scheme.Hom.pullbackSections_apply] at hf
  have hs := cubic_generator_snd k i
  dsimp only at hs
  erw [Scheme.Hom.pullbackSections_apply, Scheme.Hom.pullbackSections_apply] at hs
  have H := chart_tensor_sum (universalCubicChartImmersion k i) _ _ _ _
    hf hs _ _ _ _
    (cubic_section_fst k i) (cubic_section_snd k i)
  refine H.trans ?_
  congr 1
  exact chart_coefficient_sum_spec ℂ _ _ _ _

@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization"]
theorem «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization»
    (k : {d : Fin 6 →₀ ℕ // d.degree = 3}) (i : Fin 6) :
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    let Vdual := V →ₗ[ℂ] ℂ
    let S := SymmetricAlgebra ℂ Vdual
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    let P := pullback PV.hom P5.hom
    let p1 : P ⟶ Proj 𝒜 := pullback.fst PV.hom P5.hom
    let p2 : P ⟶ Proj ℬ := pullback.snd PV.hom P5.hom
    let ιS : Vdual →ₗ[ℂ] S := SymmetricAlgebra.ι ℂ Vdual
    let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
      (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
    letI : Algebra ℂ (Away 𝒜 (ιS (dualForm k.1))) :=
      HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
    letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
      HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
    let j := universalCubicChartImmersion k i
    let Y := Spec (.of (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ] Away ℬ (MvPolynomial.X i)))
    let F : P.Modules :=
      (Scheme.Modules.pullback p1).obj (Proj.twistingSheaf 𝒜 1)
    let G : P.Modules :=
      (Scheme.Modules.pullback p2).obj (Proj.twistingSheaf ℬ 3)
    let T :=
      «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
        P F G
    let L :=
      «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1
    let σ :=
      «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».2
    let sₖ : Γ(F, ⊤) :=
      ((Scheme.Modules.pullbackPushforwardAdjunction p1).unit.app
        (Proj.twistingSheaf 𝒜 1)).app ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
            ⟨ιS (dualForm k.1), by
              exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual (dualForm k.1)⟩)
    let xi_mem : MvPolynomial.X (R := ℂ) i ∈ ℬ 1 :=
      MvPolynomial.isHomogeneous_X _ _
    let xi3_mem : (MvPolynomial.X (R := ℂ) i) ^ 3 ∈ ℬ 3 := by
      simpa only [smul_eq_mul] using SetLike.pow_mem_graded 3 xi_mem
    let tᵢ : Γ(G, ⊤) :=
      ((Scheme.Modules.pullbackPushforwardAdjunction p2).unit.app
        (Proj.twistingSheaf ℬ 3)).app ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf ℬ (j := 3) rfl ⊤
            ⟨(MvPolynomial.X (R := ℂ) i) ^ 3, xi3_mem⟩)
    let τ : Γ(L, ⊤) := T.2 ⊤ sₖ tᵢ
    let η : Γ((Scheme.Modules.pullback j).obj L, ⊤) :=
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app L).app ⊤ τ
    let ησ : Γ((Scheme.Modules.pullback j).obj L, ⊤) :=
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app L).app ⊤ σ
    let f := universalCubicChartEquation k i
    (∃ φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶
        (Scheme.Modules.pullback j).obj L,
      φ.app ⊤ (1 : Γ(Y, ⊤)) = η ∧ IsIso φ) ∧
      ησ =
        (Scheme.ΓSpecIso
          (CommRingCat.of (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ]
            Away ℬ (MvPolynomial.X i)))).inv f • η := by
  have h1 := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.chart_trivialization_iso» k i
  dsimp only at h1
  erw [Scheme.Hom.pullbackSections_apply, Scheme.Hom.pullbackSections_apply,
    Scheme.Hom.pullbackSections_apply] at h1
  exact ⟨h1, «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.chart_section_formula» k i⟩
