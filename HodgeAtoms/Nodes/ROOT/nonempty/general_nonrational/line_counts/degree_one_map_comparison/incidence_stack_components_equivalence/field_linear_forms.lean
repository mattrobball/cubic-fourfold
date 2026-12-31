module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_embedding.projective_line_degree_one_linear_forms
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.GradedNaturality

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A coordinate family generating the unit ideal makes the irrelevant ideal map to the unit ideal
under evaluation followed by global sections of its spectrum. -/
theorem irrelevant_ideal_map_eval₂Hom_eq_top
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type}
    (x : ι → A) (hx : Ideal.span (Set.range x) = ⊤) :
    (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι R)).toIdeal.map
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.comp
        (MvPolynomial.eval₂Hom (algebraMap R A) x)) = ⊤ := by
  let eA := Scheme.ΓSpecIso (CommRingCat.of A)
  let ev := MvPolynomial.eval₂Hom (algebraMap R A) x
  rw [eq_top_iff, ← Ideal.map_top eA.inv.hom, ← hx, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  have hX := Ideal.mem_map_of_mem (eA.inv.hom.comp ev)
    (HomogeneousIdeal.mem_irrelevant_of_mem (MvPolynomial.homogeneousSubmodule ι R)
      Nat.zero_lt_one (MvPolynomial.isHomogeneous_X R i))
  simpa [ev] using hX

/-- The coordinate point of projective space over `R`, read in the model `Proj R[T_i]`,
is the map defined by global sections sending `T_i` to `x_i`. -/
theorem projectiveCoordinatePoint_comp_projectiveSpaceProjIso_inv
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type}
    (x : ι → A) (hx : Ideal.span (Set.range x) = ⊤) :
    projectiveCoordinatePoint (R := R) x hx ≫ (projectiveSpaceProjIso ι R).inv =
      Proj.fromOfGlobalSections (MvPolynomial.homogeneousSubmodule ι R)
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.comp
          (MvPolynomial.eval₂Hom (algebraMap R A) x))
        (irrelevant_ideal_map_eval₂Hom_eq_top (R := R) (A := A) x hx) := by
  let R₀ := ULift.{0, 0} ℤ
  let a : R₀ →+* R := (Int.castRingHom R).comp ULift.ringEquiv.toRingHom
  letI : Algebra R₀ R := a.toAlgebra
  let eA := Scheme.ΓSpecIso (CommRingCat.of A)
  let fR : MvPolynomial ι R →+* Γ(Spec (CommRingCat.of A), ⊤) :=
    eA.inv.hom.comp (MvPolynomial.eval₂Hom (algebraMap R A) x)
  let fZ : MvPolynomial ι (ULift.{0, 0} ℤ) →+* Γ(Spec (CommRingCat.of A), ⊤) :=
    eA.inv.hom.comp (MvPolynomial.eval₂Hom
      ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) x)
  have hfR : (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι R)).toIdeal.map
      fR = ⊤ := by
    simpa [fR, eA] using
      irrelevant_ideal_map_eval₂Hom_eq_top (R := R) (A := A) x hx
  let e := projectiveSpaceProjIso ι R
  let g := Proj.fromOfGlobalSections (MvPolynomial.homogeneousSubmodule ι R) fR hfR
  have hP : IsPullback (Proj.projToSpec ι R)
      (@Proj.projMap ι R₀ _ R _ a.toAlgebra)
      (Spec.map (CommRingCat.ofHom a)) (Proj.projToSpec ι R₀) :=
    @Proj.isPullback_projMap ι R₀ _ R _ a.toAlgebra
  have hinv_base : e.inv ≫ Proj.projToSpec ι R =
      ProjectiveSpace.toBase ι (Spec (CommRingCat.of R)) := by
    rw [← projectiveSpaceProjIso_hom_toBase ι R]
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hinv_proj : e.inv ≫ @Proj.projMap ι R₀ _ R _ a.toAlgebra =
      pullback.snd (terminal.from (Spec (CommRingCat.of R)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule ι R₀))) := by
    have hbase := Iso.inv_hom_id_assoc e
      (pullback.snd (terminal.from (Spec (CommRingCat.of R)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule ι (ULift.{0, 0} ℤ)))))
    have hm := congrArg (fun m => e.inv ≫ m) (projectiveSpaceProjIso_hom_snd ι R)
    exact (hbase.symm.trans hm).symm
  have hfpt_base : (projectiveCoordinatePoint (R := R) x hx ≫ e.inv) ≫
      Proj.projToSpec ι R = Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    rw [Category.assoc, hinv_base, projectiveCoordinatePoint_toBase]
  have htoSpecΓ : (Spec (CommRingCat.of A)).toSpecΓ = Spec.map eA.hom := by
    have := Scheme.isoSpec_Spec_inv (CommRingCat.of A)
    rw [← cancel_mono (Scheme.isoSpec (Spec (CommRingCat.of A))).inv]
    change (Spec (CommRingCat.of A)).isoSpec.hom ≫
        (Spec (CommRingCat.of A)).isoSpec.inv = _
    rw [Iso.hom_inv_id, this, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  have hProjToSpec_eq : Proj.projToSpec ι R =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι R) := by
    simp only [Proj.projToSpec, Proj.toSpecCoeff_def]
  have hg_base : g ≫ Proj.projToSpec ι R =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    rw [hProjToSpec_eq]
    dsimp only [g]
    rw [Proj.fromOfGlobalSections_toSpecCoeff]
    rw [htoSpecΓ]
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change eA.hom.hom (fR (algebraMap R (MvPolynomial ι R) r)) = algebraMap R A r
    have hc : eA.hom.hom (eA.inv.hom (algebraMap R A r)) = algebraMap R A r := by
      have h := congrArg (fun f : CommRingCat.of A ⟶ CommRingCat.of A =>
        f.hom (algebraMap R A r)) eA.inv_hom_id
      simpa using h
    simpa [fR, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C] using hc
  obtain ⟨hfZ, hpt_snd⟩ := projectiveCoordinatePoint_snd (R := R) x hx
  have hfpt_snd : (projectiveCoordinatePoint (R := R) x hx ≫ e.inv) ≫
      @Proj.projMap ι R₀ _ R _ a.toAlgebra =
      Proj.fromOfGlobalSections (MvPolynomial.homogeneousSubmodule ι R₀) fZ hfZ := by
    rw [Category.assoc, hinv_proj]
    simpa [fZ, eA] using hpt_snd
  have hf_eq : fR.comp (Proj.gradedMap (σ := ι) R₀ R).toRingHom = fZ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hmapC : (Proj.gradedMap (σ := ι) R₀ R).toRingHom (MvPolynomial.C r) =
          MvPolynomial.C (algebraMap R₀ R r) := by
        simp [Proj.gradedMap]
      simp only [RingHom.comp_apply, fR, fZ, hmapC,
        MvPolynomial.eval₂Hom_C]
      congr 1
      change algebraMap R A (a r) =
        ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) r
      change algebraMap R A ((Int.castRingHom R) (ULift.ringEquiv.toRingHom r)) =
        (Int.castRingHom A) (ULift.ringEquiv.toRingHom r)
      exact map_intCast (algebraMap R A) (ULift.ringEquiv.toRingHom r)
    · intro i
      have hmapX : (Proj.gradedMap (σ := ι) R₀ R).toRingHom (MvPolynomial.X i) =
          MvPolynomial.X i := by
        simp [Proj.gradedMap]
      simp only [RingHom.comp_apply, fR, fZ, hmapX,
        MvPolynomial.eval₂Hom_X']
  have hfφ : (HomogeneousIdeal.irrelevant
      (MvPolynomial.homogeneousSubmodule ι R₀)).toIdeal.map
      (fR.comp (Proj.gradedMap (σ := ι) R₀ R).toRingHom) = ⊤ := by
    rw [hf_eq]
    exact hfZ
  have hfg_proj : g ≫ @Proj.projMap ι R₀ _ R _ a.toAlgebra =
      Proj.fromOfGlobalSections (MvPolynomial.homogeneousSubmodule ι R₀) fZ hfZ := by
    change Proj.fromOfGlobalSections (MvPolynomial.homogeneousSubmodule ι R) fR hfR ≫
      Proj.map (Proj.gradedMap (σ := ι) R₀ R)
        (Proj.irrelevant_le_map_gradedMap ι R₀ R) = _
    rw [Stacks.AlgebraicGeometry.Proj.fromOfGlobalSections_comp_map
      (Proj.gradedMap (σ := ι) R₀ R) (Proj.irrelevant_le_map_gradedMap ι R₀ R)
      fR hfR hfφ]
    exact Stacks.AlgebraicGeometry.Proj.fromOfGlobalSections_congr hf_eq hfφ hfZ
  exact hP.hom_ext (hfpt_base.trans hg_base.symm) (hfpt_snd.trans hfg_proj.symm)

/-- Given a map `q : Proj K[T_0,T_1] ⟶ Proj ℂ[X_0, …, X_N]` over `Spec K → Spec ℂ`
whose pullback of `O(1)` is `O(1)` on the source, there is a lift
`h : Proj K[T_0,T_1] ⟶ Proj K[X_0, …, X_N]` over `Spec K`, compatible with the base change
map and with the twist, obtained by base change of `Proj`. -/
theorem exists_projLift_of_field_map
    (K : Type) [Field K] [Algebra ℂ K] (N : ℕ)
    (q : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
    (hq : q ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ K)))
    (hTwist : Nonempty
      ((Scheme.Modules.pullback q).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) 1) ≅
        Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1)) :
    ∃ h : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶
        Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K),
      h ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) ∧
      h ≫ Proj.projMap (Fin (N + 1)) ℂ K = q ∧
      Nonempty ((Scheme.Modules.pullback h).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1) ≅
        Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1) := by
  let σ := Fin (N + 1)
  let ℬ := MvPolynomial.homogeneousSubmodule (Fin 2) K
  let 𝒜K := MvPolynomial.homogeneousSubmodule σ K
  let 𝒜C := MvPolynomial.homogeneousSubmodule σ ℂ
  have hPB : IsPullback (Proj.projMap σ ℂ K) (Proj.toSpecCoeff 𝒜K)
      (Proj.toSpecCoeff 𝒜C) (Spec.map (CommRingCat.ofHom (algebraMap ℂ K))) := by
    have h0 := (Proj.isPullback_projMap σ ℂ K).flip
    simpa only [Proj.toSpecCoeff_def, Proj.projToSpec] using h0
  let h : Proj ℬ ⟶ Proj 𝒜K := hPB.lift q (Proj.toSpecCoeff ℬ) hq
  have h_map : h ≫ Proj.projMap σ ℂ K = q :=
    hPB.lift_fst q (Proj.toSpecCoeff ℬ) hq
  have h_over : h ≫ Proj.toSpecCoeff 𝒜K = Proj.toSpecCoeff ℬ :=
    hPB.lift_snd q (Proj.toSpecCoeff ℬ) hq
  refine ⟨h, h_over, h_map, ?_⟩
  obtain ⟨α⟩ := hTwist
  let hPull : (Scheme.Modules.pullback (Proj.projMap σ ℂ K)).obj
      (Proj.twistingSheaf 𝒜C 1) ≅ Proj.twistingSheaf 𝒜K 1 :=
    Proj.pullbackTwistingSheafIso (Proj.gradedMap (σ := σ) ℂ K)
      (Proj.irrelevant_le_map_gradedMap σ ℂ K)
      (fun j : σ => MvPolynomial.X j)
      (fun j => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
        (MvPolynomial.isHomogeneous_X ℂ j))
      (Proj.iSup_basicOpen_X_eq_top ℂ σ) 1
  refine ⟨(Scheme.Modules.pullback h).mapIso hPull.symm ≪≫
    (Scheme.Modules.pullbackComp h (Proj.projMap σ ℂ K)).app _ ≪≫
    (Scheme.Modules.pullbackCongr h_map).app _ ≪≫ α⟩

/-- Over a field `K` with an algebra structure over `ℂ`, a morphism
`h' : Proj K[T_0,T_1] ⟶ P^5_ℂ` over `Spec K → Spec ℂ` pulling back `O(1)` to `O(1)` is given
on every `K`-algebra point by six coefficients `α, β : Fin 6 → K`: the coordinates are the
linear combinations `v_0 α + v_1 β`. -/
theorem field_linear_forms
    (K : Type) [Field K] [Algebra ℂ K]
    (h' : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶
      ProjectiveSpace.{0, 0} (Fin 6) (Spec (CommRingCat.of ℂ)))
    (hOver : h' ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ K)))
    (hTwist : Nonempty
      ((Scheme.Modules.pullback (h' ≫ (standardProjectiveComparison 5).inv)).obj
        (standardProjectiveO1 5).2.obj ≅
        Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1)) :
    ∃ α β : Fin 6 → K,
      ∀ (B : Type) [CommRing B] [Algebra K B] [Algebra ℂ B] [IsScalarTower ℂ K B]
        (v : Fin 2 → B) (hv : Ideal.span (Set.range v) = ⊤),
        let w : Fin 6 → B := fun k =>
          v 0 * algebraMap K B (α k) + v 1 * algebraMap K B (β k)
        Ideal.span (Set.range w) = ⊤ ∧
          (∀ hw : Ideal.span (Set.range w) = ⊤,
            projectiveCoordinatePoint (R := K) v hv ≫
                (projectiveSpaceProjIso (Fin 2) K).inv ≫ h' =
              projectiveCoordinatePoint (R := ℂ) w hw) := by
  let 𝒜C := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let 𝒜K := MvPolynomial.homogeneousSubmodule (Fin 6) K
  let ℬK := MvPolynomial.homogeneousSubmodule (Fin 2) K
  let cmp := standardProjectiveComparison 5
  let cmpInv : ProjectiveSpace.{0, 0} (Fin 6) (Spec (CommRingCat.of ℂ)) ⟶ Proj 𝒜C :=
    cmp.inv
  let cmpHom : Proj 𝒜C ⟶ ProjectiveSpace.{0, 0} (Fin 6) (Spec (CommRingCat.of ℂ)) :=
    cmp.hom
  let q : Proj ℬK ⟶ Proj 𝒜C := h' ≫ cmpInv
  have hcmpInvHom : cmpInv ≫ cmpHom =
      𝟙 (ProjectiveSpace.{0, 0} (Fin 6) (Spec (CommRingCat.of ℂ))) :=
    Iso.inv_hom_id cmp
  have hcmpInv_toSpecCoeff : cmpInv ≫ Proj.toSpecCoeff 𝒜C =
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) := by
    have h1 : (standardProjectiveO1 5).1.hom = Proj.toSpecCoeff 𝒜C := by
      simpa [Proj.toSpecCoeff_def, Proj.projToSpec, 𝒜C] using
        standardProjectiveO1_hom_eq_projToSpec 5
    have h2 : (standardProjectiveComparison 5).inv ≫ Proj.toSpecCoeff 𝒜C =
        ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) := by
      rw [← h1]
      exact standardProjectiveComparison_inv_toBase 5
    exact h2
  have hq : q ≫ Proj.toSpecCoeff 𝒜C =
      Proj.toSpecCoeff ℬK ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) := by
    dsimp only [q]
    rw [Category.assoc, hcmpInv_toSpecCoeff]
    exact hOver
  have hTwistq : Nonempty
      ((Scheme.Modules.pullback q).obj (Proj.twistingSheaf 𝒜C 1) ≅
        Proj.twistingSheaf ℬK 1) := by
    have h1 : (standardProjectiveO1 5).2.obj =
        Proj.twistingSheaf 𝒜C 1 := by
      simpa [𝒜C] using standardProjectiveO1_snd_obj 5
    have hq_eq : q = h' ≫ (standardProjectiveComparison 5).inv := rfl
    exact hq_eq.symm ▸ (h1 ▸ hTwist)
  obtain ⟨h, hOverK, hMapQ, hTwistK⟩ :=
    exists_projLift_of_field_map K 5 q hq hTwistq
  obtain ⟨L, ψ, hIrrel, hSurj, hConst, hX, hEq⟩ :=
    projectiveLineDegreeOneLinearForms K 5 h hOverK hTwistK
  let α : Fin 6 → K := fun k => (L k).val.coeff (Finsupp.single 0 1)
  let β : Fin 6 → K := fun k => (L k).val.coeff (Finsupp.single 1 1)
  have hLform : ∀ k : Fin 6, (L k : MvPolynomial (Fin 2) K) =
      MvPolynomial.C (α k) * MvPolynomial.X 0 +
        MvPolynomial.C (β k) * MvPolynomial.X 1 := by
    intro k
    have hhom : (L k : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
      (MvPolynomial.mem_homogeneousSubmodule 1 _).mp (L k).2
    rw [← MvPolynomial.homogeneousComponent_eq_self hhom,
      MvPolynomial.homogeneousComponent_one_eq_sum]
    simp [Fin.sum_univ_two, MvPolynomial.smul_eq_C_mul, α, β]
  refine ⟨α, β, ?_⟩
  intro B _ _ _ _ v hv
  let w : Fin 6 → B := fun k =>
    v 0 * algebraMap K B (α k) + v 1 * algebraMap K B (β k)
  change Ideal.span (Set.range w) = ⊤ ∧
    (∀ hw : Ideal.span (Set.range w) = ⊤,
      projectiveCoordinatePoint (R := K) v hv ≫
          (projectiveSpaceProjIso (Fin 2) K).inv ≫ h' =
        projectiveCoordinatePoint (R := ℂ) w hw)
  let ev : MvPolynomial (Fin 2) K →ₐ[K] B := MvPolynomial.aeval v
  have hevL : ∀ k : Fin 6, ev (L k : MvPolynomial (Fin 2) K) = w k := by
    intro k
    rw [hLform k]
    simp only [ev, w, map_add, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C]
    ring
  have hgen : Ideal.span (Set.range w) = ⊤ := by
    have hvi_mem : ∀ i : Fin 2, v i ∈ Ideal.span (Set.range w) := by
      intro i
      obtain ⟨p, hp⟩ := hSurj (MvPolynomial.X i)
      let p1 := GradedRing.proj 𝒜K 1 p
      have hmemp1 : p1 ∈ 𝒜K 1 := by
        rw [show p1 = GradedRing.proj 𝒜K 1 p from rfl, GradedRing.proj_apply]
        exact (DirectSum.decompose 𝒜K p 1).2
      have hψp1 : ψ p1 = MvPolynomial.X i := by
        rw [show p1 = GradedRing.proj 𝒜K 1 p from rfl, GradedRing.proj_apply]
        rw [GradedRingHom.map_directSumDecompose (𝒜 := 𝒜K) (ℬ := ℬK) ψ, hp]
        exact DirectSum.decompose_of_mem_same ℬK
          (show MvPolynomial.X i ∈ ℬK 1 from
            (MvPolynomial.mem_homogeneousSubmodule 1 _).2
              (MvPolynomial.isHomogeneous_X K i))
      have hp1_sum : p1 = ∑ k : Fin 6,
          MvPolynomial.C (p1.coeff (Finsupp.single k 1)) * MvPolynomial.X k := by
        rw [← MvPolynomial.homogeneousComponent_eq_self
          ((MvPolynomial.mem_homogeneousSubmodule 1 p1).mp hmemp1),
          MvPolynomial.homogeneousComponent_one_eq_sum]
        simp [MvPolynomial.smul_eq_C_mul]
      have hXi_eq : MvPolynomial.X i =
          ∑ k : Fin 6, ψ (MvPolynomial.C (p1.coeff (Finsupp.single k 1))) *
            (L k : MvPolynomial (Fin 2) K) := by
        rw [← hψp1]
        conv_lhs => rw [hp1_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, hX k]
      have hvi_sum : v i = ∑ k : Fin 6,
          ev (ψ (MvPolynomial.C (p1.coeff (Finsupp.single k 1)))) * w k := by
        have h := congrArg ev hXi_eq
        simpa [ev, hevL] using h
      rw [hvi_sum]
      refine Ideal.sum_mem _ fun k _ => ?_
      exact Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_range_self (f := w) k))
    have hle : Ideal.span (Set.range v) ≤ Ideal.span (Set.range w) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hvi_mem i
    rw [hv] at hle
    exact top_le_iff.mp hle
  refine ⟨hgen, ?_⟩
  intro hw
  have hgenw : Ideal.span (Set.range w) = ⊤ := hgen
  let eB := Scheme.ΓSpecIso (CommRingCat.of B)
  let fv : MvPolynomial (Fin 2) K →+* Γ(Spec (CommRingCat.of B), ⊤) :=
    eB.inv.hom.comp (MvPolynomial.eval₂Hom (algebraMap K B) v)
  let fw : MvPolynomial (Fin 6) ℂ →+* Γ(Spec (CommRingCat.of B), ⊤) :=
    eB.inv.hom.comp (MvPolynomial.eval₂Hom (algebraMap ℂ B) w)
  have hfv : (HomogeneousIdeal.irrelevant ℬK).toIdeal.map fv = ⊤ := by
    simpa [fv, eB, ℬK] using
      irrelevant_ideal_map_eval₂Hom_eq_top (R := K) (A := B) v hv
  have hfw : (HomogeneousIdeal.irrelevant 𝒜C).toIdeal.map fw = ⊤ := by
    simpa [fw, eB, 𝒜C] using
      irrelevant_ideal_map_eval₂Hom_eq_top (R := ℂ) (A := B) w hgenw
  have hp1 : projectiveCoordinatePoint (R := K) v hv ≫
      (projectiveSpaceProjIso (Fin 2) K).inv =
      Proj.fromOfGlobalSections ℬK fv hfv := by
    simpa [fv, eB, ℬK] using
      projectiveCoordinatePoint_comp_projectiveSpaceProjIso_inv (R := K) (A := B) v hv
  have hp5 : projectiveCoordinatePoint (R := ℂ) w hw ≫
      (projectiveSpaceProjIso (Fin 6) ℂ).inv =
      Proj.fromOfGlobalSections 𝒜C fw hfw := by
    simpa [fw, eB, 𝒜C] using
      projectiveCoordinatePoint_comp_projectiveSpaceProjIso_inv (R := ℂ) (A := B) w hw
  have hCompBase : cmpHom ≫
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      Proj.projToSpec (Fin 6) ℂ := by
    have h2 : (standardProjectiveComparison 5).inv ≫
        Proj.projToSpec (Fin 6) ℂ =
        ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) := by
      have h1 : (standardProjectiveO1 5).1.hom = Proj.projToSpec (Fin 6) ℂ :=
        standardProjectiveO1_hom_eq_projToSpec 5
      rw [← h1]
      exact standardProjectiveComparison_inv_toBase 5
    have h4 : cmpHom ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
        cmpHom ≫ ((standardProjectiveComparison 5).inv ≫
          Proj.projToSpec (Fin 6) ℂ) :=
      congrArg (fun m => cmpHom ≫ m) h2.symm
    have h5 : cmpHom ≫ ((standardProjectiveComparison 5).inv ≫
        Proj.projToSpec (Fin 6) ℂ) = Proj.projToSpec (Fin 6) ℂ :=
      Iso.hom_inv_id_assoc (standardProjectiveComparison 5) (Proj.projToSpec (Fin 6) ℂ)
    exact h4.trans h5
  have hcmp_hom : cmpHom = (projectiveSpaceProjIso (Fin 6) ℂ).hom := by
    dsimp only [ProjectiveSpace]
    apply pullback.hom_ext
    · exact hCompBase.trans (projectiveSpaceProjIso_hom_toBase (Fin 6) ℂ).symm
    · have hstd := standardProjectiveComparison_hom_snd 5
      have he6 := projectiveSpaceProjIso_hom_snd (Fin 6) ℂ
      exact hstd.trans he6.symm
  have hcmp_inv : cmpInv = (projectiveSpaceProjIso (Fin 6) ℂ).inv := by
    apply Iso.inv_ext' (f := projectiveSpaceProjIso (Fin 6) ℂ) (g := cmpInv)
    have h2 : cmpHom ≫ cmpInv = 𝟙 (Proj 𝒜C) :=
      Iso.hom_inv_id (standardProjectiveComparison 5)
    rw [← hcmp_hom]
    exact h2
  have hp5' : projectiveCoordinatePoint (R := ℂ) w hw ≫ cmpInv =
      Proj.fromOfGlobalSections 𝒜C fw hfw := by
    rw [hcmp_inv]
    exact hp5
  have hfwK_eq : fv.comp ψ.toRingHom =
      eB.inv.hom.comp (MvPolynomial.eval₂Hom (algebraMap K B) w) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [fv, hConst c, eB]
    · intro k
      simp [fv, hX k, hLform k, w, eB]
      ring
  have hfwK : (HomogeneousIdeal.irrelevant 𝒜K).toIdeal.map
      (fv.comp ψ.toRingHom) = ⊤ := by
    rw [hfwK_eq]
    simpa [eB, 𝒜K] using
      irrelevant_ideal_map_eval₂Hom_eq_top (R := K) (A := B) w hgenw
  have hcomp_fw : (fv.comp ψ.toRingHom).comp
      (Proj.gradedMap (σ := Fin 6) ℂ K).toRingHom = fw := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, Proj.gradedMap, MvPolynomial.map_C]
      change fv (ψ (MvPolynomial.C (algebraMap ℂ K c))) = fw (MvPolynomial.C c)
      rw [hConst (algebraMap ℂ K c)]
      simp only [fv, fw, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      congr 1
      exact (IsScalarTower.algebraMap_apply ℂ K B c).symm
    · intro k
      simp only [RingHom.comp_apply, Proj.gradedMap, MvPolynomial.map_X]
      change fv (ψ (MvPolynomial.X k)) = fw (MvPolynomial.X k)
      rw [hX k]
      simp only [fv, fw, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      have harg : MvPolynomial.eval₂Hom (algebraMap K B) v
          (L k : MvPolynomial (Fin 2) K) = w k := by
        rw [hLform k]
        simp only [map_add, map_mul, MvPolynomial.eval₂Hom_C,
          MvPolynomial.eval₂Hom_X', w]
        ring
      rw [harg]
  have hfwC : (HomogeneousIdeal.irrelevant 𝒜C).toIdeal.map
      ((fv.comp ψ.toRingHom).comp
        (Proj.gradedMap (σ := Fin 6) ℂ K).toRingHom) = ⊤ := by
    rw [hcomp_fw]
    exact hfw
  have hstep1 : Proj.fromOfGlobalSections ℬK fv hfv ≫ Proj.map ψ hIrrel =
      Proj.fromOfGlobalSections 𝒜K (fv.comp ψ.toRingHom) hfwK :=
    Stacks.AlgebraicGeometry.Proj.fromOfGlobalSections_comp_map
      ψ hIrrel fv hfv hfwK
  have hstep2 : Proj.fromOfGlobalSections 𝒜K (fv.comp ψ.toRingHom) hfwK ≫
      Proj.projMap (Fin 6) ℂ K =
      Proj.fromOfGlobalSections 𝒜C
        ((fv.comp ψ.toRingHom).comp
          (Proj.gradedMap (σ := Fin 6) ℂ K).toRingHom) hfwC := by
    change Proj.fromOfGlobalSections 𝒜K (fv.comp ψ.toRingHom) hfwK ≫
      Proj.map (Proj.gradedMap (σ := Fin 6) ℂ K)
        (Proj.irrelevant_le_map_gradedMap (Fin 6) ℂ K) = _
    exact Stacks.AlgebraicGeometry.Proj.fromOfGlobalSections_comp_map
      (Proj.gradedMap (σ := Fin 6) ℂ K)
      (Proj.irrelevant_le_map_gradedMap (Fin 6) ℂ K)
      (fv.comp ψ.toRingHom) hfwK hfwC
  have hLHS : (projectiveCoordinatePoint (R := K) v hv ≫
      (projectiveSpaceProjIso (Fin 2) K).inv ≫ h') ≫ cmpInv =
      Proj.fromOfGlobalSections 𝒜C fw hfw := by
    calc
      (projectiveCoordinatePoint (R := K) v hv ≫
          (projectiveSpaceProjIso (Fin 2) K).inv ≫ h') ≫ cmpInv
          = (projectiveCoordinatePoint (R := K) v hv ≫
              (projectiveSpaceProjIso (Fin 2) K).inv) ≫
              (h' ≫ cmpInv) := by
                simp only [Category.assoc]
        _ = Proj.fromOfGlobalSections ℬK fv hfv ≫ q := by
                rw [hp1]
        _ = Proj.fromOfGlobalSections ℬK fv hfv ≫
              (h ≫ Proj.projMap (Fin 6) ℂ K) := by
                rw [← hMapQ]
        _ = Proj.fromOfGlobalSections ℬK fv hfv ≫
              Proj.map ψ hIrrel ≫ Proj.projMap (Fin 6) ℂ K := by
                rw [hEq]
        _ = (Proj.fromOfGlobalSections ℬK fv hfv ≫
              Proj.map ψ hIrrel) ≫ Proj.projMap (Fin 6) ℂ K := by
                rw [Category.assoc]
        _ = Proj.fromOfGlobalSections 𝒜K (fv.comp ψ.toRingHom) hfwK ≫
              Proj.projMap (Fin 6) ℂ K := by
                rw [hstep1]
        _ = Proj.fromOfGlobalSections 𝒜C
              ((fv.comp ψ.toRingHom).comp
                (Proj.gradedMap (σ := Fin 6) ℂ K).toRingHom) hfwC := by
                rw [hstep2]
        _ = Proj.fromOfGlobalSections 𝒜C fw hfw := by
                exact Stacks.AlgebraicGeometry.Proj.fromOfGlobalSections_congr
                  hcomp_fw hfwC hfw
  have hcomp_after : (projectiveCoordinatePoint (R := K) v hv ≫
      (projectiveSpaceProjIso (Fin 2) K).inv ≫ h') ≫ cmpInv =
      projectiveCoordinatePoint (R := ℂ) w hw ≫ cmpInv :=
    hLHS.trans hp5'.symm
  calc
    projectiveCoordinatePoint (R := K) v hv ≫
        (projectiveSpaceProjIso (Fin 2) K).inv ≫ h'
        = ((projectiveCoordinatePoint (R := K) v hv ≫
            (projectiveSpaceProjIso (Fin 2) K).inv ≫ h') ≫ cmpInv) ≫
            cmpHom := by
              rw [Category.assoc, hcmpInvHom, Category.comp_id]
    _ = (projectiveCoordinatePoint (R := ℂ) w hw ≫ cmpInv) ≫ cmpHom := by
              rw [hcomp_after]
    _ = projectiveCoordinatePoint (R := ℂ) w hw := by
              rw [Category.assoc, hcmpInvHom, Category.comp_id]

end HodgeAtoms
