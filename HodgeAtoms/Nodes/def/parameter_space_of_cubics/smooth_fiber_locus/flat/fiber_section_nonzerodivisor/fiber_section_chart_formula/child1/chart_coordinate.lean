module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.twist_chart_generator.local_trivialization
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.projective_space_of_forms
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.LinearAlgebra.Dual.Basis

@[expose] public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 600000 in
/-- The chart coordinate of a single pulled-back evaluation summand. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.fiber_section_chart_formula.child1.chart_coordinate"]
theorem «def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.fiber_section_chart_formula.child1.chart_coordinate»
    (y : («def.parameter_space_of_cubics.projective_space_of_forms»).left)
    (e : Module.Basis Unit
        ((«def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)
        ((moduleSpecΓFunctor (R :=
          («def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)).obj
          ((Scheme.Modules.pullback
            ((«def.parameter_space_of_cubics.projective_space_of_forms»).left.fromSpecResidueField y)).obj
            (@Proj.twistingSheaf _ _ _ _ _
              (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
                ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ))
              (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ
                ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) 1))))
    (i : Fin 6)
    (d : {d : Fin 6 →₀ ℕ // d.degree = 3}) :
  let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
  let K := PV.left.residueField y
  let 𝒜K := MvPolynomial.homogeneousSubmodule (Fin 6) K
  let 𝒜C := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let P5 := @relativeProjOverComplex ℂ _ (MvPolynomial (Fin 6) ℂ) _ _ 𝒜C MvPolynomial.gradedAlgebra
  let ySpec := PV.left.fromSpecResidueField y
  let Y := Limits.pullback ySpec (Limits.pullback.fst PV.hom P5.hom)
  let p_base : Y ⟶ Spec (CommRingCat.of K) := Limits.pullback.fst ySpec (Limits.pullback.fst PV.hom P5.hom)
  let g : Y ⟶ Limits.pullback PV.hom P5.hom := Limits.pullback.snd ySpec (Limits.pullback.fst PV.hom P5.hom)
  let p_proj := g ≫ Limits.pullback.snd PV.hom P5.hom
  let U_P5 := Proj.basicOpen 𝒜C (MvPolynomial.X i)
  let U : Y.Opens := p_proj ⁻¹ᵁ U_P5
  let AwayK := Away 𝒜K (MvPolynomial.X i)
  let AwayC := Away 𝒜C (MvPolynomial.X i)
  let memX_K := MvPolynomial.isHomogeneous_X K i
  let memX_C := MvPolynomial.isHomogeneous_X ℂ i
  let R := Γ(Y, U)
  let base : K →+* R :=
    (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
      ((p_base.app ⊤).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
  let chart : AwayC →+* R :=
    (p_proj.app U_P5).hom.comp (Proj.awayToSection 𝒜C (MvPolynomial.X i)).hom
  let P := Limits.pullback PV.hom P5.hom
  let p1 : P ⟶ PV.left := Limits.pullback.fst PV.hom P5.hom
  let p2 : P ⟶ P5.left := Limits.pullback.snd PV.hom P5.hom
  let S := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
    ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)
  let L := Proj.twistingSheaf S 1
  let M := Proj.twistingSheaf 𝒜C 3
  let pull {X Z : Scheme} (f : Z ⟶ X) (N : X.Modules) (V : X.Opens) :
      Γ(N, V) ⟶ Γ((Scheme.Modules.pullback f).obj N, f ⁻¹ᵁ V) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app V
  let Lp := (Scheme.Modules.pullback p1).obj L
  let Mp := (Scheme.Modules.pullback p2).obj M
  let Ly := (Scheme.Modules.pullback g).obj Lp
  let My := (Scheme.Modules.pullback g).obj Mp
  let T := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor» P Lp Mp
  let Ty := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor» Y Ly My
  let θ := Classical.choose («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor» g Lp Mp)
  let lc : Γ(L, ⊤) :=
    Proj.toTwistingSheaf S (j := 1) rfl ⊤
      ⟨SymmetricAlgebra.ι ℂ _ ((MvPolynomial.lcoeff ℂ d.1).comp (Submodule.subtype _)), by
        change _ ∈ LinearMap.range (SymmetricAlgebra.ι ℂ _) ^ (1 : ℕ)
        rw [pow_one]
        exact LinearMap.mem_range_self _ _⟩
  let mc : Γ(M, ⊤) :=
    Proj.toTwistingSheaf 𝒜C (j := 3) rfl ⊤
      ⟨MvPolynomial.monomial d.1 1, MvPolynomial.isHomogeneous_monomial 1 d.2⟩
  let res {X : Scheme} (N : X.Modules) {V V' : X.Opens} (h : V ≤ V') :=
    N.presheaf.map (homOfLE h).op
  let L₀ := (Scheme.Modules.pullback ySpec).obj L
  let Lb := (Scheme.Modules.pullback p_base).obj L₀
  let Me := (Scheme.Modules.pullback p_proj).obj M
  let ι₁ := (Scheme.Modules.pullbackComp p_base ySpec).app L ≪≫
    (Scheme.Modules.pullbackCongr (show p_base ≫ ySpec = g ≫ p1 from
      Limits.pullback.condition)).app L ≪≫ ((Scheme.Modules.pullbackComp g p1).app L).symm
  let ι₂ := ((Scheme.Modules.pullbackComp g p2).app M).symm
  let gen : Γ(M, ⊤) := Proj.toTwistingSheaf 𝒜C (j := 3) rfl ⊤
    ⟨MvPolynomial.X i ^ 3, MvPolynomial.isHomogeneous_X_pow i 3⟩
  let sA : Γ(Ly, U) := ι₁.hom.app U (res Lb le_top (pull p_base L₀ ⊤ (e ())))
  let tB : Γ(My, U) := ι₂.hom.app U (res Me le_top (pull p_proj M ⊤ gen))
  let a := e.dualBasis () (pull ySpec L ⊤ lc)
  let scalar := ((fromZeroRingHom 𝒜K (.powers (MvPolynomial.X i))).comp
    (algebraMap K (𝒜K 0))) a
  let monomial := Away.mk 𝒜K memX_K 3 (MvPolynomial.monomial d.1 (1 : K))
    (MvPolynomial.isHomogeneous_monomial 1 d.2)
  let m := Away.mk 𝒜C memX_C 3 (MvPolynomial.monomial d.1 (1 : ℂ))
    (MvPolynomial.isHomogeneous_monomial 1 d.2)
  ∀ (φ : AwayK →+* R), φ scalar = base a → φ monomial = chart m →
    θ.hom.app U (res ((Scheme.Modules.pullback g).obj T.1) (le_top : U ≤ ⊤)
      (pull g T.1 ⊤ (T.2 ⊤ (pull p1 L ⊤ lc) (pull p2 M ⊤ mc)))) =
      φ (scalar * monomial) • Ty.2 U sA tB := by
  classical
  intro PV K 𝒜K 𝒜C P5 ySpec Y p_base g p_proj U_P5 U AwayK AwayC memX_K memX_C
    R base chart P p1 p2 S L M pull Lp Mp Ly My T Ty θ lc mc res
    L₀ Lb Me ι₁ ι₂ gen sA tB a scalar monomial m φ hscalar hmonomial
  have hθ (s : Γ(Lp, ⊤)) (t : Γ(Mp, ⊤)) :
      θ.hom.app ⊤ (pull g T.1 ⊤ (T.2 ⊤ s t)) =
        Ty.2 ⊤ (pull g Lp ⊤ s) (pull g Mp ⊤ t) :=
    Classical.choose_spec
      («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor» g Lp Mp) s t
  have hnat {X : Scheme} {N N' : X.Modules} (u : N ⟶ N') {V V' : X.Opens}
      (h : V ≤ V') (s : Γ(N, V')) :
      res N' h (u.app V' s) = u.app V (res N h s) :=
    (ConcreteCategory.congr_hom (u.mapPresheaf.naturality (homOfLE h).op) s).symm
  have hpullRes {X Z : Scheme} (f : Z ⟶ X) (N : X.Modules) {V V' : X.Opens}
      (h : V ≤ V') (s : Γ(N, V')) :
      res ((Scheme.Modules.pullback f).obj N)
          (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ V' from Set.preimage_mono h) (pull f N V' s) =
        pull f N V (res N h s) :=
    hnat ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N) h s
  have hpullComp {X X' Z : Scheme} (f : Z ⟶ X') (f' : X' ⟶ X)
      (N : X.Modules) (s : Γ(N, ⊤)) :
      ((Scheme.Modules.pullbackComp f f').inv.app N).app ⊤ (pull (f ≫ f') N ⊤ s) =
        pull f ((Scheme.Modules.pullback f').obj N) ⊤ (pull f' N ⊤ s) := by
    have key := unit_conjugateEquiv
      ((Scheme.Modules.pullbackPushforwardAdjunction f').comp
        (Scheme.Modules.pullbackPushforwardAdjunction f))
      (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ f'))
      (Scheme.Modules.pullbackComp f f').inv N
    rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at key
    exact (congrArg (fun u => u.app (⊤ : X.Opens) s) key).symm
  have hpullCongr {X Z : Scheme} {f f' : Z ⟶ X} (h : f = f')
      (N : X.Modules) (s : Γ(N, ⊤)) :
      ((Scheme.Modules.pullbackCongr h).hom.app N).app ⊤ (pull f N ⊤ s) = pull f' N ⊤ s := by
    subst f'
    rfl
  have hcancel {X : Scheme} {N N' : X.Modules} (ι : N ≅ N') (V : X.Opens)
      (s : Γ(N', V)) : ι.hom.app V (ι.inv.app V s) = s :=
    congrArg (fun u : N' ⟶ N' => u.app V s) ι.inv_hom_id
  have hpullSmul {X Z : Scheme} (f : Z ⟶ X) (N : X.Modules) (V : X.Opens)
      (b : Γ(X, V)) (s : Γ(N, V)) :
      pull f N V (b • s) = f.app V b • pull f N V s :=
    Scheme.Modules.Hom.app_smul ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N) b s
  have hpullSquare {X X₁ X₂ Z : Scheme} (f : Z ⟶ X₁) (f' : X₁ ⟶ X)
      (k : Z ⟶ X₂) (k' : X₂ ⟶ X) (comm : f ≫ f' = k ≫ k')
      (N : X.Modules) (s : Γ(N, ⊤)) :
      let α := (Scheme.Modules.pullbackComp f f').app N
      let β := (Scheme.Modules.pullbackCongr comm).app N
      let γ := (Scheme.Modules.pullbackComp k k').app N
      (α ≪≫ β ≪≫ γ.symm).hom.app ⊤
          (pull f ((Scheme.Modules.pullback f').obj N) ⊤ (pull f' N ⊤ s)) =
        pull k ((Scheme.Modules.pullback k').obj N) ⊤ (pull k' N ⊤ s) := by
    intro α β γ
    have h₁ := hpullComp f f' N s
    have h₂ := hcancel α (⊤ : Z.Opens) (pull (f ≫ f') N ⊤ s)
    have h₃ := hpullCongr comm N s
    have h₄ := hpullComp k k' N s
    refine (congrArg (fun z : Γ((Scheme.Modules.pullback f).obj
      ((Scheme.Modules.pullback f').obj N), ⊤) => (α ≪≫ β ≪≫ γ.symm).hom.app ⊤ z) h₁.symm).trans ?_
    change γ.inv.app ⊤ (β.hom.app ⊤ (α.hom.app ⊤ (α.inv.app ⊤ (pull (f ≫ f') N ⊤ s)))) = _
    exact (congrArg (fun z => γ.inv.app ⊤ (β.hom.app ⊤ z)) h₂).trans
      ((congrArg (fun z => γ.inv.app ⊤ z) h₃).trans h₄)
  have hcompL (s : Γ(L, ⊤)) :
      ι₁.hom.app ⊤ (pull p_base L₀ ⊤ (pull ySpec L ⊤ s)) =
        pull g Lp ⊤ (pull p1 L ⊤ s) :=
    hpullSquare p_base ySpec g p1 Limits.pullback.condition L s
  have hA :
      res Ly (le_top : U ≤ ⊤) (pull g Lp ⊤ (pull p1 L ⊤ lc)) = base (a) • sA := by
    let v : (moduleSpecΓFunctor (R := K)).obj L₀ := pull ySpec L ⊤ lc
    have ha : a = e.repr v () := e.dualBasis_apply () v
    let b := (Scheme.ΓSpecIso (CommRingCat.of K)).inv (a)
    let w : Γ(L₀, ⊤) := e ()
    have he : pull ySpec L ⊤ lc = b • w := by
      change v = a • e ()
      rw [ha]
      simpa only [Fintype.sum_unique] using (e.sum_repr v).symm
    refine (congrArg (fun z : Γ(Ly, ⊤) => res Ly (le_top : U ≤ ⊤) z)
      (hcompL lc).symm).trans ?_
    refine (hnat ι₁.hom (le_top : U ≤ ⊤) (pull p_base L₀ ⊤ v)).trans ?_
    change ι₁.hom.app U (res Lb (le_top : U ≤ ⊤) (pull p_base L₀ ⊤ (pull ySpec L ⊤ lc))) = _
    rw [he, hpullSmul p_base L₀ ⊤ b w]
    have hz := Scheme.Modules.map_smul Lb (homOfLE le_top : U ⟶ ⊤)
      (p_base.app ⊤ b) (pull p_base L₀ ⊤ w)
    exact (congrArg (fun z : Γ(Lb, U) => ι₁.hom.app U z) hz).trans
      (Scheme.Modules.Hom.app_smul ι₁.hom _ _)
  have hB :
      res My (le_top : U ≤ ⊤) (pull g Mp ⊤ (pull p2 M ⊤ mc)) =
        chart m • tB := by
    have hrestriction (s : Γ(M, ⊤)) :
        res Me (le_top : U ≤ ⊤) (pull p_proj M ⊤ s) =
          pull p_proj M U_P5 (res M le_top s) :=
      hpullRes p_proj M (le_top : U_P5 ≤ ⊤) s
    have hchart : res M (le_top : U_P5 ≤ ⊤) mc =
        (Proj.awayToSection 𝒜C (MvPolynomial.X i)).hom m • res M le_top gen :=
      (HodgeAtoms.«def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.twist_chart_generator.local_trivialization»
        𝒜C memX_C 3 gen (fun _ => rfl) (by decide)).2 _ _ mc (fun _ => rfl)
    rw [← hpullComp g p2 M mc]
    change res My (le_top : U ≤ ⊤) (ι₂.hom.app ⊤ (pull p_proj M ⊤ mc)) = _
    refine (hnat ι₂.hom (le_top : U ≤ ⊤) (pull p_proj M ⊤ mc)).trans ?_
    let b : Γ(P5.left, U_P5) := (Proj.awayToSection 𝒜C (MvPolynomial.X i)).hom m
    let t := pull p_proj M U_P5 (res M (le_top : U_P5 ≤ ⊤) gen)
    have hscaled : res Me (le_top : U ≤ ⊤) (pull p_proj M ⊤ mc) =
        p_proj.app U_P5 b • t :=
      (hrestriction mc).trans
        ((congrArg (fun z : Γ(M, U_P5) => pull p_proj M U_P5 z) hchart).trans
          (hpullSmul p_proj M U_P5 b (res M (le_top : U_P5 ≤ ⊤) gen)))
    exact (congrArg (fun z : Γ(Me, U) => ι₂.hom.app U z) hscaled).trans
      ((Scheme.Modules.Hom.app_smul ι₂.hom (p_proj.app U_P5 b) t).trans
        (congrArg (fun z : Γ(Me, U) => chart m • ι₂.hom.app U z) (hrestriction gen).symm))
  let Psh : PresheafOfModules (Y.presheaf ⋙ forget₂ CommRingCat RingCat) :=
    MonoidalCategory.tensorObj Ly.val My.val
  let Qsh : Y.Modules := (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj Psh
  have hsheaf : Qsh = Ty.1 := by
    change Qsh = TauCeti.SheafOfModules.tensorProduct Y.sheaf Ly My
    have h := TauCeti.SheafOfModules.tensorProduct_val Y.sheaf Ly My
    revert h
    generalize TauCeti.SheafOfModules.tensorProduct Y.sheaf Ly My = T'
    obtain ⟨_, _⟩ := T'
    intro h
    cases h
    rfl
  let j : Qsh ⟶ Ty.1 := eqToHom hsheaf
  let u : Psh ⟶ Qsh.val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app Psh
  have hTy (V : Y.Opens) (s : Γ(Ly, V)) (t : Γ(My, V)) :
      Ty.2 V s t = j.app V (u.app (Opposite.op V) (s ⊗ₜ[Γ(Y, V)] t)) := rfl
  have hTyRes (s : Γ(Ly, ⊤)) (t : Γ(My, ⊤)) :
      res Ty.1 (le_top : U ≤ ⊤) (Ty.2 ⊤ s t) =
        Ty.2 U (res Ly le_top s) (res My le_top t) := by
    simp only [hTy]
    refine (hnat j (le_top : U ≤ ⊤) (u.app (Opposite.op ⊤) (s ⊗ₜ[Γ(Y, ⊤)] t))).trans ?_
    apply congrArg (fun z : Γ(Qsh, U) => j.app U z)
    exact (PresheafOfModules.naturality_apply u (homOfLE le_top : U ⟶ ⊤).op
      (s ⊗ₜ[Γ(Y, ⊤)] t)).symm
  have hTySmul (b b' : Γ(Y, U)) (s : Γ(Ly, U)) (t : Γ(My, U)) :
      Ty.2 U (b • s) (b' • t) = (b * b') • Ty.2 U s t := by
    simp only [hTy]
    have ht : (b • s) ⊗ₜ[Γ(Y, U)] (b' • t) = (b * b') • (s ⊗ₜ[Γ(Y, U)] t) := by
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm,
        TensorProduct.smul_tmul']
    have hmap := (congrArg (fun z : Psh.obj (Opposite.op U) => u.app (Opposite.op U) z) ht).trans
      ((u.app (Opposite.op U)).hom.map_smul (b * b') (s ⊗ₜ[Γ(Y, U)] t))
    exact (congrArg (fun z : Γ(Qsh, U) => j.app U z) hmap).trans
      (Scheme.Modules.Hom.app_smul j (b * b') (u.app (Opposite.op U) (s ⊗ₜ[Γ(Y, U)] t)))
  have hterm :
      θ.hom.app U (res ((Scheme.Modules.pullback g).obj T.1) (le_top : U ≤ ⊤)
        (pull g T.1 ⊤ (T.2 ⊤ (pull p1 L ⊤ lc) (pull p2 M ⊤ mc)))) =
        (base (a) * chart m) • Ty.2 U sA tB := by
    let s := pull p1 L ⊤ lc
    let t := pull p2 M ⊤ mc
    have hn := hnat θ.hom (le_top : U ≤ ⊤) (pull g T.1 ⊤ (T.2 ⊤ s t))
    refine hn.symm.trans ?_
    exact (congrArg (fun z : Γ(Ty.1, ⊤) => res Ty.1 (le_top : U ≤ ⊤) z) (hθ s t)).trans
      ((hTyRes (pull g Lp ⊤ s) (pull g Mp ⊤ t)).trans
        ((congrArg₂ (Ty.2 U) hA hB).trans (hTySmul _ _ sA tB)))
  rw [map_mul, hscalar, hmonomial]
  exact hterm
