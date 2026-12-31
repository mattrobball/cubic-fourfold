module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_scheme_iso
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism.standard_open_cover
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalAmbientProjection
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra

/-!
Rescaling a nonzero cubic by a unit does not change its parameter point or its
hypersurface. For `c ∈ ℂˣ` the lines `ℂ F` and `ℂ (c F)` are equal, so they
determine the same point of `ℙV`. The principal ideals `(c F)` and `(F)` agree,
and the identity of `R` induces a graded identification `R/(c F) ≅ R/(F)`.
The induced isomorphism `H_{cF} ≅ H_F` identifies the canonical fiber
isomorphisms with the universal hypersurface, the closed immersions into
`ℙ⁵_ℂ`, and the canonical `O(1)` pullback maps.
-/

/-- For every nonzero cubic `F` and every `c ∈ ℂˣ`, the parameter points of `F`
and `c F` agree, and the identity of `R` induces a graded isomorphism
`R/(c F) ≅ R/(F)`. The associated isomorphism `H_{cF} ≅ H_F` identifies the
canonical fiber isomorphisms, the ambient closed immersions into `ℙ⁵_ℂ`, and
the canonical `O(1)` pullback maps. -/
@[blueprint "def.cubic_fourfold.fiber_identification.rescaling_invariance"]
theorem «def.cubic_fourfold.fiber_identification.rescaling_invariance»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (c : ℂˣ) :
    let cF : MvPolynomial (Fin 6) ℂ := (c : ℂ) • F
    let hcF : cF ≠ 0 := fun hzero =>
      hF ((smul_eq_zero.mp hzero).resolve_left (Units.ne_zero c))
    let hhomC : cF ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3 :=
      Submodule.smul_mem _ (c : ℂ) hhom
    let R := MvPolynomial (Fin 6) ℂ
    let 𝒜 : ℕ → Submodule ℂ R := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing 𝒜 := MvPolynomial.gradedAlgebra
    let IF : Ideal R := Ideal.span {F}
    let IC : Ideal R := Ideal.span {cF}
    let hIF : Ideal.IsHomogeneous 𝒜 IF :=
      Ideal.homogeneous_span 𝒜 {F} (by
        intro p hp
        rcases Set.mem_singleton_iff.mp hp with rfl
        exact ⟨3, hhom⟩)
    let hIC : Ideal.IsHomogeneous 𝒜 IC :=
      Ideal.homogeneous_span 𝒜 {cF} (by
        intro p hp
        rcases Set.mem_singleton_iff.mp hp with rfl
        exact ⟨3, hhomC⟩)
    let Bf := TauCeti.GradedAlgebra.quotientPiece 𝒜 IF
    let Bc := TauCeti.GradedAlgebra.quotientPiece 𝒜 IC
    letI : GradedAlgebra Bf :=
      TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 IF hIF
    letI : GradedAlgebra Bc :=
      TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 IC hIC
    let qF : 𝒜 →+*ᵍ Bf :=
      { toRingHom := (Ideal.Quotient.mkₐ ℂ IF).toRingHom
        map_mem := fun {_ x} hx =>
          TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 IF hx }
    let qC : 𝒜 →+*ᵍ Bc :=
      { toRingHom := (Ideal.Quotient.mkₐ ℂ IC).toRingHom
        map_mem := fun {_ x} hx =>
          TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 IC hx }
    let hqF : HomogeneousIdeal.irrelevant Bf ≤
        (HomogeneousIdeal.irrelevant 𝒜).map qF := by
      show (HomogeneousIdeal.irrelevant Bf).toIdeal ≤
        ((HomogeneousIdeal.irrelevant 𝒜).map qF).toIdeal
      rw [HomogeneousIdeal.toIdeal_irrelevant_le]
      intro i hi y hy
      obtain ⟨x, hx, hxy⟩ :=
        (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 IF).mp hy
      rw [← hxy]
      exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hx)
    let hqC : HomogeneousIdeal.irrelevant Bc ≤
        (HomogeneousIdeal.irrelevant 𝒜).map qC := by
      show (HomogeneousIdeal.irrelevant Bc).toIdeal ≤
        ((HomogeneousIdeal.irrelevant 𝒜).map qC).toIdeal
      rw [HomogeneousIdeal.toIdeal_irrelevant_le]
      intro i hi y hy
      obtain ⟨x, hx, hxy⟩ :=
        (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 IC).mp hy
      rw [← hxy]
      exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hx)
    let jF : Proj Bf ⟶ Proj 𝒜 := Proj.map qF hqF
    let jC : Proj Bc ⟶ Proj 𝒜 := Proj.map qC hqC
    let U := «def.parameter_space_of_cubics.universal_hypersurface»
    let O_P5 : (Proj 𝒜).Modules := Proj.twistingSheaf 𝒜 1
    let δF :=
      Proj.pullbackTwistingSheafMap
        qF hqF 1
    let δC :=
      Proj.pullbackTwistingSheafMap
        qC hqC 1
    (∀ b : Spec (CommRingCat.of ℂ) ⟶
        «def.parameter_space_of_cubics.projective_space_of_forms».left,
        HodgeAtoms.IsCubicFormPoint F hhom b ↔
          HodgeAtoms.IsCubicFormPoint cF hhomC b) ∧
    (∀ (bF bC : Spec (CommRingCat.of ℂ) ⟶
        «def.parameter_space_of_cubics.projective_space_of_forms».left),
        HodgeAtoms.IsCubicFormPoint F hhom bF →
          HodgeAtoms.IsCubicFormPoint cF hhomC bC → bF = bC) ∧
    ∀ b : Spec (CommRingCat.of ℂ) ⟶
        «def.parameter_space_of_cubics.projective_space_of_forms».left,
      HodgeAtoms.IsCubicFormPoint F hhom b →
        let iX : pullback U.hom b ⟶ Proj 𝒜 :=
          pullback.fst U.hom b ≫ HodgeAtoms.universalAmbientProjection
        ∃ (φ : Bc →+*ᵍ Bf) (ψ : Bf →+*ᵍ Bc)
          (hφ : HomogeneousIdeal.irrelevant Bf ≤
            (HomogeneousIdeal.irrelevant Bc).map φ)
          (hψ : HomogeneousIdeal.irrelevant Bc ≤
            (HomogeneousIdeal.irrelevant Bf).map ψ)
          (hEm : Proj.map ψ hψ ≫ jF = jC),
          φ.toRingHom.comp (Ideal.Quotient.mk IC) = Ideal.Quotient.mk IF ∧
          ψ.toRingHom.comp (Ideal.Quotient.mk IF) = Ideal.Quotient.mk IC ∧
          φ.comp ψ = GradedRingHom.id Bf ∧
          ψ.comp φ = GradedRingHom.id Bc ∧
          Proj.map ψ hψ ≫ Proj.map φ hφ = 𝟙 (Proj Bc) ∧
          Proj.map φ hφ ≫ Proj.map ψ hψ = 𝟙 (Proj Bf) ∧
          Proj.map φ hφ ≫ jC = jF ∧
          (∃! eF : pullback U.hom b ≅ Proj Bf, eF.hom ≫ jF = iX) ∧
          (∃! eC : pullback U.hom b ≅ Proj Bc, eC.hom ≫ jC = iX) ∧
          (∀ (eF : pullback U.hom b ≅ Proj Bf) (eC : pullback U.hom b ≅ Proj Bc)
            (hXF : eF.hom ≫ jF = iX) (hXC : eC.hom ≫ jC = iX),
            eC.hom ≫ Proj.map ψ hψ = eF.hom ∧
            ∀ (hIso : eC.hom ≫ Proj.map ψ hψ = eF.hom),
              (Scheme.Modules.pullbackCongr (hXC.trans hXF.symm)).hom.app O_P5 ≫
                  (Scheme.Modules.pullbackComp eF.hom jF).inv.app O_P5 ≫
                  (Scheme.Modules.pullback eF.hom).map δF ≫
                  (Scheme.Modules.pullbackCongr hIso.symm).hom.app
                    (Proj.twistingSheaf Bf 1) ≫
                  (Scheme.Modules.pullbackComp eC.hom (Proj.map ψ hψ)).inv.app
                    (Proj.twistingSheaf Bf 1) ≫
                  (Scheme.Modules.pullback eC.hom).map
                    (Proj.pullbackTwistingSheafMap
                      ψ hψ 1) =
                (Scheme.Modules.pullbackComp eC.hom jC).inv.app O_P5 ≫
                  (Scheme.Modules.pullback eC.hom).map δC) ∧
          IsIso δF ∧ IsIso δC ∧
          IsIso (Proj.pullbackTwistingSheafMap
            ψ hψ 1) ∧
          δC =
            (Scheme.Modules.pullbackCongr hEm.symm).hom.app O_P5 ≫
              (Scheme.Modules.pullbackComp (Proj.map ψ hψ) jF).inv.app O_P5 ≫
              (Scheme.Modules.pullback (Proj.map ψ hψ)).map δF ≫
              Proj.pullbackTwistingSheafMap
                ψ hψ 1 := by
  have scale : ∀ (v : ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) (a : ℂ) (n : ℕ)
      (s : SymmetricAlgebra ℂ (↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) →ₗ[ℂ] ℂ)),
      s ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
        (↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) →ₗ[ℂ] ℂ) n →
      SymmetricAlgebra.lift (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) (a • v)) s =
        a ^ n * SymmetricAlgebra.lift (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) v) s := by
    intro v a n s hs
    rw [map_smul]
    generalize LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) v = L
    rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span] at hs
    induction hs using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨l, rfl, rfl⟩ := hp
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.prod_cons, map_mul, ih, List.length_cons,
          SymmetricAlgebra.lift_ι_apply, LinearMap.smul_apply, smul_eq_mul]
        ring
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy, mul_add]
    | smul r x _ hx =>
      simp only [map_smul, hx, smul_eq_mul]
      ring
  have specUnique : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ))
      (a b : Spec (CommRingCat.of ℂ) ⟶ X), a ≫ π = 𝟙 _ → b ≫ π = 𝟙 _ →
      a.base (IsLocalRing.closedPoint ℂ) = b.base (IsLocalRing.closedPoint ℂ) → a = b := by
    intro X π a b ha hb hab
    have key : ∀ (x y : X) (_ : x = y) (t : X.residueField x ⟶ CommRingCat.of ℂ)
        (t' : X.residueField y ⟶ CommRingCat.of ℂ),
        (Spec.map t ≫ X.fromSpecResidueField x) ≫ π = 𝟙 _ →
        (Spec.map t' ≫ X.fromSpecResidueField y) ≫ π = 𝟙 _ →
        Spec.map t ≫ X.fromSpecResidueField x = Spec.map t' ≫ X.fromSpecResidueField y := by
      rintro x _ rfl t t' h h'
      obtain ⟨u, hu⟩ : ∃ u, X.fromSpecResidueField x ≫ π = Spec.map u :=
        ⟨Spec.preimage _, (Spec.map_preimage _).symm⟩
      have h1 : u ≫ t = 𝟙 _ := Spec.map_injective (by
        simpa [Spec.map_comp, hu] using h)
      have h2 : u ≫ t' = 𝟙 _ := Spec.map_injective (by
        simpa [Spec.map_comp, hu] using h')
      have h1z : ∀ w : ℂ, t.hom (u.hom w) = w := fun w => by
        simpa using congr($(h1).hom w)
      have h2z : ∀ w : ℂ, t'.hom (u.hom w) = w := fun w => by
        simpa using congr($(h2).hom w)
      have htt : t = t' := by
        ext z
        have hz : u.hom (t.hom z) = z := t.hom.injective (h1z _)
        rw [← hz, h1z, h2z]
      rw [htt]
    have ea := (Scheme.SpecToEquivOfField ℂ X).left_inv a
    have eb := (Scheme.SpecToEquivOfField ℂ X).left_inv b
    exact ea.symm.trans ((key _ _ hab _ _ ((congrArg (· ≫ π) ea).trans ha)
      ((congrArg (· ≫ π) eb).trans hb)).trans eb)
  have adj : ∀ {X Y Z : Scheme.{0}} (g : X ⟶ Y) (f : Y ⟶ Z) (m : X ⟶ Z) (hm : g ≫ f = m)
      (M : Z.Modules) (N : Y.Modules) (P : X.Modules)
      (tf : M ⟶ (Scheme.Modules.pushforward f).obj N)
      (tg : N ⟶ (Scheme.Modules.pushforward g).obj P)
      (tm : M ⟶ (Scheme.Modules.pushforward m).obj P),
      tm ≫ (Scheme.Modules.pushforwardCongr hm.symm).hom.app P =
        tf ≫ (Scheme.Modules.pushforward f).map tg ≫
          (Scheme.Modules.pushforwardComp g f).hom.app P →
      ((Scheme.Modules.pullbackPushforwardAdjunction m).homEquiv _ _).symm tm =
        (Scheme.Modules.pullbackCongr hm.symm).hom.app M ≫
          (Scheme.Modules.pullbackComp g f).inv.app M ≫
          (Scheme.Modules.pullback g).map
            (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm tf) ≫
          ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm tg := by
    intro X Y Z g f m hm M N P tf tg tm h
    subst hm
    obtain ⟨A, rfl⟩ := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).surjective tf
    obtain ⟨B, rfl⟩ := ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).surjective tg
    simp only [Equiv.symm_apply_apply]
    apply ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)).homEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    have hc : (Scheme.Modules.pushforwardCongr (rfl : g ≫ f = g ≫ f)).hom.app P = 𝟙 _ := by
      ext U x : 3
      simp only [Scheme.Modules.pushforwardCongr_hom_app_app]
      erw [eqToHom_refl, op_id, P.presheaf.map_id]
      rfl
    have h' : tm = ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N) A ≫
        (Scheme.Modules.pushforward f).map
          (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv N P) B) ≫
        (Scheme.Modules.pushforwardComp g f).hom.app P := by
      have h2 := h
      erw [hc, Category.comp_id] at h2
      exact h2
    rw [h']
    have hcp : (Scheme.Modules.pullbackCongr (rfl : g ≫ f = g ≫ f)).hom.app M = 𝟙 _ := by
      simp [Scheme.Modules.pullbackCongr]
    erw [hcp, Category.id_comp]
    simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
    rw [Scheme.Modules.unit_comp_pushforward_map_pullbackComp_inv_app_assoc]
    have n1 := (Scheme.Modules.pushforwardComp g f).hom.naturality
      ((Scheme.Modules.pullback g).map A)
    have n2 := (Scheme.Modules.pushforwardComp g f).hom.naturality B
    simp only [Functor.comp_map] at n1 n2
    have u := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.naturality A
    simp only [Functor.id_map, Functor.comp_map] at u
    have u' : (Scheme.Modules.pushforward f).map A ≫
        (Scheme.Modules.pushforward f).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N) =
        (Scheme.Modules.pushforward f).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
            ((Scheme.Modules.pullback f).obj M)) ≫
        (Scheme.Modules.pushforward f).map
          ((Scheme.Modules.pushforward g).map ((Scheme.Modules.pullback g).map A)) := by
      rw [← Functor.map_comp, ← Functor.map_comp, u]
    rw [← reassoc_of% n1, ← n2, reassoc_of% u']
  have coh : ∀ {X B B' P : Scheme.{0}} (eC : X ⟶ B) (m : B ⟶ B') (eF : X ⟶ B') (jF : B' ⟶ P)
      (jC : B ⟶ P) (hI : eC ≫ m = eF) (hE : m ≫ jF = jC) (hX : eC ≫ jC = eF ≫ jF)
      (O : P.Modules) (TF : B'.Modules) (TC : B.Modules)
      (dF : (Scheme.Modules.pullback jF).obj O ⟶ TF)
      (t : (Scheme.Modules.pullback m).obj TF ⟶ TC),
      (Scheme.Modules.pullbackCongr hX).hom.app O ≫
          (Scheme.Modules.pullbackComp eF jF).inv.app O ≫
          (Scheme.Modules.pullback eF).map dF ≫
          (Scheme.Modules.pullbackCongr hI.symm).hom.app TF ≫
          (Scheme.Modules.pullbackComp eC m).inv.app TF ≫
          (Scheme.Modules.pullback eC).map t =
        (Scheme.Modules.pullbackComp eC jC).inv.app O ≫
          (Scheme.Modules.pullback eC).map
            ((Scheme.Modules.pullbackCongr hE.symm).hom.app O ≫
              (Scheme.Modules.pullbackComp m jF).inv.app O ≫
              (Scheme.Modules.pullback m).map dF ≫ t) := by
    intro X B B' P eC m eF jF jC hI hE hX O TF TC dF t
    subst hI hE
    have hcongr : ∀ {S T : Scheme.{0}} {a b : S ⟶ T} (p : a = b) (M : T.Modules),
        (Scheme.Modules.pullbackCongr p).hom.app M = eqToHom (by rw [p]) := by
      intro S T a b p M
      subst p
      simp [Scheme.Modules.pullbackCongr]
    have nat := (Scheme.Modules.pullbackComp eC m).inv.naturality dF
    simp only [Functor.comp_map] at nat
    simp only [hcongr, Functor.map_comp, eqToHom_refl, Category.id_comp]
    rw [reassoc_of% nat, Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc]
  intro cF hcF hhomC R 𝒜 IF IC hIF hIC Bf Bc qF qC hqF hqC jF jC U O_P5 δF δC
  letI : GradedAlgebra Bf := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 IF hIF
  letI : GradedAlgebra Bc := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 IC hIC
  have hIdeal : IC = IF := by
    apply le_antisymm
    · exact (Ideal.span_singleton_le_iff_mem _).2
        (Submodule.smul_of_tower_mem _ (c : ℂ) (Ideal.mem_span_singleton_self F))
    · refine (Ideal.span_singleton_le_iff_mem _).2 ?_
      have h := Submodule.smul_of_tower_mem IC ((c⁻¹ : ℂˣ) : ℂ)
        (Ideal.mem_span_singleton_self ((c : ℂ) • F))
      simpa [smul_smul, cF] using h
  let Vdual := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) →ₗ[ℂ] ℂ
  let symGrading := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
  have hkey : ∀ (d : ℕ) (s : SymmetricAlgebra ℂ Vdual),
      s ∈ symGrading d →
      (SymmetricAlgebra.lift (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ)
        (⟨cF, hhomC⟩ : ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3))) s = 0 ↔
      SymmetricAlgebra.lift (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ)
        (⟨F, hhom⟩ : ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3))) s = 0) := by
    intro d s hs
    have hv : (⟨cF, hhomC⟩ : ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) =
        (c : ℂ) • ⟨F, hhom⟩ := rfl
    rw [hv, scale _ _ d s hs]
    simp [Units.ne_zero]
  have hpt : ∀ b : Spec (CommRingCat.of ℂ) ⟶
      «def.parameter_space_of_cubics.projective_space_of_forms».left,
      HodgeAtoms.IsCubicFormPoint F hhom b ↔ HodgeAtoms.IsCubicFormPoint cF hhomC b := by
    intro b
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun d s hs => (h2 d s hs).trans (hkey d s hs).symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun d s hs => (h2 d s hs).trans (hkey d s hs)⟩
  have huniq : ∀ (bF bC : Spec (CommRingCat.of ℂ) ⟶
      «def.parameter_space_of_cubics.projective_space_of_forms».left),
      HodgeAtoms.IsCubicFormPoint F hhom bF →
        HodgeAtoms.IsCubicFormPoint cF hhomC bC → bF = bC := by
    intro bF bC hbF hbC
    letI : GradedRing symGrading :=
      TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    refine specUnique «def.parameter_space_of_cubics.projective_space_of_forms».hom
      bF bC hbF.1 hbC.1 ?_
    refine ProjectiveSpectrum.ext (𝒜 := symGrading) ?_
    refine HomogeneousIdeal.ext' fun d s hs => ?_
    exact (hbF.2 d s hs).trans ((hkey d s hs).symm.trans (hbC.2 d s hs).symm)
  refine ⟨hpt, huniq, ?_⟩
  intro b hb iX
  let ψ : Bf →+*ᵍ Bc :=
    { toRingHom := Ideal.Quotient.factor hIdeal.ge
      map_mem := fun {i y} hy => by
        obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 IF).mp hy
        exact TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 IC hx }
  let φ : Bc →+*ᵍ Bf :=
    { toRingHom := Ideal.Quotient.factor hIdeal.le
      map_mem := fun {i y} hy => by
        obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 IC).mp hy
        exact TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 IF hx }
  have hψ : HomogeneousIdeal.irrelevant Bc ≤ (HomogeneousIdeal.irrelevant Bf).map ψ := by
    show (HomogeneousIdeal.irrelevant Bc).toIdeal ≤
      ((HomogeneousIdeal.irrelevant Bf).map ψ).toIdeal
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi y hy
    obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 IC).mp hy
    exact Ideal.mem_map_of_mem ψ (x := Ideal.Quotient.mk IF x)
      (HomogeneousIdeal.mem_irrelevant_of_mem Bf hi
        (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 IF hx))
  have hφ : HomogeneousIdeal.irrelevant Bf ≤ (HomogeneousIdeal.irrelevant Bc).map φ := by
    show (HomogeneousIdeal.irrelevant Bf).toIdeal ≤
      ((HomogeneousIdeal.irrelevant Bc).map φ).toIdeal
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi y hy
    obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 IF).mp hy
    exact Ideal.mem_map_of_mem φ (x := Ideal.Quotient.mk IC x)
      (HomogeneousIdeal.mem_irrelevant_of_mem Bc hi
        (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 IC hx))
  have eψ : ψ.comp qF = qC := GradedRingHom.ext fun _ => rfl
  have eφ : φ.comp qC = qF := GradedRingHom.ext fun _ => rfl
  have hφψ : φ.comp ψ = GradedRingHom.id Bf := GradedRingHom.ext fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl
  have hψφ : ψ.comp φ = GradedRingHom.id Bc := GradedRingHom.ext fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl
  have hEm : Proj.map ψ hψ ≫ jF = jC := by
    rw [← Proj.map_comp qF ψ hqF hψ]
    congr 1
  have hEmφ : Proj.map φ hφ ≫ jC = jF := by
    rw [← Proj.map_comp qC φ hqC hφ]
    congr 1
  have hmap1 : Proj.map ψ hψ ≫ Proj.map φ hφ = 𝟙 (Proj Bc) := by
    rw [← Proj.map_comp φ ψ hφ hψ, ← Proj.map_id]
    congr 1
  have hmap2 : Proj.map φ hφ ≫ Proj.map ψ hψ = 𝟙 (Proj Bf) := by
    rw [← Proj.map_comp ψ φ hψ hφ, ← Proj.map_id]
    congr 1
  have hδ : δC =
      (Scheme.Modules.pullbackCongr hEm.symm).hom.app O_P5 ≫
        (Scheme.Modules.pullbackComp (Proj.map ψ hψ) jF).inv.app O_P5 ≫
        (Scheme.Modules.pullback (Proj.map ψ hψ)).map δF ≫
        Proj.pullbackTwistingSheafMap ψ hψ 1 := by
    have eδF : δF = ((Scheme.Modules.pullbackPushforwardAdjunction jF).homEquiv _ _).symm
        (Proj.twistingSheafMap qF hqF 1) :=
      (Equiv.eq_symm_apply _).2 ((Adjunction.homEquiv_unit _ _ _ _).trans
        (Proj.unit_app_comp_pushforward_map_pullbackTwistingSheafMap qF hqF 1))
    have eδC : δC = ((Scheme.Modules.pullbackPushforwardAdjunction jC).homEquiv _ _).symm
        (Proj.twistingSheafMap qC hqC 1) :=
      (Equiv.eq_symm_apply _).2 ((Adjunction.homEquiv_unit _ _ _ _).trans
        (Proj.unit_app_comp_pushforward_map_pullbackTwistingSheafMap qC hqC 1))
    have eδψ : Proj.pullbackTwistingSheafMap ψ hψ 1 =
        ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _).symm
          (Proj.twistingSheafMap ψ hψ 1) :=
      (Equiv.eq_symm_apply _).2 ((Adjunction.homEquiv_unit _ _ _ _).trans
        (Proj.unit_app_comp_pushforward_map_pullbackTwistingSheafMap ψ hψ 1))
    rw [eδC, eδF, eδψ]
    refine adj (Proj.map ψ hψ) jF jC hEm O_P5 (Proj.twistingSheaf Bf 1) (Proj.twistingSheaf Bc 1)
      (Proj.twistingSheafMap qF hqF 1) (Proj.twistingSheafMap ψ hψ 1)
      (Proj.twistingSheafMap qC hqC 1) ?_
    have key : ∀ (h : 𝒜 →+*ᵍ Bc) (hh : HomogeneousIdeal.irrelevant Bc ≤
        (HomogeneousIdeal.irrelevant 𝒜).map h) (_ : ψ.comp qF = h)
        (hE : Proj.map ψ hψ ≫ jF = Proj.map h hh),
        Proj.twistingSheafMap h hh 1 ≫
            (Scheme.Modules.pushforwardCongr hE.symm).hom.app (Proj.twistingSheaf Bc 1) =
          Proj.twistingSheafMap qF hqF 1 ≫
            (Scheme.Modules.pushforward jF).map (Proj.twistingSheafMap ψ hψ 1) ≫
            (Scheme.Modules.pushforwardComp (Proj.map ψ hψ) jF).hom.app
              (Proj.twistingSheaf Bc 1) := by
      rintro _ hh rfl hE
      exact Proj.twistingSheafMap_comp qF hqF ψ hψ 1
    exact key qC hqC eψ hEm
  have hX1 : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 6) ℂ) ∈ 𝒜 1 :=
    fun i => MvPolynomial.isHomogeneous_X ℂ i
  have hcov : ⨆ i : Fin 6, Proj.basicOpen 𝒜 (MvPolynomial.X i) = ⊤ :=
    proj_mvPolynomial_iSup_basicOpen_X_eq_top
  have hδFIso : IsIso δF :=
    Proj.isIso_pullbackTwistingSheafMap qF hqF MvPolynomial.X hX1 hcov 1
  have hδCIso : IsIso δC :=
    Proj.isIso_pullbackTwistingSheafMap qC hqC MvPolynomial.X hX1 hcov 1
  have hcovF : ⨆ i : Fin 6, Proj.basicOpen Bf (qF (MvPolynomial.X i)) = ⊤ := by
    have h : ⨆ i : Fin 6, Proj.map qF hqF ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i) = ⊤ := by
      rw [← Scheme.Hom.preimage_iSup, hcov, Scheme.Hom.preimage_top]
    calc
      _ = ⨆ i : Fin 6, Proj.map qF hqF ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i) :=
        iSup_congr fun i => (Proj.map_preimage_basicOpen qF hqF _).symm
      _ = ⊤ := h
  have hψIso : IsIso (Proj.pullbackTwistingSheafMap ψ hψ 1) :=
    Proj.isIso_pullbackTwistingSheafMap ψ hψ (fun i => qF (MvPolynomial.X i))
      (fun i => qF.map_mem (hX1 i)) hcovF 1
  have hpC := (hpt b).1 hb
  obtain ⟨eF0, hF0, -⟩ := «def.cubic_fourfold.fiber_identification.fiber_scheme_iso» F hF hhom b hb
  obtain ⟨eC0, hC0, -⟩ :=
    «def.cubic_fourfold.fiber_identification.fiber_scheme_iso» cF hcF hhomC b hpC
  let eFI : pullback U.hom b ≅ Proj Bf := (Over.forget _).mapIso eF0
  let eCI : pullback U.hom b ≅ Proj Bc := (Over.forget _).mapIso eC0
  have hFI : eFI.hom ≫ jF = iX := hF0
  have hCI : eCI.hom ≫ jC = iX := hC0
  haveI : IsClosedImmersion jF :=
    HodgeAtoms.cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  haveI : IsClosedImmersion jC :=
    HodgeAtoms.cubicHypersurfaceInclusion_isClosedImmersion cF hcF hhomC
  refine ⟨φ, ψ, hφ, hψ, hEm, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl, hφψ, hψφ,
    hmap1, hmap2, hEmφ,
    ⟨eFI, hFI, fun e he => Iso.ext ((cancel_mono jF).1 (he.trans hFI.symm))⟩,
    ⟨eCI, hCI, fun e he => Iso.ext ((cancel_mono jC).1 (he.trans hCI.symm))⟩,
    ?_, hδFIso, hδCIso, hψIso, hδ⟩
  intro eF eC hXF hXC
  have hIso : eC.hom ≫ Proj.map ψ hψ = eF.hom := by
    rw [← cancel_mono jF, Category.assoc, hEm, hXC, hXF]
  refine ⟨hIso, fun hIso' => ?_⟩
  have h := coh eC.hom (Proj.map ψ hψ) eF.hom jF jC hIso' hEm (hXC.trans hXF.symm) O_P5
    (Proj.twistingSheaf Bf 1) (Proj.twistingSheaf Bc 1) δF (Proj.pullbackTwistingSheafMap ψ hψ 1)
  rw [h, ← hδ]

end
