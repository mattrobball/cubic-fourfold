module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.rescaling_invariance
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.smooth_fiber_rational_point
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.restricted_fiber_iso
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.factor_through_open
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.cubic_krull_dim
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.rescaled_cubic_data
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.pullback_twisting_comp
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalAmbientProjection
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_scheme_iso

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra

/-!
For every nonzero cubic `F`, the scheme-theoretic fiber of the universal cubic at the
`ℂ`-point `b_F = [F]` is `Proj(R/(F))`, over `Spec ℂ` and over `ℙ⁵_ℂ`. The ambient
`O(1)` pulls back to the Serre twist on that hypersurface. Rescaling `F` does not
change the point, the hypersurface, or these identifications. The hypersurface is
smooth over `Spec ℂ` exactly when `b_F` lands in the smooth locus `B`, and then the
fiber of the restricted family `X → B` is that same smooth cubic fourfold.
-/
@[blueprint "def.cubic_fourfold.fiber_identification"]
theorem «def.cubic_fourfold.fiber_identification»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    let M := «def.parameter_space_of_cubics»
    let PV := M.1
    let B := M.2.1
    let Xfam := M.2.2.1
    let πX : Xfam ⟶ B.toScheme := M.2.2.2
    let U := «def.parameter_space_of_cubics.universal_hypersurface»
    let P5 := Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
    let R := MvPolynomial (Fin 6) ℂ
    let 𝒜 : ℕ → Submodule ℂ R := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing 𝒜 := MvPolynomial.gradedAlgebra
    let I : Ideal R := Ideal.span {F}
    let hI : Ideal.IsHomogeneous 𝒜 I :=
      Ideal.homogeneous_span 𝒜 {F} (by
        intro p hp
        rcases Set.mem_singleton_iff.mp hp with rfl
        exact ⟨3, hhom⟩)
    let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 I
    letI : GradedRing ℬ :=
      TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
    let H := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let jF : H.left ⟶ P5 := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
    let qF := Ideal.Quotient.mkₐ ℂ I
    let fF : 𝒜 →+*ᵍ ℬ :=
      { toRingHom := qF.toRingHom
        map_mem := fun {n r} hr =>
          TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hr }
    let hfF : HomogeneousIdeal.irrelevant ℬ ≤
        (HomogeneousIdeal.irrelevant 𝒜).map fF := by
      show (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤
        ((HomogeneousIdeal.irrelevant 𝒜).map fF).toIdeal
      rw [HomogeneousIdeal.toIdeal_irrelevant_le]
      intro n hn y hy
      obtain ⟨r, hr, rfl⟩ :=
        (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).1 hy
      exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hn hr)
    let δF := Proj.pullbackTwistingSheafMap fF hfF 1
    let O5 : P5.Modules := Proj.twistingSheaf 𝒜 1
    let OH : H.left.Modules := Proj.twistingSheaf ℬ 1
    ∃ (φ : ∀ b : Spec (CommRingCat.of ℂ) ⟶ PV.left,
        HodgeAtoms.IsCubicFormPoint F hhom b →
          (Over.mk (pullback.snd U.hom b) ≅ H)),
      IsClosedImmersion jF ∧
      IsIso δF ∧
      Nonempty ((Scheme.Modules.pullback jF).obj O5 ≅ OH) ∧
      (∀ b hb,
        let e := φ b hb
        let iX : pullback U.hom b ⟶ P5 :=
          pullback.fst U.hom b ≫ HodgeAtoms.universalAmbientProjection
        e.hom.left ≫ jF = iX ∧
        e.inv.left ≫ iX = jF ∧
        Nonempty ((Scheme.Modules.pullback e.hom.left).obj OH ≅
          (Scheme.Modules.pullback iX).obj O5) ∧
        (∀ hEq : e.hom.left ≫ jF = iX, IsIso
          ((Scheme.Modules.pullbackCongr hEq.symm).hom.app O5 ≫
            (Scheme.Modules.pullbackComp e.hom.left jF).inv.app O5 ≫
            (Scheme.Modules.pullback e.hom.left).map δF))) ∧
      (∀ c : ℂˣ,
        let Fc := (c : ℂ) • F
        ∃ (hFc : Fc ≠ 0)
          (hhomc : Fc ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3),
          let Ic : Ideal R := Ideal.span {Fc}
          let hIc : Ideal.IsHomogeneous 𝒜 Ic :=
            Ideal.homogeneous_span 𝒜 {Fc} (by
              intro p hp
              rcases Set.mem_singleton_iff.mp hp with rfl
              exact ⟨3, hhomc⟩)
          let ℬc := TauCeti.GradedAlgebra.quotientPiece 𝒜 Ic
          letI : GradedRing ℬc :=
            TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 Ic hIc
          let Hc := («def.parameter_space_of_cubics.cubic_hypersurface» Fc hFc hhomc).1
          let jFc : Hc.left ⟶ P5 := HodgeAtoms.cubicHypersurfaceInclusion Fc hFc hhomc
          let OHc : Hc.left.Modules := Proj.twistingSheaf ℬc 1
          let qFc := Ideal.Quotient.mkₐ ℂ Ic
          let fFc : 𝒜 →+*ᵍ ℬc :=
            { toRingHom := qFc.toRingHom
              map_mem := fun {n r} hr =>
                TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 Ic hr }
          let hfFc : HomogeneousIdeal.irrelevant ℬc ≤
              (HomogeneousIdeal.irrelevant 𝒜).map fFc := by
            show (HomogeneousIdeal.irrelevant ℬc).toIdeal ≤
              ((HomogeneousIdeal.irrelevant 𝒜).map fFc).toIdeal
            rw [HomogeneousIdeal.toIdeal_irrelevant_le]
            intro n hn y hy
            obtain ⟨r, hr, rfl⟩ :=
              (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 Ic).1 hy
            exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hn hr)
          let δFc := Proj.pullbackTwistingSheafMap fFc hfFc 1
          (∀ b, HodgeAtoms.IsCubicFormPoint F hhom b ↔
            HodgeAtoms.IsCubicFormPoint Fc hhomc b) ∧
          (∀ bC bF,
            HodgeAtoms.IsCubicFormPoint Fc hhomc bC →
              HodgeAtoms.IsCubicFormPoint F hhom bF → bC = bF) ∧
          ∃ (ψ : Hc ≅ H) (α : ℬc →+*ᵍ ℬ)
            (hα : HomogeneousIdeal.irrelevant ℬ ≤
              (HomogeneousIdeal.irrelevant ℬc).map α),
            (∀ r : R, α.toRingHom (Ideal.Quotient.mk Ic r) =
              Ideal.Quotient.mk I r) ∧
            Proj.map α hα = ψ.inv.left ∧
            let δα := Proj.pullbackTwistingSheafMap α hα 1
            ψ.hom.left ≫ jF = jFc ∧
            ψ.inv.left ≫ jFc = jF ∧
            Nonempty ((Scheme.Modules.pullback ψ.hom.left).obj OH ≅ OHc) ∧
            IsIso δFc ∧
            IsIso δα ∧
            (∀ hProj : Proj.map α hα = ψ.inv.left,
              ∀ hψ : ψ.inv.left ≫ jFc = jF, δF =
              (Scheme.Modules.pullbackCongr hψ.symm).hom.app O5 ≫
                (Scheme.Modules.pullbackComp ψ.inv.left jFc).inv.app O5 ≫
                (Scheme.Modules.pullback ψ.inv.left).map δFc ≫
                (Scheme.Modules.pullbackCongr hProj.symm).hom.app OHc ≫ δα) ∧
            ∃ φc : ∀ b : Spec (CommRingCat.of ℂ) ⟶ PV.left,
                HodgeAtoms.IsCubicFormPoint Fc hhomc b →
                  (Over.mk (pullback.snd U.hom b) ≅ Hc),
              (∀ b hbc,
                let ec := φc b hbc
                let iX : pullback U.hom b ⟶ P5 :=
                  pullback.fst U.hom b ≫ HodgeAtoms.universalAmbientProjection
                ec.hom.left ≫ jFc = iX ∧
                ec.inv.left ≫ iX = jFc) ∧
              (∀ b hb hbc,
                (φc b hbc).hom ≫ ψ.hom = (φ b hb).hom)) ∧
      (∀ b, HodgeAtoms.IsCubicFormPoint F hhom b →
        (AlgebraicGeometry.Smooth H.hom ↔
          ∃ bB : Spec (CommRingCat.of ℂ) ⟶ B.toScheme, bB ≫ B.ι = b)) ∧
      (∀ (b : Spec (CommRingCat.of ℂ) ⟶ PV.left)
        (hb : HodgeAtoms.IsCubicFormPoint F hhom b)
        (bB : Spec (CommRingCat.of ℂ) ⟶ B.toScheme)
        (hfac : bB ≫ B.ι = b),
        AlgebraicGeometry.Smooth H.hom →
        let XF : Scheme := pullback πX bB
        let iXF : XF ⟶ P5 :=
          pullback.fst πX bB ≫ pullback.fst U.hom B.ι ≫
            HodgeAtoms.universalAmbientProjection
        ∃ eX : Over.mk (pullback.snd πX bB) ≅ H,
          eX.hom.left ≫ jF = iXF ∧
          eX.inv.left ≫ iXF = jF ∧
          AlgebraicGeometry.Smooth (Over.mk (pullback.snd πX bB)).hom ∧
          topologicalKrullDim XF = (4 : WithBot ℕ∞)) := by
  intro M PV B Xfam πX U P5 R 𝒜 I hI ℬ H jF qF fF hfF δF O5 OH
  have hjF : IsClosedImmersion jF :=
    HodgeAtoms.cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  have hδF : IsIso δF :=
    («def.cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback»
      F hF hhom).2
  refine ⟨fun b hb =>
      («def.cubic_fourfold.fiber_identification.fiber_scheme_iso» F hF hhom b hb).1,
    hjF, hδF, ⟨@asIso _ _ _ _ δF hδF⟩, ?_, ?_, ?_, ?_⟩
  · -- ambient compatibility and `O(1)` on each fiber
    intro b hb
    have hsub := («def.cubic_fourfold.fiber_identification.fiber_scheme_iso» F hF hhom b hb).2
    refine ⟨hsub.1, hsub.2, ?_, ?_⟩
    · let δF' : (Scheme.Modules.pullback jF).obj O5 ⟶ OH := δF
      have hδF' : IsIso δF' := hδF
      exact ⟨((Scheme.Modules.pullbackCongr hsub.1.symm).app O5 ≪≫
        (Scheme.Modules.pullbackComp _ jF).symm.app O5 ≪≫
        (Scheme.Modules.pullback _).mapIso (@asIso _ _ _ _ δF' hδF')).symm⟩
    · intro hEq
      refine @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
        (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance ?_)
      exact ((Scheme.Modules.pullback _).mapIso (@asIso _ _ _ _ δF hδF)).isIso_hom
  · -- rescaling
    clear πX Xfam B
    intro c Fc
    have hFc : Fc ≠ 0 := fun h => hF ((smul_eq_zero.mp h).resolve_left c.ne_zero)
    have hhomc : Fc ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3 :=
      Submodule.smul_mem _ (c : ℂ) hhom
    refine ⟨hFc, hhomc, ?_⟩
    have hpt : ∀ b, HodgeAtoms.IsCubicFormPoint F hhom b ↔
        HodgeAtoms.IsCubicFormPoint Fc hhomc b :=
      («def.cubic_fourfold.fiber_identification.rescaling_invariance» F hF hhom c).1
    have huniq : ∀ bF bC, HodgeAtoms.IsCubicFormPoint F hhom bF →
        HodgeAtoms.IsCubicFormPoint Fc hhomc bC → bF = bC :=
      («def.cubic_fourfold.fiber_identification.rescaling_invariance» F hF hhom c).2.1
    have hJI : Ideal.span {Fc} = Ideal.span {F} := le_antisymm
      ((Ideal.span_singleton_le_iff_mem _).2
        (Submodule.smul_of_tower_mem I (c : ℂ) (Ideal.mem_span_singleton_self F)))
      ((Ideal.span_singleton_le_iff_mem _).2 (by
        have h := Submodule.smul_of_tower_mem (Ideal.span {Fc}) ((c⁻¹ : ℂˣ) : ℂ)
          (Ideal.mem_span_singleton_self Fc)
        have e : ((c⁻¹ : ℂˣ) : ℂ) • Fc = F := inv_smul_smul c F
        rwa [e] at h))
    intro Ic hIc ℬc Hc jFc OHc qFc fFc hfFc δFc
    obtain ⟨ψ, α, hα, hαmk, hψinv, hj1ψ, hj2ψ, hOHiso, hδFc, hδα'⟩ :=
      HodgeAtoms.rescaled_cubic_data F hF hhom Fc hFc hhomc hI hIc hJI hfF hfFc hδF
    refine ⟨hpt, fun bC bF hC hB => (huniq bF bC hB hC).symm, ψ, α, hα, hαmk, hψinv, ?_⟩
    intro δα
    refine ⟨hj1ψ, hj2ψ, hOHiso, hδFc, hδα', ?_, ?_⟩
    · intro hProj hψ
      have proj_comp : ∀ {A B C σ τ ρ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
          [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
          [CommRing C] [SetLike ρ C] [AddSubgroupClass ρ C]
          {𝒜₀ : ℕ → σ} {ℬ₀ : ℕ → τ} {𝒞₀ : ℕ → ρ}
          [GradedRing 𝒜₀] [instB : GradedRing ℬ₀] [instC : GradedRing 𝒞₀]
          (f : 𝒜₀ →+*ᵍ ℬ₀) (hf : HomogeneousIdeal.irrelevant ℬ₀ ≤ (HomogeneousIdeal.irrelevant 𝒜₀).map f)
          (g : ℬ₀ →+*ᵍ 𝒞₀) (hg : HomogeneousIdeal.irrelevant 𝒞₀ ≤ (HomogeneousIdeal.irrelevant ℬ₀).map g)
          (h : 𝒜₀ →+*ᵍ 𝒞₀) (hh : HomogeneousIdeal.irrelevant 𝒞₀ ≤ (HomogeneousIdeal.irrelevant 𝒜₀).map h)
          (_ : ∀ x, h x = g (f x)),
          Proj.map g hg ≫ Proj.map f hf = Proj.map h hh := by
        intro A B C σ τ ρ _ _ _ _ _ _ _ _ _ 𝒜₀ ℬ₀ 𝒞₀ _ _ _ f hf g hg h hh hfg
        rw [← Proj.map_comp f g hf hg]
        congr 1
        exact DFunLike.ext _ _ fun x => (hfg x).symm
      have hpm' := proj_comp
        (instB := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 Ic hIc)
        (instC := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI)
        fFc hfFc α hα fF hfF (fun r => (hαmk r).symm)
      have hmain := HodgeAtoms.pullbackTwistingSheafMap_eq_of_comp
        (instB := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 Ic hIc)
        (instC := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI)
        fFc hfFc α hα fF hfF (DFunLike.ext _ _ fun r => (hαmk r).symm)
        _ rfl _ _ rfl rfl hpm' 1
        _ _ HEq.rfl HEq.rfl
      have cubic_heq : ∀ (G : MvPolynomial (Fin 6) ℂ) (hG : G ≠ 0)
          (hhomG : G ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
          (hIG : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {G})),
          let ℬG := TauCeti.GradedAlgebra.quotientPiece
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {G})
          letI : GradedRing ℬG :=
            TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ (Ideal.span {G}) hIG
          let fG : MvPolynomial.homogeneousSubmodule (Fin 6) ℂ →+*ᵍ ℬG :=
            { toRingHom := (Ideal.Quotient.mkₐ ℂ (Ideal.span {G})).toRingHom
              map_mem := fun {_ _} hr =>
                TauCeti.GradedAlgebra.mk_mem_quotientPiece _ (Ideal.span {G}) hr }
          ∀ (hfG : HomogeneousIdeal.irrelevant ℬG ≤
              (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).map fG),
            («def.parameter_space_of_cubics.cubic_hypersurface» G hG hhomG).1.left = Proj ℬG ∧
            @HEq ((«def.parameter_space_of_cubics.cubic_hypersurface» G hG hhomG).1.left ⟶
                  Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
              (HodgeAtoms.cubicHypersurfaceInclusion G hG hhomG)
              (Proj ℬG ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)) (Proj.map fG hfG) ∧
            @HEq («def.parameter_space_of_cubics.cubic_hypersurface» G hG hhomG).1.left.Modules
              (Proj.twistingSheaf ℬG 1)
              (Proj ℬG).Modules
              (Proj.twistingSheaf ℬG 1) :=
        fun _ _ _ _ _ => ⟨rfl, HEq.rfl, HEq.rfl⟩
      have heq_scheme_comp : ∀ {X Y Z X' Y' Z' : Scheme.{0}}
          {p : X ⟶ Y} {q : Y ⟶ Z} {p' : X' ⟶ Y'} {q' : Y' ⟶ Z'},
          X = X' → Y = Y' → Z = Z' → HEq p p' → HEq q q' → HEq (p ≫ q) (p' ≫ q') := by
        rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl hp hq
        obtain rfl := eq_of_heq hp; obtain rfl := eq_of_heq hq; rfl
      have heq_pullback_obj : ∀ {X Y X' Y' : Scheme.{0}}
          {p : X ⟶ Y} {p' : X' ⟶ Y'} {M : Y.Modules} {M' : Y'.Modules},
          X = X' → Y = Y' → HEq p p' → HEq M M' →
          HEq ((Scheme.Modules.pullback p).obj M) ((Scheme.Modules.pullback p').obj M') := by
        rintro _ _ _ _ _ _ _ _ rfl rfl hp hM
        obtain rfl := eq_of_heq hp; obtain rfl := eq_of_heq hM; rfl
      have heq_pullback_map : ∀ {X Y X' Y' : Scheme.{0}}
          {p : X ⟶ Y} {p' : X' ⟶ Y'} {M N : Y.Modules} {M' N' : Y'.Modules}
          {f : M ⟶ N} {f' : M' ⟶ N'},
          X = X' → Y = Y' → HEq p p' → HEq M M' → HEq N N' → HEq f f' →
          HEq ((Scheme.Modules.pullback p).map f) ((Scheme.Modules.pullback p').map f') := by
        rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl hp hM hN hf
        obtain rfl := eq_of_heq hp; obtain rfl := eq_of_heq hM
        obtain rfl := eq_of_heq hN; obtain rfl := eq_of_heq hf; rfl
      have heq_pullbackCongr_hom_app : ∀ {X Y X' Y' : Scheme.{0}}
          {a b : X ⟶ Y} {a' b' : X' ⟶ Y'} {hab : a = b} {hab' : a' = b'}
          {M : Y.Modules} {M' : Y'.Modules},
          X = X' → Y = Y' → HEq a a' → HEq b b' → HEq M M' →
          HEq ((Scheme.Modules.pullbackCongr hab).hom.app M)
              ((Scheme.Modules.pullbackCongr hab').hom.app M') := by
        rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ha hb hM
        obtain rfl := eq_of_heq ha; obtain rfl := eq_of_heq hb; obtain rfl := eq_of_heq hM; rfl
      have heq_pullbackComp_inv_app : ∀ {X Y Z X' Y' Z' : Scheme.{0}}
          {p : X ⟶ Y} {q : Y ⟶ Z} {p' : X' ⟶ Y'} {q' : Y' ⟶ Z'}
          {M : Z.Modules} {M' : Z'.Modules},
          X = X' → Y = Y' → Z = Z' → HEq p p' → HEq q q' → HEq M M' →
          HEq ((Scheme.Modules.pullbackComp p q).inv.app M)
              ((Scheme.Modules.pullbackComp p' q').inv.app M') := by
        rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl hp hq hM
        obtain rfl := eq_of_heq hp; obtain rfl := eq_of_heq hq; obtain rfl := eq_of_heq hM; rfl
      have heq_comp_modules : ∀ {X X' : Scheme.{0}}
          {A₁ A₂ A₃ : X.Modules} {f₁ : A₁ ⟶ A₂} {f₂ : A₂ ⟶ A₃}
          {B₁ B₂ B₃ : X'.Modules} {g₁ : B₁ ⟶ B₂} {g₂ : B₂ ⟶ B₃},
          X = X' → HEq A₁ B₁ → HEq A₂ B₂ → HEq A₃ B₃ → HEq f₁ g₁ → HEq f₂ g₂ →
          HEq (f₁ ≫ f₂) (g₁ ≫ g₂) := by
        rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl h1 h2 h3 hf1 hf2
        obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2; obtain rfl := eq_of_heq h3
        obtain rfl := eq_of_heq hf1; obtain rfl := eq_of_heq hf2; rfl
      obtain ⟨hHX, hjFh, -⟩ := cubic_heq F hF hhom hI hfF
      obtain ⟨hHY, hjFch, hOHch⟩ := cubic_heq Fc hFc hhomc hIc hfFc
      have hp := heq_of_eq hProj.symm
      have hcomp := heq_scheme_comp hHX hHY rfl hp hjFch
      refine eq_of_heq (HEq.trans (HEq.trans HEq.rfl (heq_of_eq hmain)) (HEq.symm ?_))
      refine heq_comp_modules hHX
        (heq_pullback_obj hHX rfl hjFh HEq.rfl)
        (heq_pullback_obj hHX rfl hcomp HEq.rfl)
        HEq.rfl
        (heq_pullbackCongr_hom_app hHX rfl hjFh hcomp HEq.rfl) ?_
      refine heq_comp_modules hHX
        (heq_pullback_obj hHX rfl hcomp HEq.rfl)
        (heq_pullback_obj hHX hHY hp
          (heq_pullback_obj hHY rfl hjFch HEq.rfl))
        HEq.rfl
        (heq_pullbackComp_inv_app hHX hHY rfl hp hjFch HEq.rfl) ?_
      refine heq_comp_modules hHX
        (heq_pullback_obj hHX hHY hp
          (heq_pullback_obj hHY rfl hjFch HEq.rfl))
        (heq_pullback_obj hHX hHY hp hOHch)
        HEq.rfl
        (heq_pullback_map hHX hHY hp HEq.rfl HEq.rfl HEq.rfl) ?_
      exact heq_comp_modules rfl
        (heq_pullback_obj hHX hHY hp hOHch)
        (heq_pullback_obj rfl rfl HEq.rfl hOHch)
        HEq.rfl
        (heq_pullbackCongr_hom_app rfl rfl hp HEq.rfl hOHch)
        HEq.rfl
    · refine ⟨fun b hb =>
          («def.cubic_fourfold.fiber_identification.fiber_scheme_iso» Fc hFc hhomc b hb).1,
        ?_, ?_⟩
      · intro b hbc
        exact («def.cubic_fourfold.fiber_identification.fiber_scheme_iso» Fc hFc hhomc b hbc).2
      · intro b hb hbc
        apply Over.OverMorphism.ext
        apply (cancel_mono jF).1
        rw [Over.comp_left, Category.assoc, hj1ψ,
          («def.cubic_fourfold.fiber_identification.fiber_scheme_iso» Fc hFc hhomc b hbc).2.1,
          («def.cubic_fourfold.fiber_identification.fiber_scheme_iso» F hF hhom b hb).2.1]
  · -- smoothness criterion
    intro b hb
    have hsm : AlgebraicGeometry.Smooth H.hom ↔ AlgebraicGeometry.Smooth (pullback.snd U.hom b) := by
      let e := («def.cubic_fourfold.fiber_identification.fiber_scheme_iso» F hF hhom b hb).1
      have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso e).hom)
      have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).mapIso e).inv)
      have hw₁ : e.hom.left ≫ H.hom = pullback.snd U.hom b := Over.w e.hom
      have hw₂ : e.inv.left ≫ pullback.snd U.hom b = H.hom := Over.w e.inv
      exact ⟨fun _ => by rw [← hw₁]; infer_instance,
        fun _ => by rw [← hw₂]; infer_instance⟩
    rw [hsm,
      HodgeAtoms.smooth_pullback_snd_iff_fiber_of_section U.hom PV.hom b hb.1]
    exact (HodgeAtoms.exists_comp_opens_ι_iff B b).symm
  · -- the fiber of the restricted family
    intro b hb bB hfac hsmooth
    subst hfac
    intro XF iXF
    have hsub := («def.cubic_fourfold.fiber_identification.fiber_scheme_iso»
      F hF hhom _ hb).2
    obtain ⟨eX, h₁, h₂, h₃, h₄⟩ := HodgeAtoms.restricted_fiber_iso U.hom B bB
      HodgeAtoms.universalAmbientProjection H jF
      («def.cubic_fourfold.fiber_identification.fiber_scheme_iso» F hF hhom _ hb).1 hsub.1
    exact ⟨eX, h₁, h₂, h₃ hsmooth,
      h₄.trans (HodgeAtoms.cubicHypersurface_krullDim_four F hF hhom hsmooth)⟩
end
