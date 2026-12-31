module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualQuasicoherent
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "pback" => Scheme.Modules.pullback

set_option backward.isDefEq.respectTransparency false in
private lemma sheafLift_of_pullback_map_eq_zero {Z D : Scheme.{0}} (s : Z ⟶ D)
    [IsClosedImmersion s] {M : D.Modules} (φ : M ⟶ 𝟙_ D.Modules)
    (hφ : (pback s).map φ = 0) :
    ∀ (U : D.Opens) (m : Γ(M, U)), Scheme.Modules.Hom.app φ U m ∈ s.ker.sections U := by
  intro U m
  rw [Scheme.IdealSheafData.mem_sections_iff]
  have hnat := Scheme.Hom.pullbackSections_naturality s M U φ m
  rw [hφ] at hnat
  have hzero : (s.pullbackSections (𝟙_ D.Modules) U (φ.app U m)) = 0 := by
    simpa using hnat.symm
  have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε s U (φ.app U m)
  simp only [Scheme.Modules.sectionsFunctor_ε] at hε
  change ((Scheme.Modules.pullbackObjUnitIso s).hom.app (s ⁻¹ᵁ U))
      (s.pullbackSections (𝟙_ D.Modules) U (φ.app U m)) = (s.app U).hom (φ.app U m) at hε
  have hsapp : (s.app U).hom (φ.app U m) = 0 :=
    hε.symm.trans ((congrArg ((Scheme.Modules.pullbackObjUnitIso s).hom.app (s ⁻¹ᵁ U)) hzero).trans
      (map_zero _))
  have hfg : ∀ {f g : Z ⟶ D} (h : f = g),
      (f.app U).hom (φ.app U m) = 0 → (g.app U).hom (φ.app U m) = 0 := by
    rintro f _ rfl h; exact h
  have himg : ((s.toImage ≫ s.ker.subschemeι).app U).hom (φ.app U m) = 0 :=
    hfg s.toImage_imageι.symm hsapp
  have hcomp : ((s.toImage ≫ s.ker.subschemeι).app U).hom (φ.app U m) =
      (s.toImage.app (s.ker.subschemeι ⁻¹ᵁ U)).hom ((s.ker.subschemeι.app U).hom (φ.app U m)) :=
    congrArg (fun ψ : Γ(D, U) ⟶ Γ(Z, _) => ψ.hom (φ.app U m))
      (Scheme.Hom.comp_app s.toImage s.ker.subschemeι U)
  rw [hcomp] at himg
  have hinj : Function.Injective (s.toImage.app (s.ker.subschemeι ⁻¹ᵁ U)).hom :=
    (ConcreteCategory.bijective_of_isIso _).injective
  exact hinj (himg.trans (map_zero _).symm)

private lemma tautologicalPairing_pullback_eq_zero {Z D : Scheme.{0}}
    (θ : D ⟶ Z) (s : Z ⟶ D) (C : Z.Modules) (B : D.Modules)
    (projN : B ⟶ (pback θ).obj ((ihom C).obj (𝟙_ Z.Modules)))
    (hN0 : (pback s).map projN = 0) :
    (pback s).map
      (((pback θ).obj C ◁ projN) ≫
        inv (Functor.OplaxMonoidal.δ (pback θ) C ((ihom C).obj (𝟙_ Z.Modules))) ≫
        (pback θ).map ((ihom.ev C).app (𝟙_ Z.Modules)) ≫
        (Scheme.Modules.pullbackObjUnitIso θ).hom) = 0 := by
  have hw : (pback s).map ((pback θ).obj C ◁ projN) = 0 := by
    apply (cancel_mono (Functor.OplaxMonoidal.δ (pback s) ((pback θ).obj C)
      ((pback θ).obj ((ihom C).obj (𝟙_ Z.Modules))))).mp
    have hnat := Functor.OplaxMonoidal.δ_natural_right (pback s) ((pback θ).obj C) projN
    rw [← hnat, hN0, MonoidalPreadditive.whiskerLeft_zero, comp_zero, zero_comp]
  simp only [Functor.map_comp, hw, zero_comp]

/-- Canonical map `C ⟶ s.conormal.obj` for a closed-immersion section `s : Z ⟶ P(C^∨ ⊞ 𝒪_Z)`
vanishing on the `C^∨` factor and inverting the `𝒪_Z` factor of the tautological line. -/
def projectiveCompletionZeroConormalMap {Z : Scheme.{0}} (C : FiniteLocallyFreeSheaf Z)
    (hE : Scheme.Modules.isFiniteLocallyFree Z ((ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules))
    (s : Z ⟶ Scheme.Modules.projectiveBundle
      ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z)).obj : Z.Modules))
    [IsClosedImmersion s]
    (hs : s ≫ Scheme.Modules.projectiveBundleπ
      ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z)).obj : Z.Modules) = 𝟙 Z)
    (hN0 : (pback s).map
      (Stack.schemeTautologicalIncl (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z) ≫
        (pback (Scheme.Modules.projectiveBundleπ
          ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
            FiniteLocallyFreeSheaf Z)).obj : Z.Modules))).map biprod.fst) = 0)
    (hOiso : IsIso ((pback s).map
      (Stack.schemeTautologicalIncl (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z) ≫
        (pback (Scheme.Modules.projectiveBundleπ
          ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
            FiniteLocallyFreeSheaf Z)).obj : Z.Modules))).map biprod.snd))) :
    C.obj ⟶ s.conormal.obj :=
  let Eflf : FiniteLocallyFreeSheaf Z := ⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩
  let G := Stack.dualQuasicoherent Eflf
  let p := Scheme.Modules.projectiveBundleπ (G.obj : Z.Modules)
  let tline := Stack.schemeTautologicalLine G
  let projN : tline.obj ⟶ (pback p).obj ((ihom C.obj).obj (𝟙_ Z.Modules)) :=
    Stack.schemeTautologicalIncl Eflf ≫ (pback p).map biprod.fst
  let projO : tline.obj ⟶ (pback p).obj (𝟙_ Z.Modules) :=
    Stack.schemeTautologicalIncl Eflf ≫ (pback p).map biprod.snd
  let φ : (pback p).obj C.obj ⊗ tline.obj ⟶ 𝟙_ (Scheme.Modules.projectiveBundle (G.obj : Z.Modules)).Modules :=
    ((pback p).obj C.obj ◁ projN) ≫
      inv (Functor.OplaxMonoidal.δ (pback p) C.obj ((ihom C.obj).obj (𝟙_ Z.Modules))) ≫
      (pback p).map ((ihom.ev C.obj).app (𝟙_ Z.Modules)) ≫
      (Scheme.Modules.pullbackObjUnitIso p).hom
  let φ_ker : (pback p).obj C.obj ⊗ tline.obj ⟶ s.ker.sheaf :=
    s.ker.sheafLift φ
      (sheafLift_of_pullback_map_eq_zero s φ
        (tautologicalPairing_pullback_eq_zero p s C.obj tline.obj projN hN0))
  let eC : C.obj ⟶ (pback s).obj ((pback p).obj C.obj) :=
    (Scheme.Modules.pullbackId Z).inv.app C.obj ≫
      (Scheme.Modules.pullbackCongr hs.symm).hom.app C.obj ≫
      (Scheme.Modules.pullbackComp s p).inv.app C.obj
  let eO : 𝟙_ Z.Modules ⟶ (pback s).obj tline.obj :=
    (Scheme.Modules.pullbackId Z).inv.app (𝟙_ Z.Modules) ≫
      (Scheme.Modules.pullbackCongr hs.symm).hom.app (𝟙_ Z.Modules) ≫
      (Scheme.Modules.pullbackComp s p).inv.app (𝟙_ Z.Modules) ≫
      (@asIso _ _ _ _ ((pback s).map projO) hOiso).inv
  (ρ_ C.obj).inv ≫
    (eC ⊗ₘ eO) ≫
    inv (Functor.OplaxMonoidal.δ (pback s) ((pback p).obj C.obj) tline.obj) ≫
    (pback s).map φ_ker ≫
    s.conormalObjIsoPullbackKer.inv

/-- Unfolding specification for `projectiveCompletionZeroConormalMap`, expressing it via the
unique lift `φ_ker` of the tautological pairing into `s.ker.sheaf`. -/
theorem projectiveCompletionZeroConormalMap_spec {Z : Scheme.{0}} (C : FiniteLocallyFreeSheaf Z)
    (hE : Scheme.Modules.isFiniteLocallyFree Z ((ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules))
    (s : Z ⟶ Scheme.Modules.projectiveBundle
      ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z)).obj : Z.Modules))
    [IsClosedImmersion s]
    (hs : s ≫ Scheme.Modules.projectiveBundleπ
      ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z)).obj : Z.Modules) = 𝟙 Z)
    (hN0 : (pback s).map
      (Stack.schemeTautologicalIncl (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z) ≫
        (pback (Scheme.Modules.projectiveBundleπ
          ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
            FiniteLocallyFreeSheaf Z)).obj : Z.Modules))).map biprod.fst) = 0)
    (hOiso : IsIso ((pback s).map
      (Stack.schemeTautologicalIncl (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z) ≫
        (pback (Scheme.Modules.projectiveBundleπ
          ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
            FiniteLocallyFreeSheaf Z)).obj : Z.Modules))).map biprod.snd))) :
    let Eflf : FiniteLocallyFreeSheaf Z := ⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩
    let G := Stack.dualQuasicoherent Eflf
    let p := Scheme.Modules.projectiveBundleπ (G.obj : Z.Modules)
    let tline := Stack.schemeTautologicalLine G
    let projN : tline.obj ⟶ (pback p).obj ((ihom C.obj).obj (𝟙_ Z.Modules)) :=
      Stack.schemeTautologicalIncl Eflf ≫ (pback p).map biprod.fst
    let projO : tline.obj ⟶ (pback p).obj (𝟙_ Z.Modules) :=
      Stack.schemeTautologicalIncl Eflf ≫ (pback p).map biprod.snd
    let φ : (pback p).obj C.obj ⊗ tline.obj ⟶
        𝟙_ (Scheme.Modules.projectiveBundle (G.obj : Z.Modules)).Modules :=
      ((pback p).obj C.obj ◁ projN) ≫
        inv (Functor.OplaxMonoidal.δ (pback p) C.obj ((ihom C.obj).obj (𝟙_ Z.Modules))) ≫
        (pback p).map ((ihom.ev C.obj).app (𝟙_ Z.Modules)) ≫
        (Scheme.Modules.pullbackObjUnitIso p).hom
    ∃ φ_ker : (pback p).obj C.obj ⊗ tline.obj ⟶ s.ker.sheaf,
      φ_ker ≫ s.ker.sheafι = φ ∧
      projectiveCompletionZeroConormalMap C hE s hs hN0 hOiso =
        (ρ_ C.obj).inv ≫
          (((Scheme.Modules.pullbackId Z).inv.app C.obj ≫
              (Scheme.Modules.pullbackCongr hs.symm).hom.app C.obj ≫
              (Scheme.Modules.pullbackComp s p).inv.app C.obj) ⊗ₘ
            ((Scheme.Modules.pullbackId Z).inv.app (𝟙_ Z.Modules) ≫
              (Scheme.Modules.pullbackCongr hs.symm).hom.app (𝟙_ Z.Modules) ≫
              (Scheme.Modules.pullbackComp s p).inv.app (𝟙_ Z.Modules) ≫
              (@asIso _ _ _ _ ((pback s).map projO) hOiso).inv)) ≫
          inv (Functor.OplaxMonoidal.δ (pback s) ((pback p).obj C.obj) tline.obj) ≫
          (pback s).map φ_ker ≫
          s.conormalObjIsoPullbackKer.inv := by
  intro Eflf G p tline projN projO φ
  refine ⟨s.ker.sheafLift φ
    (sheafLift_of_pullback_map_eq_zero s φ
      (tautologicalPairing_pullback_eq_zero p s C.obj tline.obj projN hN0)),
    s.ker.sheafLift_ι _ _, ?_⟩
  delta projectiveCompletionZeroConormalMap
  rfl

end HodgeAtoms
