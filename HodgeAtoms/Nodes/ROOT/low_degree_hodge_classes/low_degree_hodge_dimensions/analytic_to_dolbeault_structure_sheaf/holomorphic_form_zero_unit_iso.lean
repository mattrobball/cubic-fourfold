module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf_public.holomorphicFormSheaf
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.holomorphic_section_sheaf_bridge
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf_public.holomorphicFormSheaf.api
import Mathlib.LinearAlgebra.ExteriorPower.Basic

public section

open CategoryTheory TopologicalSpace Opposite Bundle Topology
open scoped Manifold ContDiff HodgeAtoms.ExteriorPower

namespace HodgeAtoms

/-- The unit sheaf of modules over the holomorphic structure sheaf is isomorphic to the
holomorphic zero-form sheaf: a zero-form section is a scalar at every point, read off by
`exteriorPower.zeroEquiv` on the zeroth exterior power, and a holomorphic function gives
the corresponding constant-fibre zero-form. -/
@[blueprint "holomorphic_form_zero_unit_iso"]
noncomputable def holomorphicFormZeroUnitIso
    (d : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin d → ℂ) Y] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y] :
    let R := (sheafCompose (Opens.grothendieckTopology Y)
      (forget₂ CommRingCat RingCat)).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)
    SheafOfModules.unit R ≅ holomorphicFormSheaf d 0 Y := by
  intro R
  let B := holomorphicExteriorCotangentBundle d 0 (E := Fin d → ℂ) (by simp) Y
  let Z := B.1
  letI : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin d → ℂ)) ω := ⟨B.2.1⟩
  let W := ⋀[ℂ]^0 ((Fin d → ℂ) →L[ℂ] ℂ)
  let S := holomorphicSectionSheaf d Y W Y Z
  rw [show holomorphicFormSheaf d 0 Y = S from holomorphicFormSheaf_def d 0 Y]
  have hcoord : ∀ (x₀ y : Y) (hy : y ∈ Z.baseSet x₀) (w : Z.Fiber y),
      ((Z.localTrivAt x₀) ⟨y, w⟩).2 = w := by
    intro x₀ y hy w
    have h7 := B.2.2.2.2.2.2.2.1 x₀
    have hyP := h7 ▸ hy
    have hloc := B.2.2.2.2.2.2.2.2.2.1 x₀ y hyP w
    rw [hloc]
    exact (exteriorPower.zeroEquiv ℂ ((Fin d → ℂ) →L[ℂ] ℂ)).injective
      (LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality _) w)
  obtain ⟨hbridge1, hbridge2, hbridge3, hbridge4⟩ :=
    holomorphicSectionSheaf_bridge d Y W Y Z
  have hbridge2' : ∀ (U V : Opens Y) (h : V ⟶ U) (s : S.val.obj (op U)) (x : V),
      (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber
        (S.val.presheaf.map h.op s)) x =
        (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber s)
          (Opens.inclusion (leOfHom h) x) :=
    fun U V h s x => hbridge2 U V h s x
  have hbridge3' : ∀ (U : Opens Y) (s t : S.val.obj (op U)) (x : U),
      (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber (s + t)) x =
        (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber s) x +
          (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber t) x :=
    fun U s t x => hbridge3 U s t x
  have hbridge4' : ∀ (U : Opens Y) (f : R.obj.obj (op U)) (s : S.val.obj (op U)) (x : U),
      (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber (f • s)) x =
        (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y (op U) f x) •
          (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber s) x :=
    fun U f s x => hbridge4 U f s x
  have hevEq : ∀ (U : Opens Y) (x₀ : U) (t : U → W),
      (fun x : U => (trivializationAt W Z.Fiber (x₀ : Y)
        ⟨(x : Y), t x⟩).2) =ᶠ[𝓝 x₀] t := by
    intro U x₀ t
    have hopen : IsOpen (Z.baseSet (x₀ : Y)) := by
      rw [VectorBundleCore.baseSet_at]
      exact Bundle.Trivialization.open_baseSet _
    have hmem : (x₀ : Y) ∈ Z.baseSet (x₀ : Y) := by
      rw [B.2.2.2.2.2.2.2.1 (x₀ : Y)]
      exact VectorPrebundle.mem_base_pretrivializationAt _ _
    have hev : ∀ᶠ (x : U) in 𝓝 x₀, (x : Y) ∈ Z.baseSet (x₀ : Y) :=
      continuous_subtypeVal.continuousAt.eventually_mem (hopen.mem_nhds hmem)
    filter_upwards [hev] with x hx
    rw [VectorBundleCore.trivializationAt]
    exact hcoord (x₀ : Y) (x : Y) hx (t x)
  have hevCont : ∀ (U : Opens Y) (s : S.val.obj (op U)),
      ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, W) ω
        (fun x : U => (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber s) x) := by
    intro U s
    have hcZ : ContMDiff 𝓘(ℂ, Fin d → ℂ) ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, W)) ω
        (fun x : U => TotalSpace.mk' W (E := Z.Fiber) (x : Y)
          ((TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber s) x)) :=
      TauCeti.holomorphicSectionSheaf.contMDiff s
    intro x₀
    have hcoordAt := hcZ x₀
    rw [Bundle.contMDiffAt_totalSpace_iff] at hcoordAt
    exact (hevEq U x₀ _).contMDiffAt_iff.mp hcoordAt.2
  have hsecOfCont : ∀ (U : Opens Y) (g : U → W),
      ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, W) ω g →
      ∃ s : S.val.obj (op U),
        ∀ x : U, (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber s) x = g x := by
    intro U g hg
    have hgZ : ContMDiff 𝓘(ℂ, Fin d → ℂ) ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, W)) ω
        (fun x : U => TotalSpace.mk' W (E := Z.Fiber) (x : Y) (g x)) := by
      intro x₀
      rw [Bundle.contMDiffAt_totalSpace_iff]
      refine ⟨contMDiff_subtypeVal.contMDiffAt, ?_⟩
      exact (hg x₀).congr_of_eventuallyEq (hevEq U x₀ g)
    refine ⟨TauCeti.holomorphicSectionSheaf.ofContMDiff g hgZ, fun x => ?_⟩
    apply TauCeti.holomorphicSectionSheaf.ofContMDiff_apply
  let ze := exteriorPower.zeroEquiv ℂ ((Fin d → ℂ) →L[ℂ] ℂ)
  have hze : ContMDiff 𝓘(ℂ, W) 𝓘(ℂ) ω ze :=
    (LinearMap.toContinuousLinearMap ze.toLinearMap).contMDiff
  let s₁ : ∀ U : Opens Y, S.val.obj (op U) := fun U =>
    Classical.choose (hsecOfCont U (fun _ => ze.symm 1) contMDiff_const)
  have hs₁ : ∀ (U : Opens Y) (x : U),
      (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber (s₁ U)) x =
        ze.symm 1 :=
    fun U => Classical.choose_spec (hsecOfCont U (fun _ => ze.symm 1) contMDiff_const)
  let invFun : ∀ U : Opens Y, S.val.obj (op U) → R.obj.obj (op U) := fun U s =>
    TauCeti.holomorphicStructureSheaf.ofContMDiff
      (fun x => ze ((TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber s) x))
      (hze.comp (hevCont U s))
  have hinvFun_apply : ∀ (U : Opens Y) (s : S.val.obj (op U)) (x : U),
      (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y (op U) (invFun U s)) x =
        ze ((TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber s) x) :=
    fun U s x => TauCeti.holomorphicStructureSheaf.ofContMDiff_apply _ _ _
  let invMap : ∀ U : Opens Y,
      S.val.obj (op U) →ₗ[R.obj.obj (op U)] R.obj.obj (op U) := fun U =>
    { toFun := invFun U
      map_add' := fun s t => by
        apply TauCeti.holomorphicStructureSheaf.ext
        intro x
        calc (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y (op U)
              (invFun U (s + t))) x =
            ze ((TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber (s + t)) x) :=
          hinvFun_apply U (s + t) x
          _ = ze ((TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber s) x +
              (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber t) x) :=
            congrArg ze (hbridge3' U s t x)
          _ = ze ((TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber s) x) +
              ze ((TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber t) x) :=
            map_add ze _ _
          _ = (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y (op U)
              (invFun U s + invFun U t)) x := by
            rw [TauCeti.holomorphicStructureSheaf.add_apply, hinvFun_apply, hinvFun_apply]
      map_smul' := fun r s => by
        apply TauCeti.holomorphicStructureSheaf.ext
        intro x
        calc (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y (op U)
              (invFun U (r • s))) x =
            ze ((TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber (r • s)) x) :=
          hinvFun_apply U (r • s) x
          _ = ze ((TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y (op U) r x) •
              (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber s) x) :=
            congrArg ze (hbridge4' U r s x)
          _ = (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y (op U) r x) •
              ze ((TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber s) x) :=
            map_smul ze _ _
          _ = (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y (op U) r x) *
              ze ((TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber s) x) :=
            smul_eq_mul _ _
          _ = (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y (op U)
              (r * invFun U s)) x := by
            rw [TauCeti.holomorphicStructureSheaf.mul_apply, hinvFun_apply]
          _ = (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y (op U)
              (r • invFun U s)) x := by
            rw [smul_eq_mul] }
  have hinvMap_apply : ∀ (U : Opens Y) (s : S.val.obj (op U)) (x : U),
      (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y (op U) ((invMap U) s)) x =
        ze ((TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber s) x) :=
    fun U s x => hinvFun_apply U s x
  let homMap : ∀ U : Opens Y,
      R.obj.obj (op U) →ₗ[R.obj.obj (op U)] S.val.obj (op U) := fun U =>
    LinearMap.smulRight LinearMap.id (s₁ U)
  have hinvOne : ∀ U : Opens Y, invMap U (s₁ U) = 1 := by
    intro U
    apply TauCeti.holomorphicStructureSheaf.ext
    intro x
    calc (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y (op U)
          ((invMap U) (s₁ U))) x =
        ze ((TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber (s₁ U)) x) :=
      hinvMap_apply U (s₁ U) x
      _ = ze (ze.symm 1) := congrArg ze (hs₁ U x)
      _ = (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y (op U)
          (1 : R.obj.obj (op U))) x := by
        simp [TauCeti.holomorphicStructureSheaf.one_apply]
  have hrestrict₁ : ∀ (U V : Opens Y) (h : V ⟶ U),
      S.val.map h.op (s₁ U) = s₁ V := by
    intro U V h
    apply TauCeti.holomorphicSectionSheaf.ext
    intro x
    exact (hbridge2' U V h (s₁ U) x).trans ((hs₁ U _).trans (hs₁ V x).symm)
  have hhomMap_apply : ∀ (U : Opens Y) (a : R.obj.obj (op U)),
      (homMap U) a = a • s₁ U := fun U a => rfl
  let homS : SheafOfModules.unit R ⟶ S := {
    val := PresheafOfModules.homMk
      { app := fun U => AddCommGrpCat.ofHom (homMap U.unop).toAddMonoidHom
        naturality := by
          intro U V f
          ext a
          change (homMap V.unop) ((SheafOfModules.unit R).val.map f a) =
            S.val.map f ((homMap U.unop) a)
          exact (hhomMap_apply V.unop _).trans
            ((congrArg ((R.obj.map f a) • ·) (hrestrict₁ U.unop V.unop f.unop).symm).trans
              ((S.val.map_smul f a (s₁ U.unop)).symm.trans
                (congrArg (S.val.map f) (hhomMap_apply U.unop a).symm))) }
      (fun U r m => (homMap U.unop).map_smul r m) }
  let invS : S ⟶ SheafOfModules.unit R := {
    val := PresheafOfModules.homMk
      { app := fun U => AddCommGrpCat.ofHom (invMap U.unop).toAddMonoidHom
        naturality := by
          intro U V f
          ext s
          exact (rfl : (AddCommGrpCat.Hom.hom (S.val.presheaf.map f ≫
                AddCommGrpCat.ofHom (invMap V.unop).toAddMonoidHom)) s =
              (invMap V.unop) (S.val.map f s)).trans
            (((by
              apply TauCeti.holomorphicStructureSheaf.ext
              intro x
              calc (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y (op V.unop)
                    ((invMap V.unop) (S.val.map f s))) x =
                  ze ((TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber
                    (S.val.map f s)) x) :=
                hinvMap_apply V.unop _ x
                _ = ze ((TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) W Z.Fiber s)
                    (Opens.inclusion (leOfHom f.unop) x)) :=
                  congrArg ze (hbridge2' U.unop V.unop f.unop s x)
                _ = (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y (op U.unop)
                    ((invMap U.unop) s)) (Opens.inclusion (leOfHom f.unop) x) :=
                  (hinvMap_apply U.unop s _).symm
                _ = (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y (op V.unop)
                    (R.obj.map f ((invMap U.unop) s))) x :=
                  (TauCeti.holomorphicStructureSheaf.map_apply f _ _).symm) :
              (invMap V.unop) (S.val.map f s) = R.obj.map f ((invMap U.unop) s)).trans
            (rfl : R.obj.map f ((invMap U.unop) s) =
              (AddCommGrpCat.Hom.hom (AddCommGrpCat.ofHom (invMap U.unop).toAddMonoidHom ≫
                (SheafOfModules.unit R).val.presheaf.map f)) s)) }
      (fun U r m => (invMap U.unop).map_smul r m) }
  have hze_smul : ∀ v : W, ze v • ze.symm (1 : ℂ) = v := by
    intro v
    calc ze v • ze.symm (1 : ℂ) = ze.symm (ze v • (1 : ℂ)) :=
          (map_smul ze.symm (ze v) (1 : ℂ)).symm
      _ = ze.symm (ze v) := by rw [smul_eq_mul, mul_one]
      _ = v := ze.symm_apply_apply v
  refine ⟨homS, invS, ?_, ?_⟩
  · apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro a
    let a' : R.obj.obj (op U.unop) := a
    change (invMap U.unop) ((homMap U.unop) a') = a'
    calc (invMap U.unop) ((homMap U.unop) a')
        = (invMap U.unop) (a' • s₁ U.unop) :=
          congrArg (invMap U.unop) (hhomMap_apply U.unop a')
      _ = a' • (invMap U.unop) (s₁ U.unop) := map_smul _ _ _
      _ = a' • (1 : R.obj.obj (op U.unop)) := by rw [hinvOne U.unop]
      _ = a' := by rw [smul_eq_mul, mul_one]
  · ext U
    rename_i s
    change (homMap U.unop) ((invMap U.unop) s) = s
    rw [hhomMap_apply]
    apply TauCeti.holomorphicSectionSheaf.ext
    intro x
    exact (hbridge4' U.unop ((invMap U.unop) s) (s₁ U.unop) x).trans (by
      rw [hinvMap_apply U.unop s x, hs₁ U.unop x]
      exact hze_smul _)

end HodgeAtoms

end
