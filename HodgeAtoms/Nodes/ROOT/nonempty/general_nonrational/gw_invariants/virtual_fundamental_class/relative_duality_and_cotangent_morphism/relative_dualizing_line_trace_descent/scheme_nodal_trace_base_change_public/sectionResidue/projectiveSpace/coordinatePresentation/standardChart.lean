module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.RingTheory.Regular.RegularSequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist.projective_space_negative_twist_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.quotientSnoc
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.pullback_basis
import TauCeti.LinearAlgebra.SymmetricAlgebra.HomogeneousLocalization
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import StacksFrontier.RingTheory.Koszul.FlatBaseChange
import StacksFrontier.RingTheory.MvPolynomial.Augmentation
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule ι_mem_homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback)

namespace HodgeAtoms

universe u

/-- On any open subset of the `j`-th standard chart of projective space, the differential twist
isomorphisms of a basis `b` and of a basis `b'` obtained by subtracting multiples of `b j` from
the other basis vectors coincide. -/
theorem projectiveSpaceDifferentialTwist_eq_on_basicOpen_of_shear
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b b' : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (j : ULift.{u} (Fin (n + 1))) (d : ULift.{u} (Fin (n + 1)) → R)
    (hd : d j = 0) (hb : ∀ i, b' i = b i - d i • b j)
    (V : (Proj (homogeneousSubmodule R M)).Opens)
    (hV : V ≤ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b j))) :
    (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app (op V) =
      (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose.hom.val.app (op V) := by
  let H := homogeneousSubmodule R M
  let P := Proj H
  let p := projToSpec R M
  let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj (Spec (CommRingCat.of R)).sheaf ⟶ P.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
      (Spec (CommRingCat.of R)).sheaf P.sheaf).symm ⟨p.c⟩
  let ω := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom
  let sheafify := PresheafOfModules.sheafificationAdjunction (𝟙 P.ringCatSheaf.obj)
  let Ω := (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj ω
  let D := (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' α.hom).postcomp
    (sheafify.unit.app ω)
  let W := (SheafOfModules.exteriorPower P.sheaf n).obj Ω
  let T := Proj.twistingSheaf H (-(n + 1 : ℤ))
  let e : W ≅ T := (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose
  let e' : W ≅ T := (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose
  have he_spec := (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose_spec
  have he'_spec := (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose_spec
  have hbj : b' j = b j := by rw [hb j, hd, zero_smul, sub_zero]
  let x (i : Fin (n + 1)) := SymmetricAlgebra.ι R M (b (ULift.up i))
  let x' (i : Fin (n + 1)) := SymmetricAlgebra.ι R M (b' (ULift.up i))
  have hxj : x' j.down = x j.down := congrArg (SymmetricAlgebra.ι R M) hbj
  let hx (i : Fin (n + 1)) : x i ∈ H 1 := ι_mem_homogeneousSubmodule R M _
  let hx' (i : Fin (n + 1)) : x' i ∈ H 1 := ι_mem_homogeneousSubmodule R M _
  let U : P.Opens := Proj.basicOpen H (x j.down)
  let y (m : Fin n) : Γ(P, U) :=
    (Proj.awayToSection H (x j.down))
      (HomogeneousLocalization.Away.mk H (hx j.down) 1 (x (j.down.succAbove m)) (by simpa using hx _))
  let y' (m : Fin n) : Γ(P, U) :=
    (Proj.awayToSection H (x j.down))
      (HomogeneousLocalization.Away.mk H (hx j.down) 1 (x' (j.down.succAbove m)) (by simpa using hx' _))
  -- Compare `y' m` and `y m` in `Γ(P, U)`: they differ by a base-ring constant.
  have hy_diff (m : Fin n) :
      y' m = y m - (P.baseRingToStructurePresheaf R).app (op U)
        (d (ULift.up (j.down.succAbove m))) := by
    let k := ULift.up (j.down.succAbove m)
    have haway : HomogeneousLocalization.Away.mk H (hx j.down) 1 (x' (j.down.succAbove m))
          (by simpa using hx' _) =
        HomogeneousLocalization.Away.mk H (hx j.down) 1 (x (j.down.succAbove m))
          (by simpa using hx _) -
        algebraMap R (HomogeneousLocalization.Away H (x j.down)) (d k) := by
      have h1 := TauCeti.SymmetricAlgebra.awayLinearMap_apply R (b j) (b' k)
      have h2 := TauCeti.SymmetricAlgebra.awayLinearMap_apply R (b j) (b k)
      have hsmul1 : d k • (1 : HomogeneousLocalization.Away H (x j.down)) =
          algebraMap R (HomogeneousLocalization.Away H (x j.down)) (d k) :=
        (Algebra.algebraMap_eq_smul_one (A := HomogeneousLocalization.Away H (x j.down)) (d k)).symm
      have hlin : TauCeti.SymmetricAlgebra.awayLinearMap R (b j) (b' k) =
          TauCeti.SymmetricAlgebra.awayLinearMap R (b j) (b k) -
            d k • (1 : HomogeneousLocalization.Away H (x j.down)) := by
        rw [hb k, map_sub, map_smul, TauCeti.SymmetricAlgebra.awayLinearMap_self]
      rw [h1, h2, hsmul1] at hlin
      exact hlin
    have hconst (r : R) :
        (Proj.awayToSection H (x j.down))
            (algebraMap R (HomogeneousLocalization.Away H (x j.down)) r) =
          (P.baseRingToStructurePresheaf R).app (op U) r := by
      have htc := Proj.toSpecCoeff_appLE_basicOpen (𝒜 := H) (hx j.down) zero_lt_one r
      have hpt : Proj.toSpecCoeff H = projToSpec R M :=
        (Proj.toSpecCoeff_def (𝒜 := H)).trans (TauCeti.SymmetricAlgebra.projToSpec_def R M).symm
      have happ1 : (Proj.toSpecCoeff H).appLE ⊤ U le_top = (projToSpec R M).appLE ⊤ U le_top :=
        Scheme.Hom.congr_appLE _ hpt ⊤ U le_top le_top
      have hbase : (P.baseRingToStructurePresheaf R).app (op U) =
          (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (projToSpec R M).appLE ⊤ U le_top :=
        P.baseRingToStructurePresheaf_app_eq_appLE R U
      rw [← htc, happ1, hbase]
      rfl
    dsimp only [y', y]
    rw [haway, map_sub, hconst]
  -- Base-ring constants have zero relative differential.
  obtain ⟨eΩ, heΩ⟩ := schemeDifferentialPair_overSpec_iso_relativeDifferentials (R := R) P p rfl
  have hDy (m : Fin n) : D.d (X := op U) (y' m) = D.d (X := op U) (y m) := by
    rw [hy_diff m, map_sub, sub_eq_self]
    have h1 := heΩ (op U) ((P.baseRingToStructurePresheaf R).app (op U)
      (d (ULift.up (j.down.succAbove m))))
    have h2 : (P.universalDerivation R).d (X := op U)
        ((P.baseRingToStructurePresheaf R).app (op U) (d (ULift.up (j.down.succAbove m)))) = 0 :=
      (P.universalDerivation R).d_app (d (ULift.up (j.down.succAbove m)))
    have h3 : eΩ.hom.val.app (op U) (D.d (X := op U)
        ((P.baseRingToStructurePresheaf R).app (op U) (d (ULift.up (j.down.succAbove m))))) = 0 :=
      h1.trans h2
    have h4 := congrArg (eΩ.inv.val.app (op U)) h3
    rw [map_zero] at h4
    have hinv : eΩ.inv.val.app (op U) (eΩ.hom.val.app (op U) (D.d (X := op U)
        ((P.baseRingToStructurePresheaf R).app (op U) (d (ULift.up (j.down.succAbove m)))))) =
        D.d (X := op U) ((P.baseRingToStructurePresheaf R).app (op U)
          (d (ULift.up (j.down.succAbove m)))) :=
      congrArg (fun φ : (HodgeAtoms.schemeDifferentialPair p).1 ⟶ _ => φ.val.app (op U) _)
        eΩ.hom_inv_id
    exact hinv.symm.trans h4
  -- Therefore `e` and `e'` agree on the standard wedge over `U`.
  let wU : W.val.obj (op U) :=
    SheafOfModules.exteriorPowerMk (R := P.sheaf) Ω (op U) (fun m => D.d (X := op U) (y m))
  let genU : T.val.obj (op U) :=
    (-1 : ℤ) ^ (j.down : ℕ) •
      Proj.twistingSheaf.const (𝒜 := H) (n := -(n + 1 : ℤ))
        (i := n + 1) (j := 0) (by push_cast; omega) 1 (x j.down ^ (n + 1))
        SetLike.GradedOne.one_mem (by simpa using SetLike.pow_mem_graded (n + 1) (hx j.down))
        U (by dsimp [U]; rw [Proj.basicOpen_pow _ _ _ (by omega)])
  have he_U : e.hom.val.app (op U) wU = genU := by
    have h := he_spec j.down
    dsimp only at h
    exact (congrArg (e.hom.val.app (op U)) (SheafOfModules.exteriorPowerMk_def Ω (op U) _)).trans h
  have he'_U : e'.hom.val.app (op U) wU = genU := by
    have hspec' := he'_spec j.down
    dsimp only at hspec'
    have hspec'_mk : e'.hom.val.app (op (Proj.basicOpen H (x' j.down)))
        (SheafOfModules.exteriorPowerMk (R := P.sheaf) Ω (op (Proj.basicOpen H (x' j.down)))
          (fun m => D.d (X := op (Proj.basicOpen H (x' j.down)))
            ((Proj.awayToSection H (x' j.down))
              (HomogeneousLocalization.Away.mk H (hx' j.down) 1 (x' (j.down.succAbove m))
                (by simpa using hx' _))))) =
        (-1 : ℤ) ^ (j.down : ℕ) •
          Proj.twistingSheaf.const (𝒜 := H) (n := -(n + 1 : ℤ))
            (i := n + 1) (j := 0) (by push_cast; omega) 1 (x' j.down ^ (n + 1))
            SetLike.GradedOne.one_mem (by simpa using SetLike.pow_mem_graded (n + 1) (hx' j.down))
            (Proj.basicOpen H (x' j.down)) (by rw [Proj.basicOpen_pow _ _ _ (by omega)]) :=
      (congrArg (e'.hom.val.app (op (Proj.basicOpen H (x' j.down))))
        (SheafOfModules.exteriorPowerMk_def Ω (op (Proj.basicOpen H (x' j.down))) _)).trans hspec'
    have htr : ∀ (z₁ z₂ : SymmetricAlgebra R M) (_ : z₁ = z₂)
        (hz₁ : z₁ ∈ H 1) (hz₂ : z₂ ∈ H 1),
        e'.hom.val.app (op (Proj.basicOpen H z₁))
          (SheafOfModules.exteriorPowerMk (R := P.sheaf) Ω (op (Proj.basicOpen H z₁))
            (fun m => D.d (X := op (Proj.basicOpen H z₁))
              ((Proj.awayToSection H z₁)
                (HomogeneousLocalization.Away.mk H hz₁ 1 (x' (j.down.succAbove m))
                  (by simpa using hx' _))))) =
        (-1 : ℤ) ^ (j.down : ℕ) •
          Proj.twistingSheaf.const (𝒜 := H) (n := -(n + 1 : ℤ))
            (i := n + 1) (j := 0) (by push_cast; omega) 1 (z₁ ^ (n + 1))
            SetLike.GradedOne.one_mem (by simpa using SetLike.pow_mem_graded (n + 1) hz₁)
            (Proj.basicOpen H z₁) (by rw [Proj.basicOpen_pow _ _ _ (by omega)]) →
        e'.hom.val.app (op (Proj.basicOpen H z₂))
          (SheafOfModules.exteriorPowerMk (R := P.sheaf) Ω (op (Proj.basicOpen H z₂))
            (fun m => D.d (X := op (Proj.basicOpen H z₂))
              ((Proj.awayToSection H z₂)
                (HomogeneousLocalization.Away.mk H hz₂ 1 (x' (j.down.succAbove m))
                  (by simpa using hx' _))))) =
        (-1 : ℤ) ^ (j.down : ℕ) •
          Proj.twistingSheaf.const (𝒜 := H) (n := -(n + 1 : ℤ))
            (i := n + 1) (j := 0) (by push_cast; omega) 1 (z₂ ^ (n + 1))
            SetLike.GradedOne.one_mem (by simpa using SetLike.pow_mem_graded (n + 1) hz₂)
            (Proj.basicOpen H z₂) (by rw [Proj.basicOpen_pow _ _ _ (by omega)]) := by
      rintro z _ rfl hz₁ hz₂ h
      exact h
    have he'_y' := htr (x' j.down) (x j.down) hxj (hx' j.down) (hx j.down) hspec'_mk
    have hwedge_eq :
        SheafOfModules.exteriorPowerMk (R := P.sheaf) Ω (op U) (fun m => D.d (X := op U) (y' m)) =
          wU := by
      dsimp only [wU]
      congr 1
      funext m
      exact hDy m
    exact (congrArg (e'.hom.val.app (op U)) hwedge_eq.symm).trans he'_y'
  -- Restrict to `V ≤ U` and conclude using that `genU|_V` freely generates `Γ(T, V)`.
  let f : V ⟶ U := homOfLE hV
  have he_V : e.hom.val.app (op V) (W.val.map f.op wU) = T.val.map f.op genU :=
    (PresheafOfModules.naturality_apply e.hom.val f.op wU).trans (congrArg (T.val.map f.op) he_U)
  have he'_V : e'.hom.val.app (op V) (W.val.map f.op wU) = T.val.map f.op genU :=
    (PresheafOfModules.naturality_apply e'.hom.val f.op wU).trans (congrArg (T.val.map f.op) he'_U)
  have hbij := (projectiveSpaceNegativeTwistFrames H n x hx).1 j.down V f
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun s => ?_
  obtain ⟨r, hr⟩ := hbij.2 (e.hom.val.app (op V) s)
  have hsmul_e (a : Γ(P, V)) (z : W.val.obj (op V)) :
      e.hom.val.app (op V) (a • z) = a • e.hom.val.app (op V) z :=
    (e.hom.val.app (op V)).hom.map_smul a z
  have hsmul_e' (a : Γ(P, V)) (z : W.val.obj (op V)) :
      e'.hom.val.app (op V) (a • z) = a • e'.hom.val.app (op V) z :=
    (e'.hom.val.app (op V)).hom.map_smul a z
  have hs_eq : s = r • W.val.map f.op wU := by
    have hmap : e.hom.val.app (op V) (r • W.val.map f.op wU) = e.hom.val.app (op V) s :=
      (hsmul_e r _).trans ((congrArg (r • ·) he_V).trans hr)
    have hinv (z : W.val.obj (op V)) : e.inv.val.app (op V) (e.hom.val.app (op V) z) = z :=
      congrArg (fun φ : W ⟶ W => φ.val.app (op V) z) e.hom_inv_id
    exact (hinv s).symm.trans ((congrArg (e.inv.val.app (op V)) hmap.symm).trans (hinv _))
  exact (congrArg (e.hom.val.app (op V)) hs_eq).trans
    ((hsmul_e r _).trans
      ((congrArg (r • ·) he_V).trans
        ((congrArg (r • ·) he'_V).symm.trans
          ((hsmul_e' r _).symm.trans
            (congrArg (e'.hom.val.app (op V)) hs_eq.symm)))))

/-- Given a section of projective `n`-space over `Spec R` lying in the `j`-th coordinate open of a
basis `b`, shearing `b` by the values of the coordinate ratios along the section produces a basis
`b'` whose `j`-th coordinate ratios form a weakly regular sequence on the full `j`-th chart cutting
out the section, together with the differential wedge frame on that chart. -/
theorem projectiveResidue_standardChart
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (σ : Spec (CommRingCat.of R) ⟶ Proj (homogeneousSubmodule R M))
    (hσ : σ ≫ projToSpec R M = 𝟙 _)
    (j : ULift.{u} (Fin (n + 1)))
    (hj : ∀ z, σ z ∈ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b j))) :
    ∃ (d : ULift.{u} (Fin (n + 1)) → R)
      (b' : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
      (A₁ : CommRingCat.{u}) (g₁ : Fin n → A₁)
      (a₁ : Spec A₁ ⟶ Proj (homogeneousSubmodule R M)) (_ : IsOpenImmersion a₁)
      (k₁ : Spec (CommRingCat.of
        (A₁ ⧸ Ideal.span (Set.range (dotProductEquiv A₁ (Fin n) g₁)))) ⟶ Spec (CommRingCat.of R))
      (sq₁ : IsPullback k₁
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (Ideal.span (Set.range (dotProductEquiv A₁ (Fin n) g₁)))))) σ a₁)
      (t₁ : (pullback a₁).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) ≅
        tilde (ModuleCat.of A₁ A₁)),
      d j = 0 ∧ (∀ i, b' i = b i - d i • b j) ∧
      IsIso k₁ ∧ RingTheory.Sequence.IsWeaklyRegular A₁ (List.ofFn g₁) ∧
      IsFrameOfSection a₁ t₁ ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose.hom.val.app
        (op (a₁ ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) a₁ g₁)) ∧
      let H := homogeneousSubmodule R M
      let x (i : Fin (n + 1)) := SymmetricAlgebra.ι R M (b' (ULift.up i))
      let hx (i : Fin (n + 1)) : x i ∈ H 1 := ι_mem_homogeneousSubmodule R M _
      let y (i : Fin n) := (Proj.awayToSection H (x j.down))
        (HomogeneousLocalization.Away.mk H (hx j.down) 1 (x (j.down.succAbove i)) (by simpa using hx _))
      a₁ ''ᵁ ⊤ = Proj.basicOpen H (x j.down) ∧ ∀ i, HEq (affineChartSection a₁ (g₁ i)) (y i) := by
  classical
  let H := homogeneousSubmodule R M
  let P := Proj H
  let p := projToSpec R M
  let T := Proj.twistingSheaf H (-(n + 1 : ℤ))
  let x₀ (i : Fin (n + 1)) := SymmetricAlgebra.ι R M (b (ULift.up i))
  let hx₀ (i : Fin (n + 1)) : x₀ i ∈ H 1 := ι_mem_homogeneousSubmodule R M _
  let U : P.Opens := Proj.basicOpen H (x₀ j.down)
  have hσU : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ σ ⁻¹ᵁ U := fun z _ => hj z
  let A₀ : CommRingCat.{u} := CommRingCat.of (HomogeneousLocalization.Away H (x₀ j.down))
  let a₀ : Spec A₀ ⟶ P := Proj.awayι H (x₀ j.down) (hx₀ j.down) zero_lt_one
  let ev : A₀ →+* R :=
    (Proj.awayToSection H (x₀ j.down) ≫ σ.appLE U ⊤ hσU ≫
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom
  -- Show `Spec.map (ofHom ev) ≫ a₀ = σ`.
  have hfac : Spec.map (CommRingCat.ofHom ev) ≫ a₀ = σ := by
    have h1 := Proj.toSpecΓ_SpecMap_awayToSection_appLE_awayι σ (hx₀ j.down) zero_lt_one hσU
    have htop_eq : (⊤ : (Spec (CommRingCat.of R)).Opens).toSpecΓ =
        (⊤ : (Spec (CommRingCat.of R)).Opens).ι ≫
          Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom := by
      rw [Scheme.Opens.toSpecΓ_top, SpecMap_ΓSpecIso_hom]
    have hcomp : Spec.map (CommRingCat.ofHom ev) =
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫
          Spec.map (Proj.awayToSection H (x₀ j.down) ≫ σ.appLE U ⊤ hσU) := by
      rw [← Spec.map_comp]
      rfl
    have h2 : (⊤ : (Spec (CommRingCat.of R)).Opens).ι ≫
        (Spec.map (CommRingCat.ofHom ev) ≫ a₀) =
        (⊤ : (Spec (CommRingCat.of R)).Opens).ι ≫ σ := by
      rw [hcomp, ← Category.assoc, ← Category.assoc, ← htop_eq, Category.assoc]
      exact h1
    have hι_iso : IsIso (⊤ : (Spec (CommRingCat.of R)).Opens).ι :=
      (Scheme.topIso (Spec (CommRingCat.of R))).isIso_hom
    exact (cancel_epi (⊤ : (Spec (CommRingCat.of R)).Opens).ι).mp h2
  -- Define `d` and sheared basis `b'`.
  let d : ULift.{u} (Fin (n + 1)) → R := fun i =>
    if i = j then 0 else ev (TauCeti.SymmetricAlgebra.awayLinearMap R (b j) (b i))
  have hd : d j = 0 := ite_eq_left rfl
  let fShear : M →ₗ[R] M := b.constr R fun i => b i - d i • b j
  let gShear : M →ₗ[R] M := b.constr R fun i => b i + d i • b j
  have hfg : fShear.comp gShear = LinearMap.id := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fShear, gShear, Module.Basis.constr_basis,
      map_add, map_smul, hd, zero_smul, sub_zero]
    abel
  have hgf : gShear.comp fShear = LinearMap.id := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fShear, gShear, Module.Basis.constr_basis,
      map_sub, map_smul, hd, zero_smul, add_zero]
    abel
  let eShear : M ≃ₗ[R] M := LinearEquiv.ofLinearMap fShear gShear hfg hgf
  let b' : Module.Basis (ULift.{u} (Fin (n + 1))) R M := b.map eShear
  have hb' : ∀ i, b' i = b i - d i • b j := fun i => by
    simp only [b', Module.Basis.map_apply, eShear, LinearEquiv.coe_ofLinearMap, fShear,
      Module.Basis.constr_basis]
  have hbj : b' j = b j := by rw [hb' j, hd, zero_smul, sub_zero]
  -- Define the standard chart data for `b'`.
  let x (i : Fin (n + 1)) := SymmetricAlgebra.ι R M (b' (ULift.up i))
  let hx (i : Fin (n + 1)) : x i ∈ H 1 := ι_mem_homogeneousSubmodule R M _
  have hxj : x j.down = x₀ j.down := congrArg (SymmetricAlgebra.ι R M) hbj
  let A₁ : CommRingCat.{u} := CommRingCat.of (HomogeneousLocalization.Away H (x j.down))
  let a₁ : Spec A₁ ⟶ P := Proj.awayι H (x j.down) (hx j.down) zero_lt_one
  let g₁ : Fin n → A₁ := fun i =>
    HomogeneousLocalization.Away.mk H (hx j.down) 1 (x (j.down.succAbove i)) (by simpa using hx _)
  -- Polynomial ring equivalence for `A₁` via `b'.symmetricAlgebraAwayEquiv`.
  let eIdx : {k : ULift.{u} (Fin (n + 1)) // k ≠ j} ≃ Fin n :=
    { toFun := fun k => (finSuccAboveEquiv j.down).symm ⟨k.1.down, fun h => k.2 (ULift.ext h)⟩
      invFun := fun i => ⟨ULift.up (j.down.succAbove i), fun h =>
        j.down.succAbove_ne i (congrArg ULift.down h)⟩
      left_inv := fun k => by
        apply Subtype.ext
        apply ULift.ext
        exact congrArg Subtype.val ((finSuccAboveEquiv j.down).apply_symm_apply
          ⟨k.1.down, fun h => k.2 (ULift.ext h)⟩)
      right_inv := fun i => (finSuccAboveEquiv j.down).symm_apply_apply i }
  let ePoly : A₁ ≃ₐ[R] MvPolynomial (Fin n) R :=
    (b'.symmetricAlgebraAwayEquiv j).trans (MvPolynomial.renameEquiv R eIdx)
  have hePoly_g₁ (i : Fin n) : ePoly (g₁ i) = MvPolynomial.X i := by
    have hmk : g₁ i = TauCeti.SymmetricAlgebra.awayLinearMap R (b' j) (b' (eIdx.symm i).1) :=
      (TauCeti.SymmetricAlgebra.awayLinearMap_apply R (b' j) (b' (eIdx.symm i).1)).symm
    change MvPolynomial.rename eIdx (b'.symmetricAlgebraAwayEquiv j (g₁ i)) = MvPolynomial.X i
    rw [hmk, ← b'.symmetricAlgebraAwayEquiv_symm_X j (eIdx.symm i), AlgEquiv.apply_symm_apply,
      MvPolynomial.rename_X, eIdx.apply_symm_apply]
  -- Weak regularity of `List.ofFn g₁`.
  have hg₁ : RingTheory.Sequence.IsWeaklyRegular A₁ (List.ofFn g₁) := by
    have hX : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) R)
        (List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)) := by
      have hlist : List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R) =
          (List.finRange n).map MvPolynomial.X := by
        rw [List.ofFn_eq_map]
      rw [hlist]
      exact MvPolynomial.isWeaklyRegular_map_X (List.finRange n) (List.nodup_finRange n)
    rw [Stacks.Koszul.isWeaklyRegular_ringEquiv ePoly.toRingEquiv]
    have hmap : (List.ofFn g₁).map ePoly.toRingEquiv =
        List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R) := by
      rw [List.map_ofFn]
      congr 1
      funext i
      exact hePoly_g₁ i
    rw [hmap]
    exact hX
  -- Transport `ev` to `A₁` and show `ker ev₁ = Ideal.span (Set.range (dotProductEquiv A₁ _ g₁))`.
  let ev₁ : A₁ →+* R :=
    (Proj.awayToSection H (x j.down) ≫
      σ.appLE (Proj.basicOpen H (x j.down)) ⊤ (fun z _ => by rw [hxj]; exact hj z) ≫
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom
  have hfac₁ : Spec.map (CommRingCat.ofHom ev₁) ≫ a₁ = σ := by
    have htr : ∀ (z₁ z₂ : SymmetricAlgebra R M) (_ : z₁ = z₂)
        (hz₁ : z₁ ∈ H 1) (hz₂ : z₂ ∈ H 1)
        (hσ₁ : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ σ ⁻¹ᵁ Proj.basicOpen H z₁)
        (hσ₂ : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ σ ⁻¹ᵁ Proj.basicOpen H z₂),
        Spec.map (Proj.awayToSection H z₂ ≫ σ.appLE (Proj.basicOpen H z₂) ⊤ hσ₂ ≫
            (Scheme.ΓSpecIso (CommRingCat.of R)).hom) ≫
          Proj.awayι H z₂ hz₂ zero_lt_one = σ →
        Spec.map (Proj.awayToSection H z₁ ≫ σ.appLE (Proj.basicOpen H z₁) ⊤ hσ₁ ≫
            (Scheme.ΓSpecIso (CommRingCat.of R)).hom) ≫
          Proj.awayι H z₁ hz₁ zero_lt_one = σ := by
      rintro z _ rfl hz₁ hz₂ hσ₁ hσ₂ h
      exact h
    exact htr (x j.down) (x₀ j.down) hxj (hx j.down) (hx₀ j.down)
      (fun z _ => by rw [hxj]; exact hj z) hσU hfac
  have hev₁_alg (r : R) : ev₁ (algebraMap R A₁ r) = r := by
    have hcomp : Spec.map (CommRingCat.ofHom ev₁) ≫ (a₁ ≫ p) = 𝟙 (Spec (CommRingCat.of R)) := by
      rw [← Category.assoc, hfac₁, hσ]
    have hap : a₁ ≫ p = Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom H (Submonoid.powers (x j.down))).comp
          (algebraMap R (H 0)))) :=
      TauCeti.SymmetricAlgebra.awayι_projToSpec R M (hx j.down) zero_lt_one
    rw [hap, ← Spec.map_comp, ← Spec.map_id] at hcomp
    have hring := Spec.map_injective hcomp
    have hr := ConcreteCategory.congr_hom hring r
    have halg : algebraMap R A₁ r =
        (HomogeneousLocalization.fromZeroRingHom H (Submonoid.powers (x j.down)))
          (algebraMap R (H 0) r) :=
      RingHom.congr_fun
        (HomogeneousLocalization.algebraMap_eq_comp H (Submonoid.powers (x j.down))) r
    rw [halg]
    exact hr
  have hev₁_g₁ (i : Fin n) : ev₁ (g₁ i) = 0 := by
    let k := ULift.up (j.down.succAbove i)
    have hkj : k ≠ j := fun h => j.down.succAbove_ne i (congrArg ULift.down h)
    have hg_eq : g₁ i = TauCeti.SymmetricAlgebra.awayLinearMap R (b' j) (b k) -
        algebraMap R A₁ (d k) := by
      have h1 := TauCeti.SymmetricAlgebra.awayLinearMap_apply R (b' j) (b' k)
      have hsmul1 : d k • (1 : HomogeneousLocalization.Away H (x j.down)) =
          algebraMap R A₁ (d k) :=
        (Algebra.algebraMap_eq_smul_one (A := HomogeneousLocalization.Away H (x j.down)) (d k)).symm
      have hlin : TauCeti.SymmetricAlgebra.awayLinearMap R (b' j) (b' k) =
          TauCeti.SymmetricAlgebra.awayLinearMap R (b' j) (b k) -
            d k • (1 : HomogeneousLocalization.Away H (x j.down)) := by
        rw [hb' k, map_sub, map_smul, ← hbj, TauCeti.SymmetricAlgebra.awayLinearMap_self]
      rw [h1, hsmul1] at hlin
      exact hlin
    have hdk : d k = ev₁ (TauCeti.SymmetricAlgebra.awayLinearMap R (b' j) (b k)) := by
      dsimp only [d]
      rw [ite_eq_right hkj]
      have htr : ∀ (v₁ v₂ : M) (_ : v₁ = v₂)
          (hσ₁ : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤
            σ ⁻¹ᵁ Proj.basicOpen H (SymmetricAlgebra.ι R M v₁))
          (hσ₂ : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤
            σ ⁻¹ᵁ Proj.basicOpen H (SymmetricAlgebra.ι R M v₂)),
          (Proj.awayToSection H (SymmetricAlgebra.ι R M v₁) ≫
              σ.appLE (Proj.basicOpen H (SymmetricAlgebra.ι R M v₁)) ⊤ hσ₁ ≫
              (Scheme.ΓSpecIso (CommRingCat.of R)).hom)
            (TauCeti.SymmetricAlgebra.awayLinearMap R v₁ (b k)) =
          (Proj.awayToSection H (SymmetricAlgebra.ι R M v₂) ≫
              σ.appLE (Proj.basicOpen H (SymmetricAlgebra.ι R M v₂)) ⊤ hσ₂ ≫
              (Scheme.ΓSpecIso (CommRingCat.of R)).hom)
            (TauCeti.SymmetricAlgebra.awayLinearMap R v₂ (b k)) := by
        rintro v _ rfl _ _
        rfl
      exact htr (b j) (b' j) hbj.symm hσU (fun z _ => by rw [hbj]; exact hj z)
    rw [hg_eq, map_sub, hev₁_alg, hdk, sub_self]
  let I₁ : Ideal A₁ := Ideal.span (Set.range (dotProductEquiv A₁ (Fin n) g₁))
  have hI₁_eq : I₁ = Ideal.span (Set.range g₁) := span_range_dotProductEquiv_eq g₁
  have hker : RingHom.ker ev₁ = I₁ := by
    let evP : MvPolynomial (Fin n) R →+* R := ev₁.comp ePoly.symm.toRingHom
    have hevP_eq : evP =
        (MvPolynomial.aeval (0 : Fin n → R) : MvPolynomial (Fin n) R →ₐ[R] R).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        show ev₁ (ePoly.symm (MvPolynomial.C r)) =
          (MvPolynomial.aeval (0 : Fin n → R)) (MvPolynomial.C r)
        rw [MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
          Algebra.algebraMap_self, RingHom.id_apply]
        exact hev₁_alg r
      · intro i
        show ev₁ (ePoly.symm (MvPolynomial.X i)) =
          (MvPolynomial.aeval (0 : Fin n → R)) (MvPolynomial.X i)
        rw [MvPolynomial.aeval_X, Pi.zero_apply, ← hePoly_g₁ i, AlgEquiv.symm_apply_apply]
        exact hev₁_g₁ i
    have hkerP : RingHom.ker evP =
        Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)) := by
      rw [hevP_eq]
      exact Stacks.MvPolynomial.ker_aeval_zero R n
    have hmap : Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)) =
        (Ideal.span (Set.range g₁)).map ePoly.toRingHom := by
      rw [Ideal.map_span]
      congr 1
      ext q
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨g₁ i, ⟨i, rfl⟩, hePoly_g₁ i⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, (hePoly_g₁ i).symm⟩
    ext f
    rw [RingHom.mem_ker, hI₁_eq]
    have hf : ev₁ f = evP (ePoly f) := by
      change ev₁ f = ev₁ (ePoly.symm (ePoly f))
      rw [AlgEquiv.symm_apply_apply]
    rw [hf, ← RingHom.mem_ker, hkerP, hmap]
    constructor
    · intro hfP
      have hcomap : f ∈ Ideal.comap ePoly.toRingHom ((Ideal.span (Set.range g₁)).map ePoly.toRingHom) :=
        hfP
      rwa [Ideal.comap_map_of_bijective ePoly.toRingHom ePoly.bijective] at hcomap
    · intro hfI
      exact Ideal.mem_map_of_mem ePoly.toRingHom hfI
  -- Build the quotient isomorphism `eQuot : A₁ ⧸ I₁ ≃+* R` and pullback square `sq₁`.
  let eQuot : A₁ ⧸ I₁ ≃+* R :=
    RingEquiv.ofBijective (Ideal.Quotient.lift I₁ ev₁ fun x hx => by
      rwa [← RingHom.mem_ker, hker]) ⟨
      (RingHom.injective_iff_ker_eq_bot _).mpr (by
        rw [RingHom.ker_eq_bot_iff_eq_zero]
        intro q hq
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [Ideal.Quotient.eq_zero_iff_mem, ← hker, RingHom.mem_ker]
        exact hq),
      fun r => ⟨Ideal.Quotient.mk I₁ (algebraMap R A₁ r), hev₁_alg r⟩⟩
  let k₁ : Spec (CommRingCat.of (A₁ ⧸ I₁)) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom eQuot.symm.toRingHom)
  have hk₁ : IsIso k₁ := by
    have : IsIso (CommRingCat.ofHom eQuot.symm.toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr eQuot.symm.bijective
    exact Functor.map_isIso Scheme.Spec (CommRingCat.ofHom eQuot.symm.toRingHom).op
  have hsq_w : k₁ ≫ σ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I₁)) ≫ a₁ := by
    have hcomp : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I₁)) =
        k₁ ≫ Spec.map (CommRingCat.ofHom ev₁) := by
      rw [← Spec.map_comp]
      congr 1
      ext x
      change Ideal.Quotient.mk I₁ x = eQuot.symm (ev₁ x)
      apply eQuot.injective
      rw [eQuot.apply_symm_apply]
      rfl
    rw [hcomp, Category.assoc, hfac₁]
  have sq₁ : IsPullback k₁ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I₁))) σ a₁ := by
    refine ⟨⟨hsq_w⟩, ⟨Limits.PullbackCone.IsLimit.mk hsq_w
      (fun s => s.fst ≫ inv k₁)
      (fun s => by simp)
      (fun s => ?_)
      (fun s m hm _ => by rw [← hm, Category.assoc, IsIso.hom_inv_id, Category.comp_id])⟩⟩
    apply (cancel_mono a₁).mp
    rw [Category.assoc, ← hsq_w, ← Category.assoc, Category.assoc s.fst, IsIso.inv_hom_id,
      Category.comp_id]
    exact s.condition
  -- Show `a₁ ''ᵁ ⊤ = Proj.basicOpen H (x j.down)` and `HEq (affineChartSection a₁ (g₁ i)) (y i)`.
  have ha₁_range : a₁ ''ᵁ ⊤ = Proj.basicOpen H (x j.down) :=
    (Scheme.Hom.image_top_eq_opensRange a₁).trans
      (Proj.opensRange_awayι H (x j.down) (hx j.down) zero_lt_one)
  let y (i : Fin n) : Γ(P, Proj.basicOpen H (x j.down)) :=
    (Proj.awayToSection H (x j.down)) (g₁ i)
  have hsec_eq (i : Fin n) :
      P.presheaf.map (eqToHom ha₁_range).op (y i) = affineChartSection a₁ (g₁ i) := by
    apply (ConcreteCategory.isIso_iff_bijective (a₁.appIso ⊤).hom).mp inferInstance |>.1
    have hL : (a₁.appIso ⊤).hom (P.presheaf.map (eqToHom ha₁_range).op (y i)) =
        (Scheme.ΓSpecIso A₁).inv (g₁ i) := by
      change (P.presheaf.map (eqToHom ha₁_range).op ≫ (a₁.appIso ⊤).hom) (y i) = _
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
      exact ConcreteCategory.congr_hom (Proj.awayToSection_comp_awayι_appLE (hx j.down) zero_lt_one)
        (g₁ i)
    have hR : (a₁.appIso ⊤).hom (affineChartSection a₁ (g₁ i)) =
        (Scheme.ΓSpecIso A₁).inv (g₁ i) := by
      rw [affineChartSection_eq]
      change ((Scheme.ΓSpecIso A₁).inv ≫ (a₁.appIso ⊤).inv ≫ (a₁.appIso ⊤).hom) (g₁ i) = _
      rw [Iso.inv_hom_id, Category.comp_id]
    exact hL.trans hR.symm
  have hsec_heq (i : Fin n) : HEq (affineChartSection a₁ (g₁ i)) (y i) := by
    have htr : ∀ (V₁ V₂ : P.Opens) (hV : V₁ = V₂) (s₁ : Γ(P, V₁)) (s₂ : Γ(P, V₂)),
        P.presheaf.map (eqToHom hV).op s₂ = s₁ → HEq s₁ s₂ := by
      rintro V _ rfl s₁ s₂ h
      simp only [eqToHom_refl, op_id] at h
      subst h
      exact HEq.rfl
    exact htr _ _ ha₁_range (affineChartSection a₁ (g₁ i)) (y i) (hsec_eq i)
  -- Build target frame `t₁` sending `e_b'(affineChartWedge p a₁ g₁)` to `1`.
  let wTarget : Γ(T, a₁ ''ᵁ ⊤) :=
    (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose.hom.val.app
      (op (a₁ ''ᵁ ⊤)) (affineChartWedge p a₁ g₁)
  have hwTarget_eq : wTarget = T.val.map (eqToHom ha₁_range).op
      ((-1 : ℤ) ^ (j.down : ℕ) •
        Proj.twistingSheaf.const (𝒜 := H) (n := -(n + 1 : ℤ))
          (i := n + 1) (j := 0) (by push_cast; omega) 1 (x j.down ^ (n + 1))
          SetLike.GradedOne.one_mem (by simpa using SetLike.pow_mem_graded (n + 1) (hx j.down))
          (Proj.basicOpen H (x j.down)) (by rw [Proj.basicOpen_pow _ _ _ (by omega)])) := by
    let α := InducedCategory.Hom.hom
      (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
        (Spec (CommRingCat.of R)).sheaf P.sheaf).symm ⟨p.c⟩)
    let D := (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' α).postcomp
      ((PresheafOfModules.sheafificationAdjunction (𝟙 P.ringCatSheaf.obj)).unit.app _)
    let wedgeU := SheafOfModules.exteriorPowerMk (R := P.sheaf) (relativeDifferentialSheaf p)
      (op (Proj.basicOpen H (x j.down))) (fun i => D.d (X := op (Proj.basicOpen H (x j.down))) (y i))
    have hwedge : ((SheafOfModules.exteriorPower P.sheaf n).obj (relativeDifferentialSheaf p)).val.map
        (eqToHom ha₁_range).op wedgeU = affineChartWedge p a₁ g₁ := by
      rw [affineChartWedge_eq]
      refine (SheafOfModules.exteriorPower_obj_map_mk (R := P.sheaf) (relativeDifferentialSheaf p)
        (eqToHom ha₁_range).op _).trans ?_
      congr 1
      funext i
      rw [affineChartDifferential_eq, ← hsec_eq i]
      exact (D.d_map (eqToHom ha₁_range).op (y i)).symm
    let e_b' := (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose
    have hnat := PresheafOfModules.naturality_apply e_b'.hom.val (eqToHom ha₁_range).op wedgeU
    have hspec := (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose_spec j.down
    dsimp only at hspec
    have hspec_mk : e_b'.hom.val.app (op (Proj.basicOpen H (x j.down))) wedgeU =
        (-1 : ℤ) ^ (j.down : ℕ) •
          Proj.twistingSheaf.const (𝒜 := H) (n := -(n + 1 : ℤ))
            (i := n + 1) (j := 0) (by push_cast; omega) 1 (x j.down ^ (n + 1))
            SetLike.GradedOne.one_mem (by simpa using SetLike.pow_mem_graded (n + 1) (hx j.down))
            (Proj.basicOpen H (x j.down)) (by rw [Proj.basicOpen_pow _ _ _ (by omega)]) :=
      (congrArg (e_b'.hom.val.app (op (Proj.basicOpen H (x j.down))))
        (SheafOfModules.exteriorPowerMk_def (R := P.sheaf) (relativeDifferentialSheaf p)
          (op (Proj.basicOpen H (x j.down))) _)).trans hspec
    exact (congrArg (e_b'.hom.val.app (op (a₁ ''ᵁ ⊤))) hwedge.symm).trans
      (hnat.trans (congrArg (T.val.map (eqToHom ha₁_range).op) hspec_mk))
  have hbij_w : Function.Bijective (fun c : Γ(P, a₁ ''ᵁ ⊤) => c • wTarget) := by
    rw [hwTarget_eq]
    exact (projectiveSpaceNegativeTwistFrames H n x hx).1 j.down (a₁ ''ᵁ ⊤) (eqToHom ha₁_range)
  let linU : Γ(P, a₁ ''ᵁ ⊤) ≃ₗ[Γ(P, a₁ ''ᵁ ⊤)] Γ(T, a₁ ''ᵁ ⊤) :=
    LinearEquiv.ofBijective
      { toFun := fun c => c • wTarget
        map_add' := fun c₁ c₂ => add_smul c₁ c₂ wTarget
        map_smul' := fun c₁ c₂ => mul_smul c₁ c₂ wTarget } hbij_w
  let bU : Module.Basis Unit Γ(P, a₁ ''ᵁ ⊤) Γ(T, a₁ ''ᵁ ⊤) :=
    Module.Basis.ofEquivFun
      (linU.symm.trans (LinearEquiv.funUnique Unit Γ(P, a₁ ''ᵁ ⊤) Γ(P, a₁ ''ᵁ ⊤)).symm)
  have hbU : bU () = wTarget := by
    apply linU.symm.injective
    have h1 : bU.repr (bU ()) () = 1 := by simp [Module.Basis.repr_self]
    have h2 : bU.repr (bU ()) () = linU.symm (bU ()) := rfl
    have h3 : linU.symm wTarget = 1 := by
      apply linU.injective
      rw [LinearEquiv.apply_symm_apply]
      change wTarget = (1 : Γ(P, a₁ ''ᵁ ⊤)) • wTarget
      exact (one_smul _ wTarget).symm
    exact h2.symm.trans (h1.trans h3.symm)
  have hU_aff : IsAffineOpen (a₁ ''ᵁ ⊤) := by
    rw [ha₁_range]
    exact Proj.isAffineOpen_basicOpen H (x j.down) (hx j.down) zero_lt_one
  obtain ⟨bPull, hbPull⟩ := exists_basis_pullbackSectionsLE a₁ T hU_aff (isAffineOpen_top (Spec A₁))
    (a₁.preimage_image_eq ⊤).ge bU
  let s₁ : Γ((pullback a₁).obj T, ⊤) :=
    a₁.pullbackSectionsLE T (a₁ ''ᵁ ⊤) ⊤ (a₁.preimage_image_eq ⊤).ge wTarget
  have hbPull_eq : bPull () = s₁ := by rw [hbPull (), hbU]
  -- Build the `A₁`-module iso `ModuleCat.of A₁ A₁ ≅ moduleSpecΓFunctor.obj ((pullback a₁).obj T)`.
  let N : (Spec A₁).Modules := (pullback a₁).obj T
  have : N.IsQuasicoherent := Stacks.Modules.isQuasicoherent_pullback a₁ T inferInstance
  let MΓ : ModuleCat.{u} A₁ := (modulesSpecToSheaf.obj N).presheaf.obj (op ⊤)
  let s₁' : MΓ := s₁
  let toΓ : MΓ → Γ(N, ⊤) := fun m => m
  have hsmul_MΓ (r : A₁) (m : MΓ) :
      toΓ (r • m) = ((Scheme.ΓSpecIso A₁).inv r) • toΓ m := by
    have h := Scheme.Modules.smul_Spec_def (R := A₁) (M := N) (U := ⊤) r m
    rw [show (⊤ : (Spec A₁).Opens).leTop = 𝟙 ⊤ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id] at h
    exact h
  let φLin : A₁ →ₗ[A₁] MΓ :=
    { toFun := fun r => r • s₁'
      map_add' := fun r₁ r₂ => add_smul r₁ r₂ s₁'
      map_smul' := fun r₁ r₂ => mul_smul r₁ r₂ s₁' }
  have hφ_bij : Function.Bijective φLin := by
    have hcomp : (toΓ ∘ φLin : A₁ → Γ(N, ⊤)) = (fun c : Γ(Spec A₁, ⊤) => c • bPull ()) ∘
        (Scheme.ΓSpecIso A₁).inv := by
      funext r
      change toΓ (r • s₁') = (Scheme.ΓSpecIso A₁).inv r • bPull ()
      rw [hsmul_MΓ, hbPull_eq]
    change Function.Bijective (toΓ ∘ φLin : A₁ → Γ(N, ⊤))
    rw [hcomp]
    refine Function.Bijective.comp ?_
      ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso A₁).inv).mp inferInstance)
    have hlin : (fun c : Γ(Spec A₁, ⊤) => c • bPull ()) =
        (LinearEquiv.funUnique Unit Γ(Spec A₁, ⊤) Γ(Spec A₁, ⊤)).symm.trans bPull.equivFun.symm := by
      funext c
      simp [Module.Basis.equivFun_symm_apply]
    rw [hlin]
    exact LinearEquiv.bijective _
  let φIso : ModuleCat.of A₁ A₁ ≅ MΓ := (LinearEquiv.ofBijective φLin hφ_bij).toModuleIso
  let t₁ : N ≅ tilde (ModuleCat.of A₁ A₁) :=
    (asIso N.fromTildeΓ).symm ≪≫ (tilde.functor A₁).mapIso φIso.symm
  have ht₁ : IsFrameOfSection a₁ t₁ wTarget := by
    rw [isFrameOfSection_iff]
    change t₁.hom.app ⊤ s₁ = tilde.toOpen (ModuleCat.of A₁ A₁) ⊤ (1 : A₁)
    have hinv_apply : t₁.inv.app ⊤ (tilde.toOpen (ModuleCat.of A₁ A₁) ⊤ (1 : A₁)) = s₁ := by
      change N.fromTildeΓ.app ⊤
        (((tilde.functor A₁).map φIso.hom).app ⊤ (tilde.toOpen (ModuleCat.of A₁ A₁) ⊤ (1 : A₁))) = s₁
      have h1 : ((tilde.functor A₁).map φIso.hom).app ⊤
            (tilde.toOpen (ModuleCat.of A₁ A₁) ⊤ (1 : A₁)) =
          tilde.toOpen MΓ ⊤ (φIso.hom (1 : A₁)) :=
        congrArg (fun g : ModuleCat.of A₁ A₁ ⟶ _ => g (1 : A₁))
          (tilde.toOpen_map_app φIso.hom ⊤)
      have h2 : φIso.hom (1 : A₁) = s₁' := one_smul A₁ s₁'
      have h3 : N.fromTildeΓ.app ⊤ (tilde.toOpen MΓ ⊤ s₁') = s₁ := by
        have htop := congrArg (fun g : MΓ ⟶ _ => g s₁')
          (Scheme.Modules.toOpen_fromTildeΓ_app N ⊤)
        have hmapid : (modulesSpecToSheaf.obj N).obj.map (homOfLE (le_top : (⊤ : (Spec A₁).Opens) ≤ ⊤)).op =
            𝟙 MΓ :=
          (modulesSpecToSheaf.obj N).obj.map_id (op ⊤)
        rw [hmapid] at htop
        exact htop
      rw [h1, h2, h3]
    rw [← hinv_apply]
    exact congrArg (fun g : tilde (ModuleCat.of A₁ A₁) ⟶ _ => g.app ⊤ _) t₁.inv_hom_id
  exact ⟨d, b', A₁, g₁, a₁, inferInstance, k₁, sq₁, t₁, hd, hb', hk₁, hg₁, ht₁, ha₁_range, hsec_heq⟩

end HodgeAtoms
