module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Tilde
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry TensorProduct

universe u

private noncomputable def tensorKerEquivCotangent
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (A : Algebra.Extension.{u} R B) :
    (B ⊗[A.Ring] A.ker) ≃ₗ[B] A.Cotangent := by
  let fwd : B ⊗[A.Ring] A.ker →ₗ[B] A.Cotangent :=
    Algebra.Extension.Cotangent.mk.liftBaseChange B
  let bwdLin : A.ker →ₗ[A.Ring] B ⊗[A.Ring] A.ker :=
    TensorProduct.mk A.Ring B A.ker 1
  have hbwdKer : A.ker • (⊤ : Submodule A.Ring A.ker) ≤ LinearMap.ker bwdLin := by
    rw [Submodule.smul_le]
    rintro a ha ⟨x, hx⟩ _
    rw [LinearMap.mem_ker]
    change (1 : B) ⊗ₜ[A.Ring] (a • (⟨x, hx⟩ : A.ker)) = 0
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    have ha0 : algebraMap A.Ring B a = 0 := ha
    rw [ha0, TensorProduct.zero_tmul]
  let bwdQ : A.ker.Cotangent →ₗ[A.Ring] B ⊗[A.Ring] A.ker :=
    Submodule.liftQ _ bwdLin hbwdKer
  let bwd : A.Cotangent →ₗ[B] B ⊗[A.Ring] A.ker :=
    { toFun := fun m => bwdQ m.val
      map_add' := fun m n => by simp [bwdQ]
      map_smul' := fun b m => by
        obtain ⟨a, rfl⟩ := A.algebraMap_surjective b
        rw [RingHom.id_apply]
        have h1 : (algebraMap A.Ring B a • m).val = a • m.val := by
          obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective m
          rw [algebraMap_smul, ← map_smul, Algebra.Extension.Cotangent.val_mk,
            Algebra.Extension.Cotangent.val_mk, map_smul]
        rw [h1, bwdQ.map_smul, algebraMap_smul] }
  have hbwd_mk (x : A.ker) : bwd (Algebra.Extension.Cotangent.mk x) = (1 : B) ⊗ₜ[A.Ring] x :=
    rfl
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · ext m
    obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective m
    change fwd (bwd (Algebra.Extension.Cotangent.mk x)) = Algebra.Extension.Cotangent.mk x
    rw [hbwd_mk]
    simp [fwd]
  · ext x
    change bwd (fwd ((1 : B) ⊗ₜ[A.Ring] x)) = (1 : B) ⊗ₜ[A.Ring] x
    simp only [fwd, LinearMap.liftBaseChange_tmul, one_smul]
    exact hbwd_mk x

private lemma tensorKerEquivCotangent_one_tmul
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (A : Algebra.Extension.{u} R B) (x : A.ker) :
    tensorKerEquivCotangent A ((1 : B) ⊗ₜ[A.Ring] x) = Algebra.Extension.Cotangent.mk x := by
  change (Algebra.Extension.Cotangent.mk.liftBaseChange B) ((1 : B) ⊗ₜ[A.Ring] x) = _
  simp

private lemma ofIdealTopSheafIsoTilde_hom_app_mk
    {R : CommRingCat.{u}} (I : Ideal R) (x : I) :
    (Scheme.IdealSheafData.ofIdealTopSheafIsoTilde (R := R) I).hom.app ⊤
        (Scheme.IdealSheafData.ofIdealTopSectionsMk (R := R) I x) =
      tilde.toOpen (R := R) (ModuleCat.of R I) ⊤ x := by
  let M₀ : ModuleCat.{u} R := ModuleCat.of R I
  let J := Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso R).inv.hom)
  have hinv : (Scheme.IdealSheafData.ofIdealTopSheafIsoTilde (R := R) I).inv.app ⊤
      (tilde.toOpen (R := R) M₀ ⊤ x) =
      Scheme.IdealSheafData.ofIdealTopSectionsMk (R := R) I x := by
    have hstep := congrArg
      (fun ψ : tilde M₀ ⟶ J.sheaf => tilde.toOpen M₀ ⊤ ≫ (modulesSpecToSheaf.map ψ).hom.app (.op ⊤))
      (Scheme.IdealSheafData.ofIdealTopSheafIsoTilde_inv (R := R) I)
    erw [CategoryTheory.Functor.map_comp] at hstep
    have hstep' : tilde.toOpen M₀ ⊤ ≫
        (modulesSpecToSheaf.map
          (Scheme.IdealSheafData.ofIdealTopSheafIsoTilde (R := R) I).inv).hom.app (.op ⊤) =
        _ :=
      hstep.trans (by
        erw [tilde.toOpen_map_app_assoc, Scheme.Modules.toOpen_fromTildeΓ_app,
          CategoryTheory.Functor.map_id, Category.comp_id]
        rfl)
    have hval := congrArg (fun g : M₀ ⟶ _ => g x) hstep'
    rw [ModuleCat.comp_apply] at hval
    exact hval.trans (Scheme.IdealSheafData.ofIdealTopSectionsEquiv_apply I x)
  rw [← hinv]
  exact congrArg (fun φ : tilde M₀ ⟶ tilde M₀ =>
      φ.app ⊤ (tilde.toOpen (R := R) M₀ ⊤ x))
    (Scheme.IdealSheafData.ofIdealTopSheafIsoTilde (R := R) I).inv_hom_id

private lemma tilde_map_app_top_toOpen {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (φ : M ⟶ N) (m : M) :
    ((tilde.functor R).map φ).app ⊤ (tilde.toOpen M ⊤ m) = tilde.toOpen N ⊤ (φ m) := by
  have h := congrArg (fun g : M ⟶ _ => g m) (tilde.toOpen_map_app φ ⊤)
  exact h

private lemma tilde_pullback_extend_iso_spec
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (A : Algebra.Extension.{u} R B) :
    let φAB : CommRingCat.of A.Ring ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap A.Ring B)
    let M₀ : ModuleCat.{u} (CommRingCat.of A.Ring) := ModuleCat.of (CommRingCat.of A.Ring) A.ker
    let A₁ := ModuleCat.of B A.Cotangent
    ∃ e : (Scheme.Modules.pullback (Spec.map φAB)).obj (tilde M₀) ≅ tilde A₁,
      ∀ x : A.ker,
        e.hom.app ⊤ ((Spec.map φAB).pullbackSections (tilde M₀) ⊤
          (tilde.toOpen (R := CommRingCat.of A.Ring) M₀ ⊤ x)) =
          tilde.toOpen (R := CommRingCat.of B) A₁ ⊤ (Algebra.Extension.Cotangent.mk x) := by
  intro φAB M₀ A₁
  let e2 := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φAB).app M₀
  let e3 := (tilde.functor (CommRingCat.of B)).mapIso
    (ModuleCat.extendScalarsAlgebraMapIso (S := B) M₀)
  let e4 := (tilde.functor (CommRingCat.of B)).mapIso (tensorKerEquivCotangent A).toModuleIso
  refine ⟨e2 ≪≫ e3 ≪≫ e4, fun x => ?_⟩
  change e4.hom.app ⊤ (e3.hom.app ⊤ (e2.hom.app ⊤
    ((Spec.map φAB).pullbackSections (tilde M₀) ⊤
      (tilde.toOpen (R := CommRingCat.of A.Ring) M₀ ⊤ x)))) = _
  have h2 : e2.hom.app ⊤ ((Spec.map φAB).pullbackSections (tilde M₀) ⊤
      (tilde.toOpen (R := CommRingCat.of A.Ring) M₀ ⊤ x)) =
      tilde.toOpen (R := CommRingCat.of B) ((ModuleCat.extendScalars φAB.hom).obj M₀) ⊤
        (@TensorProduct.tmul (CommRingCat.of A.Ring) _ (CommRingCat.of B) M₀ _ _
          (φAB.hom.toAlgebra.toModule) _ (1 : B) x) := by
    erw [Scheme.Hom.pullbackSections_apply]
    exact TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso_hom_app_unit_toOpen φAB M₀ x
  rw [h2]
  dsimp only [e3, e4, Functor.mapIso_hom]
  erw [tilde_map_app_top_toOpen]
  rw [ModuleCat.extendScalarsAlgebraMapIso_hom_tmul, tilde_map_app_top_toOpen]
  exact congrArg (tilde.toOpen (R := CommRingCat.of B) A₁ ⊤)
    (tensorKerEquivCotangent_one_tmul A x)

private lemma affine_ofIdealTop_pullback_iso_spec
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (A : Algebra.Extension.{u} R B) :
    let f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A.Ring) :=
      Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))
    let I : Ideal (CommRingCat.of A.Ring) := A.ker
    let J : (Spec (CommRingCat.of A.Ring)).IdealSheafData :=
      Scheme.IdealSheafData.ofIdealTop
        (I.map (Scheme.ΓSpecIso (CommRingCat.of A.Ring)).inv.hom)
    let A₁ := ModuleCat.of B A.Cotangent
    ∃ iso3 : (Scheme.Modules.pullback f).obj J.sheaf ≅ tilde A₁,
      ∀ x : I,
        iso3.hom.app ⊤
          (f.pullbackSectionsLE J.sheaf ⊤ ⊤ f.preimage_top.ge
            (Scheme.IdealSheafData.ofIdealTopSectionsMk (R := CommRingCat.of A.Ring) I x)) =
          tilde.toOpen (R := CommRingCat.of B) A₁ ⊤ (Algebra.Extension.Cotangent.mk x) := by
  intro f I J A₁
  let M₀ : ModuleCat.{u} (CommRingCat.of A.Ring) := ModuleCat.of (CommRingCat.of A.Ring) I
  let e1 := (Scheme.Modules.pullback f).mapIso
    (Scheme.IdealSheafData.ofIdealTopSheafIsoTilde (R := CommRingCat.of A.Ring) I)
  obtain ⟨e234, he234⟩ := tilde_pullback_extend_iso_spec A
  refine ⟨e1 ≪≫ e234, fun x => ?_⟩
  change e234.hom.app ⊤ (e1.hom.app ⊤
    (f.pullbackSectionsLE J.sheaf ⊤ ⊤ f.preimage_top.ge
      (Scheme.IdealSheafData.ofIdealTopSectionsMk (R := CommRingCat.of A.Ring) I x))) = _
  have h1 : e1.hom.app ⊤
      (f.pullbackSectionsLE J.sheaf ⊤ ⊤ f.preimage_top.ge
        (Scheme.IdealSheafData.ofIdealTopSectionsMk (R := CommRingCat.of A.Ring) I x)) =
      f.pullbackSections (tilde M₀) ⊤
        (tilde.toOpen (R := CommRingCat.of A.Ring) M₀ ⊤ x) := by
    dsimp only [e1, Functor.mapIso_hom]
    rw [Scheme.Hom.pullbackSectionsLE_naturality, ofIdealTopSheafIsoTilde_hom_app_mk]
    exact Scheme.Hom.pullbackSectionsLE_top f _ _
  rw [h1]
  exact he234 x

private lemma pullback_open_comap_sectionMk
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {P : Scheme.{u}} (K : P.IdealSheafData)
    (A : Algebra.Extension.{u} R B)
    (a : Spec (CommRingCat.of A.Ring) ⟶ P) [IsOpenImmersion a]
    (hcomap : K.comap a = Scheme.IdealSheafData.ofIdealTop
      (A.ker.map (Scheme.ΓSpecIso (CommRingCat.of A.Ring)).inv.hom))
    (x : A.ker)
    (hIx : ((a.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A.Ring)).commRingCatIsoToRingEquiv.symm x.1) ∈
      K.sections (a ''ᵁ ⊤)) :
    let U := a ''ᵁ (⊤ : (Spec (CommRingCat.of A.Ring)).Opens)
    let J := Scheme.IdealSheafData.ofIdealTop
      (A.ker.map (Scheme.ΓSpecIso (CommRingCat.of A.Ring)).inv.hom)
    let htop_a : (⊤ : (Spec (CommRingCat.of A.Ring)).Opens) ≤ a ⁻¹ᵁ U := by simp [U]
    ((asIso (K.pullbackSheafHom a) ≪≫
      eqToIso (congrArg Scheme.IdealSheafData.sheaf hcomap)).hom).app ⊤
        (a.pullbackSectionsLE K.sheaf U ⊤ htop_a (K.sectionMk _ hIx)) =
      Scheme.IdealSheafData.ofIdealTopSectionsMk (R := CommRingCat.of A.Ring) A.ker x := by
  intro U J htop_a
  let sx : Γ(K.sheaf, U) := K.sectionMk _ hIx
  apply J.sheafι_app_injective
  rw [Scheme.IdealSheafData.sheafι_app_ofIdealTopSectionsMk]
  have hcomm : (asIso (K.pullbackSheafHom a) ≪≫
      eqToIso (congrArg Scheme.IdealSheafData.sheaf hcomap)).hom ≫ J.sheafι =
      (Scheme.Modules.pullback a).map K.sheafι ≫ (Scheme.Modules.pullbackObjUnitIso a).hom := by
    have heq : ∀ {J₁ J₂ : (Spec (CommRingCat.of A.Ring)).IdealSheafData} (h : J₁ = J₂),
        (eqToIso (congrArg Scheme.IdealSheafData.sheaf h)).hom ≫ J₂.sheafι = J₁.sheafι := by
      rintro J₁ _ rfl; exact Category.id_comp _
    rw [Iso.trans_hom]
    erw [Category.assoc, heq hcomap, asIso_hom, Scheme.IdealSheafData.pullbackSheafHom_sheafι]
  have hval := congrArg (fun φ : (Scheme.Modules.pullback a).obj K.sheaf ⟶ _ =>
      φ.app ⊤ (a.pullbackSectionsLE K.sheaf U ⊤ htop_a sx)) hcomm
  erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hval
  rw [hval]
  have hnat := PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullback a).map K.sheafι ≫ (Scheme.Modules.pullbackObjUnitIso a).hom).val
    (homOfLE htop_a).op
    (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app K.sheaf).app U sx)
  have hunit : ((Scheme.Modules.pullback a).map K.sheafι ≫
      (Scheme.Modules.pullbackObjUnitIso a).hom).app (a ⁻¹ᵁ U)
        (a.pullbackSections K.sheaf U sx) =
      a.app U (K.sheafι.app U sx) := by
    have h1 := Scheme.IdealSheafData.pullbackSheafHom_app_unit_app K a U sx
    have h2 := congrArg ((K.comap a).sheafι.app (a ⁻¹ᵁ U)) h1
    rw [Scheme.IdealSheafData.sheafι_app_sectionMk] at h2
    have h2' := congrArg (fun φ : (Scheme.Modules.pullback a).obj K.sheaf ⟶ _ =>
        φ.app (a ⁻¹ᵁ U) (a.pullbackSections K.sheaf U sx))
      (Scheme.IdealSheafData.pullbackSheafHom_sheafι K a)
    erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Hom.pullbackSections_apply] at h2'
    rw [Scheme.Hom.pullbackSections_apply]
    exact h2'.symm.trans h2
  rw [Scheme.Hom.pullbackSections_apply] at hunit
  rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
  erw [hnat]
  erw [hunit]
  rw [Scheme.IdealSheafData.sheafι_app_sectionMk]
  change a.appLE U ⊤ htop_a _ = _
  have happ : a.appLE U ⊤ htop_a = (a.appIso ⊤).hom := by
    simp [Scheme.Hom.appIso_hom', U]
  rw [happ]
  exact Iso.inv_hom_id_apply (a.appIso ⊤) ((Scheme.ΓSpecIso (CommRingCat.of A.Ring)).inv x.1)

/-- The affine comparison isomorphism on the conormal sheaf, with its generator formula. -/
@[blueprint "affine_chart_cotangent_conormal_iso_exists"]
theorem HodgeAtoms.affineChartCotangentConormalIsoExists
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {S W P : Scheme.{u}} {i : W ⟶ P} [IsClosedImmersion i]
    (p : P ⟶ S) (aS : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion aS]
    (A : Algebra.Extension.{u} R B)
    (a : Spec (CommRingCat.of A.Ring) ⟶ P) [IsOpenImmersion a]
    (v : Spec (CommRingCat.of B) ⟶ W)
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A.Ring)) ≫ aS)
    (hA : IsPullback v (Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))) i a) :
    let U := a ''ᵁ (⊤ : (Spec (CommRingCat.of A.Ring)).Opens)
    let g := v ≫ i
    let hU : (⊤ : (Spec (CommRingCat.of B)).Opens) ≤ g ⁻¹ᵁ U := by
      dsimp only [g, U]
      rw [hA.w]
      change _ ≤ (Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))) ⁻¹ᵁ
        (a ⁻¹ᵁ (a ''ᵁ ⊤))
      rw [a.preimage_image_eq, Scheme.Hom.preimage_top]
    let eA := (a.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A.Ring)).commRingCatIsoToRingEquiv
    let pull (M : P.Modules) (x : Γ(M, U)) :
        Γ((Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback i).obj M), ⊤) :=
      let y := ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app U x
      let z := ((Scheme.Modules.pullback g).obj M).presheaf.map (homOfLE hU).op y
      ((Scheme.Modules.pullbackComp v i).inv.app M).app ⊤ z
    let A₁ := ModuleCat.of B A.Cotangent
    (hI : ∀ x : A.ker, eA.symm x.1 ∈ i.ker.sections U) →
      ∃ e₁ : (Scheme.Modules.pullback v).obj i.conormal.obj ≅ tilde A₁,
        ∀ x : A.ker,
          e₁.hom.app ⊤ (((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv).app ⊤
            (pull i.ker.sheaf (i.ker.sectionMk (eA.symm x.1) (hI x)))) =
            tilde.toOpen (R := CommRingCat.of B) A₁ ⊤ (Algebra.Extension.Cotangent.mk x) := by
  intro U g hU eA pull A₁ hI
  let f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A.Ring) :=
    Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))
  let J : (Spec (CommRingCat.of A.Ring)).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop
      (A.ker.map (Scheme.ΓSpecIso (CommRingCat.of A.Ring)).inv.hom)
  have hcomap : i.ker.comap a = J := by
    have hkerf : f.ker = J := by
      simpa [f, J, Algebra.Extension.ker] using
        Scheme.Hom.ker_Spec_map (CommRingCat.ofHom (algebraMap A.Ring B))
    rw [← hkerf]
    apply Scheme.IdealSheafData.ext_of_isAffine
    let V : P.affineOpens := ⟨U, (isAffineOpen_top _).image_of_isOpenImmersion a⟩
    have htop : (⊤ : (Spec (CommRingCat.of A.Ring)).Opens) ≤ a ⁻¹ᵁ V.1 := by
      simp [V, U]
    rw [Scheme.IdealSheafData.ideal_comap_of_le i.ker a V ⟨⊤, isAffineOpen_top _⟩ htop]
    have hpb := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion
      i f v a hA.flip ⟨⊤, isAffineOpen_top _⟩
    rw [hpb]
    have happ : a.appLE V.1 ⊤ htop = (a.appIso ⊤).hom := by
      simp [Scheme.Hom.appIso_hom', V, U]
    rw [happ]
    ext r
    simp only [Ideal.mem_comap]
    constructor
    · intro hr
      obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
        (ConcreteCategory.bijective_of_isIso (a.appIso ⊤).hom).2).mp hr
      have hinv : (a.appIso ⊤).inv ((a.appIso ⊤).hom y) = y := by
        exact Iso.hom_inv_id_apply (a.appIso ⊤) y
      rw [hinv]
      exact hy
    · intro hr
      refine (Ideal.mem_map_iff_of_surjective _
        (ConcreteCategory.bijective_of_isIso (a.appIso ⊤).hom).2).mpr
        ⟨(a.appIso ⊤).inv r, hr, Iso.inv_hom_id_apply (a.appIso ⊤) r⟩
  have hcomp_eq : g = f ≫ a := hA.w
  let iso1 : (Scheme.Modules.pullback v).obj i.conormal.obj ≅
      (Scheme.Modules.pullback g).obj i.ker.sheaf :=
    (Scheme.Modules.pullback v).mapIso i.conormalObjIsoPullbackKer ≪≫
      (Scheme.Modules.pullbackComp v i).app i.ker.sheaf
  let iso2 : (Scheme.Modules.pullback g).obj i.ker.sheaf ≅
      (Scheme.Modules.pullback f).obj J.sheaf :=
    (Scheme.Modules.pullbackCongr hcomp_eq).app i.ker.sheaf ≪≫
      ((Scheme.Modules.pullbackComp f a).app i.ker.sheaf).symm ≪≫
      (Scheme.Modules.pullback f).mapIso
        (asIso (i.ker.pullbackSheafHom a) ≪≫
          eqToIso (congrArg Scheme.IdealSheafData.sheaf hcomap))
  obtain ⟨iso3, hstep3⟩ := affine_ofIdealTop_pullback_iso_spec A
  refine ⟨iso1 ≪≫ iso2 ≪≫ iso3, fun x => ?_⟩
  let sx : Γ(i.ker.sheaf, U) := i.ker.sectionMk (eA.symm x.1) (hI x)
  have hstep1 : iso1.hom.app ⊤
      (((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv).app ⊤
        (pull i.ker.sheaf sx)) =
      g.pullbackSectionsLE i.ker.sheaf U ⊤ hU sx := by
    have hcomp1 : ((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv ≫
        iso1.hom) = ((Scheme.Modules.pullbackComp v i).app i.ker.sheaf).hom := by
      dsimp only [iso1, Iso.trans_hom, Functor.mapIso_hom]
      rw [← Category.assoc]
      erw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    have h1 := congrArg (fun φ : (Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) ⟶
        (Scheme.Modules.pullback g).obj i.ker.sheaf => φ.app ⊤ (pull i.ker.sheaf sx)) hcomp1
    change (((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv ≫ iso1.hom).app ⊤
      (pull i.ker.sheaf sx)) = _
    rw [h1]
    have h2 := congrArg (fun φ : (Scheme.Modules.pullback g).obj i.ker.sheaf ⟶
        (Scheme.Modules.pullback g).obj i.ker.sheaf =>
        φ.app ⊤ (g.pullbackSectionsLE i.ker.sheaf U ⊤ hU sx))
      ((Scheme.Modules.pullbackComp v i).app i.ker.sheaf).inv_hom_id
    erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h2
    have hpull : pull i.ker.sheaf sx =
        ((Scheme.Modules.pullbackComp v i).app i.ker.sheaf).inv.app ⊤
          (g.pullbackSectionsLE i.ker.sheaf U ⊤ hU sx) := by
      rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]; rfl
    rw [hpull]
    exact h2
  have htop_a : (⊤ : (Spec (CommRingCat.of A.Ring)).Opens) ≤ a ⁻¹ᵁ U := by
    simp [U]
  have hstep2 : iso2.hom.app ⊤ (g.pullbackSectionsLE i.ker.sheaf U ⊤ hU sx) =
      f.pullbackSectionsLE J.sheaf ⊤ ⊤ f.preimage_top.ge
        (Scheme.IdealSheafData.ofIdealTopSectionsMk (R := CommRingCat.of A.Ring) A.ker x) := by
    dsimp only [iso2, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Hom.pullbackSectionsLE_congr g i.ker.sheaf U ⊤ hU hcomp_eq sx]
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have hcomp_sec := Scheme.Hom.pullbackSectionsLE_comp a i.ker.sheaf U f ⊤ htop_a
      (f.preimage_top.ge) sx
    erw [hcomp_sec]
    rw [Scheme.Hom.pullbackSectionsLE_naturality]
    congr 1
    exact pullback_open_comap_sectionMk i.ker A a hcomap x (hI x)
  change iso3.hom.app ⊤ (iso2.hom.app ⊤ (iso1.hom.app ⊤ _)) = _
  rw [hstep1, hstep2, hstep3 x]

end
