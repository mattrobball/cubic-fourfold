module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.ample_section_basis_criterion
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections
import all TauCeti.AlgebraicGeometry.LineBundle.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace TauCeti

universe u

/-- Every ample invertible sheaf on a scheme satisfies the affine distinguished-open basis
criterion `HodgeAtoms.HasAffineSectionBasis` (Stacks Project, Tag 01Q3, implication (1) => (4)).
Verbatim statement and proof implication for Tag 01Q3 (with Definition Tag 01PS) are vendored
plain-text at `stacks_excerpt_01Q3.txt` beside this file. -/
@[blueprint "ample_has_affine_section_basis"]
theorem HodgeAtoms.isAmple_hasAffineSectionBasis
    (X : Scheme.{u}) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (hL : (TauCeti.AlgebraicGeometry.LineBundleClass.mk L).IsAmple) :
    HodgeAtoms.HasAffineSectionBasis X L := by
  have : CompactSpace X := hL.compactSpace
  have : QuasiSeparatedSpace X := hL.quasiSeparatedSpace
  intro W x hxW
  obtain ⟨n, hn, M, hM, s, hxMs, hMs_aff⟩ := hL.exists_isAffineOpen_nonvanishingLocus x
  obtain ⟨f, hfW, hxf⟩ := hMs_aff.exists_basicOpen_le ⟨x, hxW⟩ hxMs
  let F : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have : F.IsQuasicoherent := inferInstance
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M.obj := M.property
  obtain ⟨m, t', ht'⟩ := Scheme.Modules.exists_map_eq_tmulRight_tensorPowSection
    (F := F) (L := M.obj) (U := ⊤) isCompact_univ isQuasiSeparated_univ s
    (show Γ(F, M.obj.nonvanishingLocus s) from f)
  -- Show `F ⊗ tensorPow M.obj m` and `(F ⊗ tensorPow M.obj m) ⊗ M.obj` are invertible.
  have hpow_inv : ∀ k : ℕ,
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (TauCeti.tensorPow M.obj k) := by
    intro k
    induction k with
    | zero => exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_unit
    | succ k ih =>
      exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_tensor M.property ih
  have hF_inv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X F :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_unit
  have hFm_inv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
      (F ⊗ TauCeti.tensorPow M.obj m) :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_tensor hF_inv (hpow_inv m)
  have hK_inv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
      ((F ⊗ TauCeti.tensorPow M.obj m) ⊗ M.obj) :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_tensor hFm_inv M.property
  let K : TauCeti.AlgebraicGeometry.InvertibleSheaf X :=
    ⟨(F ⊗ TauCeti.tensorPow M.obj m) ⊗ M.obj, hK_inv⟩
  let u : Γ(K.obj, ⊤) := Scheme.Modules.tmulRight (F ⊗ TauCeti.tensorPow M.obj m) s t'
  have hpow_mk : ∀ k : ℕ,
      TauCeti.AlgebraicGeometry.LineBundleClass.mk
        (⟨TauCeti.tensorPow M.obj k, hpow_inv k⟩ : TauCeti.AlgebraicGeometry.InvertibleSheaf X) =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk M ^ k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      exact TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorUnit X
    | succ k ih =>
      have hten : TauCeti.AlgebraicGeometry.LineBundleClass.mk
          (⟨M.obj ⊗ TauCeti.tensorPow M.obj k,
            (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_tensor
              M.property (hpow_inv k)⟩ : TauCeti.AlgebraicGeometry.InvertibleSheaf X) =
          TauCeti.AlgebraicGeometry.LineBundleClass.mk M *
            TauCeti.AlgebraicGeometry.LineBundleClass.mk
              (⟨TauCeti.tensorPow M.obj k, hpow_inv k⟩ :
                TauCeti.AlgebraicGeometry.InvertibleSheaf X) :=
        TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorObj M
          ⟨TauCeti.tensorPow M.obj k, hpow_inv k⟩
      rw [hten, ih, pow_succ']
  have hK_mk : TauCeti.AlgebraicGeometry.LineBundleClass.mk K =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk L ^ (n * (m + 1)) := by
    let Fm : TauCeti.AlgebraicGeometry.InvertibleSheaf X :=
      ⟨F ⊗ TauCeti.tensorPow M.obj m, hFm_inv⟩
    let Mpow : TauCeti.AlgebraicGeometry.InvertibleSheaf X :=
      ⟨TauCeti.tensorPow M.obj m, hpow_inv m⟩
    have h1 : TauCeti.AlgebraicGeometry.LineBundleClass.mk K =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk Fm *
          TauCeti.AlgebraicGeometry.LineBundleClass.mk M :=
      TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorObj Fm M
    have h2 : TauCeti.AlgebraicGeometry.LineBundleClass.mk Fm =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk (𝟙_ (TauCeti.AlgebraicGeometry.InvertibleSheaf X)) *
          TauCeti.AlgebraicGeometry.LineBundleClass.mk Mpow :=
      TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorObj
        (𝟙_ (TauCeti.AlgebraicGeometry.InvertibleSheaf X)) Mpow
    rw [h1, h2, TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorUnit, one_mul, hpow_mk m,
      ← pow_succ, hM, ← pow_mul]
  -- Next identify `K.obj.nonvanishingLocus u = X.basicOpen f`.
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X K.obj := K.property
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
      (F ⊗ TauCeti.tensorPow M.obj m) := hFm_inv
  have hle_Ms : K.obj.nonvanishingLocus u ≤ M.obj.nonvanishingLocus s := by
    intro y hy
    obtain ⟨V₁, e₁, hyV₁⟩ := Scheme.Modules.exists_mem_trivialization
      (F ⊗ TauCeti.tensorPow M.obj m) y
    obtain ⟨V₂, e₂, hyV₂⟩ := Scheme.Modules.exists_mem_trivialization M.obj y
    let V : X.Opens := V₁ ⊓ V₂
    have hyV : y ∈ V := ⟨hyV₁, hyV₂⟩
    let i₁ : V ⟶ V₁ := homOfLE inf_le_left
    let i₂ : V ⟶ V₂ := homOfLE inf_le_right
    let iTop : V ⟶ ⊤ := homOfLE le_top
    have ht'_eq := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
      (F ⊗ TauCeti.tensorPow M.obj m) e₁ i₁
      ((F ⊗ TauCeti.tensorPow M.obj m).presheaf.map iTop.op t')
    have hs_eq := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
      M.obj e₂ i₂ (M.obj.presheaf.map iTop.op s)
    let r₁ := Scheme.Modules.trivializationCoordinate (F ⊗ TauCeti.tensorPow M.obj m) e₁ i₁
      ((F ⊗ TauCeti.tensorPow M.obj m).presheaf.map iTop.op t')
    let r₂ := Scheme.Modules.trivializationCoordinate M.obj e₂ i₂ (M.obj.presheaf.map iTop.op s)
    let g₁ := (F ⊗ TauCeti.tensorPow M.obj m).presheaf.map i₁.op
      (Scheme.Modules.trivializationGenerator _ e₁)
    let g₂ := M.obj.presheaf.map i₂.op (Scheme.Modules.trivializationGenerator M.obj e₂)
    have huV : K.obj.presheaf.map iTop.op u =
        (r₁ * r₂) • Scheme.Modules.tmulRight (F ⊗ TauCeti.tensorPow M.obj m) g₂ g₁ := by
      rw [Scheme.Modules.map_tmulRight, ht'_eq, hs_eq, Scheme.Modules.tmulRight_smul,
        LinearMap.map_smul, smul_smul, mul_comm]
    have hyuV : y ∈ K.obj.nonvanishingLocus (K.obj.presheaf.map iTop.op u) := by
      rw [Scheme.Modules.nonvanishingLocus_map]
      exact ⟨hyV, hy⟩
    rw [huV, Scheme.Modules.nonvanishingLocus_smul] at hyuV
    have hunit : IsUnit (X.presheaf.germ V y hyV (r₁ * r₂)) :=
      (X.mem_basicOpen (r₁ * r₂) y hyV).mp hyuV.1
    rw [map_mul] at hunit
    have hunit₂ : IsUnit (X.presheaf.germ V y hyV r₂) := isUnit_of_mul_isUnit_right hunit
    have hyr₂ : y ∈ X.basicOpen r₂ := (X.mem_basicOpen r₂ y hyV).mpr hunit₂
    have hysV : y ∈ M.obj.nonvanishingLocus (M.obj.presheaf.map iTop.op s) := by
      rw [Scheme.Modules.nonvanishingLocus_eq_basicOpen e₂ i₂]
      exact hyr₂
    rw [Scheme.Modules.nonvanishingLocus_map] at hysV
    exact hysV.2
  have hU_eq : K.obj.nonvanishingLocus u = X.basicOpen f := by
    let j : M.obj.nonvanishingLocus s ⟶ ⊤ := homOfLE le_top
    let s' : Γ(M.obj, M.obj.nonvanishingLocus s) := M.obj.presheaf.map j.op s
    let oneF : Γ(F, M.obj.nonvanishingLocus s) := (1 : Γ(X, M.obj.nonvanishingLocus s))
    let e₀ : Γ(K.obj, M.obj.nonvanishingLocus s) :=
      Scheme.Modules.tmulRight (F ⊗ TauCeti.tensorPow M.obj m) s'
        (Scheme.Modules.tmulRight F (Scheme.Modules.tensorPowSection s' m) oneF)
    have hs'_le : M.obj.nonvanishingLocus s ≤ M.obj.nonvanishingLocus s' := by
      rw [Scheme.Modules.nonvanishingLocus_map]
      exact le_inf le_rfl le_rfl
    have he₀_le : M.obj.nonvanishingLocus s ≤ K.obj.nonvanishingLocus e₀ := by
      rw [Scheme.Modules.le_nonvanishingLocus_iff e₀ (𝟙 _)]
      intro W' k
      have hfun : (fun r : Γ(X, W') ↦ r • K.obj.presheaf.map (k ≫ 𝟙 _).op e₀) =
          Scheme.Modules.tmulRight (F ⊗ TauCeti.tensorPow M.obj m) (M.obj.presheaf.map k.op s') ∘
            Scheme.Modules.tmulRight F
              (Scheme.Modules.tensorPowSection (M.obj.presheaf.map k.op s') m) := by
        funext r
        rw [Category.comp_id]
        dsimp only [K, e₀, Function.comp_apply]
        rw [Scheme.Modules.map_tmulRight, Scheme.Modules.map_tmulRight_tensorPowSection,
          ← LinearMap.map_smul, ← LinearMap.map_smul]
        congr 2
        exact (congrArg (r • ·) (map_one (X.presheaf.map k.op).hom)).trans (mul_one r)
      rw [hfun]
      have hks' : W' ≤ M.obj.nonvanishingLocus (M.obj.presheaf.map k.op s') := by
        rw [Scheme.Modules.nonvanishingLocus_map]
        exact le_inf le_rfl (k.le.trans hs'_le)
      have hb₁ : Function.Bijective
          (Scheme.Modules.tmulRight (F ⊗ TauCeti.tensorPow M.obj m) (M.obj.presheaf.map k.op s')) :=
        Scheme.Modules.bijective_tmulRight (F ⊗ TauCeti.tensorPow M.obj m) _
          ((Scheme.Modules.le_nonvanishingLocus_iff _ (𝟙 W')).mp hks')
      have hb₂ : Function.Bijective
          (Scheme.Modules.tmulRight F
            (Scheme.Modules.tensorPowSection (M.obj.presheaf.map k.op s') m)) :=
        Scheme.Modules.bijective_tmulRight_tensorPowSection_of_le_nonvanishingLocus F _ hks' m
      exact hb₁.comp hb₂
    have hu_res : K.obj.presheaf.map j.op u = f • e₀ := by
      dsimp only [K, u, e₀]
      rw [Scheme.Modules.map_tmulRight]
      have ht'_j : (F ⊗ TauCeti.tensorPow M.obj m).presheaf.map j.op t' =
          Scheme.Modules.tmulRight F (Scheme.Modules.tensorPowSection s' m)
            (show Γ(F, M.obj.nonvanishingLocus s) from f) := ht'
      rw [ht'_j, ← LinearMap.map_smul, ← LinearMap.map_smul]
      congr 2
      exact (mul_one f).symm
    have hinf : M.obj.nonvanishingLocus s ⊓ K.obj.nonvanishingLocus u = X.basicOpen f := by
      rw [← Scheme.Modules.nonvanishingLocus_map j, hu_res,
        Scheme.Modules.nonvanishingLocus_smul,
        inf_eq_left.mpr ((X.basicOpen_le f).trans he₀_le)]
    rw [← inf_eq_right.mpr hle_Ms, hinf]
  refine ⟨n * (m + 1), K, u, K.obj.nonvanishingLocus u,
    Nat.mul_pos hn (Nat.succ_pos m), hK_mk, hU_eq ▸ hMs_aff.basicOpen f,
    hU_eq ▸ hxf, hU_eq ▸ hfW, ?_⟩
  intro y
  constructor
  · intro hy
    let V : X.Opens := K.obj.nonvanishingLocus u
    refine ⟨V, hy, ?_⟩
    have hVu : V ≤ K.obj.nonvanishingLocus u := le_rfl
    let sV : Γ(K.obj, V) := K.obj.presheaf.map V.leTop.op u
    have hbij : ∀ (W' : X.Opens) (k : W' ⟶ V),
        Function.Bijective fun r : Γ(X, W') ↦ r • K.obj.presheaf.map (k ≫ V.leTop).op u :=
      (Scheme.Modules.le_nonvanishingLocus_iff u V.leTop).mp hVu
    let φ : SheafOfModules.unit (X.ringCatSheaf.over V) ⟶ K.obj.over V :=
      (K.obj.over V).unitHomEquiv.symm ((SheafOfModules.overSectionsEquiv K.obj V).symm sV)
    have hφ_iso : IsIso φ :=
      TauCeti.SheafOfModules.isIso_unitHomEquiv_symm _ fun W' ↦ by
        induction W' using Opposite.rec with | op W' => ?_
        erw [SheafOfModules.overSectionsEquiv_symm_apply_eval]
        have h' := hbij W'.left W'.hom
        simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at h'
        exact h'
    let e : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ K.obj.over V :=
      TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over V) ≪≫ asIso φ
    refine ⟨e, ?_⟩
    apply (Scheme.Modules.trivializationCoordinate K.obj e (𝟙 V)).injective
    rw [Scheme.Modules.trivializationCoordinate_trivializationGenerator,
      Scheme.Modules.trivializationCoordinate_apply]
    have hcoord_hom : Scheme.Modules.trivializationCoordinateIso K.obj e = (asIso φ).symm := by
      ext1
      simp only [Scheme.Modules.trivializationCoordinateIso, e, Iso.trans_hom, Iso.symm_hom,
        Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hcoord_hom]
    have hφ1 : φ.val.app (op (Over.mk (𝟙 V))) (1 : Γ(X, V)) = sV := by
      dsimp only [φ]
      erw [TauCeti.SheafOfModules.unitHomEquiv_symm_val_app,
        SheafOfModules.overSectionsEquiv_symm_apply_eval]
      have hmap : K.obj.val.map (Over.mk (𝟙 V)).hom.op sV = sV := by
        change K.obj.presheaf.map (𝟙 V).op sV = sV
        rw [op_id, K.obj.presheaf.map_id, ConcreteCategory.id_apply]
      rw [hmap]
      exact one_smul Γ(X, V) sV
    have hinv_hom : ((asIso φ).symm.hom.val.app (op (Over.mk (𝟙 V))))
        (φ.val.app (op (Over.mk (𝟙 V))) (1 : Γ(X, V))) = (1 : Γ(X, V)) := by
      have h := congrArg (fun f ↦ f.val.app (op (Over.mk (𝟙 V))) (1 : Γ(X, V))) (asIso φ).hom_inv_id
      exact h
    exact (congrArg _ hφ1.symm).trans hinv_hom
  · rintro ⟨V, hyV, e, he⟩
    have hV : V ⊓ K.obj.nonvanishingLocus u = V := by
      rw [← Scheme.Modules.nonvanishingLocus_map V.leTop, he,
        Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact (hV.ge hyV).2

end
