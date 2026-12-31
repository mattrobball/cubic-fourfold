module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal_public.section_zero_scheme_ideal

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

public section

private lemma pullback_zero_test (X Y : Scheme) (L : X.Modules) (f : Y ⟶ X)
    (s : Γ(L, ⊤))
    (h : ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app ⊤ s = 0)
    (N : Y.Modules) (β : L ⟶ (Scheme.Modules.pushforward f).obj N) :
    β.app ⊤ s = 0 := by
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  have he : β = a.unit.app L ≫ (Scheme.Modules.pushforward f).map
      ((a.homEquiv L N).symm β) := by
    exact (a.homEquiv_unit L N ((a.homEquiv L N).symm β)).symm.trans
      (Equiv.apply_symm_apply _ β) |>.symm
  rw [he]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  change (((Scheme.Modules.pushforward f).map ((a.homEquiv L N).symm β)).app ⊤)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app ⊤ s) = 0
  rw [h, map_zero]

set_option backward.isDefEq.respectTransparency false in
private lemma frame_pullback_zero (X Y : Scheme) (L : X.Modules) (f : Y ⟶ X)
    (s : Γ(L, ⊤))
    (h : ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app ⊤ s = 0)
    (W : X.Opens)
    (frame : (Scheme.Modules.restrictFunctor W.ι).obj L ≅
      SheafOfModules.unit W.toScheme.ringCatSheaf) :
    (f ∣_ W).app ⊤
      (frame.hom.app ⊤
        (L.presheaf.map (homOfLE (show W.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op s)) = 0 := by
  let j := (f ⁻¹ᵁ W).ι
  let g := f ∣_ W
  let N : (f ⁻¹ᵁ W).toScheme.Modules :=
    SheafOfModules.unit (f ⁻¹ᵁ W).toScheme.ringCatSheaf
  let α : (Scheme.Modules.restrictFunctor W.ι).obj L ⟶
      (Scheme.Modules.pushforward g).obj N :=
    frame.hom ≫ SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom
  let β : L ⟶ (Scheme.Modules.pushforward W.ι).obj
      ((Scheme.Modules.pushforward g).obj N) :=
    (Scheme.Modules.restrictAdjunction W.ι).homEquiv _ _ α
  let e : (Scheme.Modules.pushforward g ⋙ Scheme.Modules.pushforward W.ι) ≅
      (Scheme.Modules.pushforward j ⋙ Scheme.Modules.pushforward f) :=
    Scheme.Modules.pushforwardComp g W.ι ≪≫
      Scheme.Modules.pushforwardCongr (morphismRestrict_ι f W) ≪≫
      (Scheme.Modules.pushforwardComp j f).symm
  have hz := pullback_zero_test X Y L f s h
    ((Scheme.Modules.pushforward j).obj N) (β ≫ e.hom.app N)
  have hb : β.app ⊤ s = 0 := by
    have hid : (e.hom.app N).app ⊤ ≫ (e.inv.app N).app ⊤ = 𝟙 _ :=
      congrArg (fun u => u.app ⊤) (e.hom_inv_id_app N)
    calc
      β.app ⊤ s = (e.inv.app N).app ⊤ ((e.hom.app N).app ⊤ (β.app ⊤ s)) :=
        (ConcreteCategory.congr_hom hid (β.app ⊤ s)).symm
      _ = 0 := by
        change (e.inv.app N).app ⊤ ((β ≫ e.hom.app N).app ⊤ s) = 0
        exact (congrArg (fun t => (e.inv.app N).app ⊤ t) hz).trans (map_zero _)
  change (α.app (W.ι ⁻¹ᵁ ⊤))
    (L.presheaf.map (homOfLE (W.ι.image_preimage_le ⊤)).op s) = 0 at hb
  change (g.app (W.ι ⁻¹ᵁ ⊤))
    (frame.hom.app (W.ι ⁻¹ᵁ ⊤)
      (L.presheaf.map (homOfLE (W.ι.image_preimage_le ⊤)).op s)) = 0 at hb
  simpa only [Scheme.Hom.preimage_top, g] using hb

private lemma frame_equiv (X : Scheme) (L : X.Modules) (W : X.Opens)
    (frame : (Scheme.Modules.restrictFunctor W.ι).obj L ≅
      SheafOfModules.unit W.toScheme.ringCatSheaf) (V : W.toScheme.Opens) :
    ∃ e : Γ(L, W.ι ''ᵁ V) ≃ₗ[Γ(X, W.ι ''ᵁ V)] Γ(X, W.ι ''ᵁ V),
      ∀ t, e t = (W.ι.appIso V).inv
        (frame.hom.app V ((L.restrictAppIso W.ι V).inv t)) := by
  classical
  let U : X.Opens := W.ι ''ᵁ V
  let R := Γ(X, U)
  let M := Γ(L, U)
  let coeff : M → R := fun x =>
    (W.ι.appIso V).inv
      (frame.hom.app V ((L.restrictAppIso W.ι V).inv x))
  let invCoeff : R → M := fun y =>
    (L.restrictAppIso W.ι V).hom
      (frame.inv.app V ((W.ι.appIso V).hom y))
  have hframe₁ : frame.inv.app V ≫ frame.hom.app V = 𝟙 _ := by
    exact congrArg (fun f => f.app V) frame.inv_hom_id
  have hframe₂ : frame.hom.app V ≫ frame.inv.app V = 𝟙 _ := by
    exact congrArg (fun f => f.app V) frame.hom_inv_id
  have hleft : ∀ x : M, invCoeff (coeff x) = x := by
    intro x
    dsimp only [coeff, invCoeff]
    erw [Iso.inv_hom_id_apply (W.ι.appIso V)]
    change (L.restrictAppIso W.ι V).hom
      ((frame.inv.app V) ((frame.hom.app V)
        ((L.restrictAppIso W.ι V).inv x))) = x
    change (L.restrictAppIso W.ι V).hom
      ((frame.hom.app V ≫ frame.inv.app V)
        ((L.restrictAppIso W.ι V).inv x)) = x
    rw [hframe₂]
    change (L.restrictAppIso W.ι V).hom
      ((L.restrictAppIso W.ι V).inv x) = x
    exact Iso.inv_hom_id_apply _ x
  have hright : ∀ y : R, coeff (invCoeff y) = y := by
    intro y
    dsimp only [coeff, invCoeff]
    erw [Iso.inv_hom_id_apply]
    change (W.ι.appIso V).inv
      ((frame.hom.app V) ((frame.inv.app V)
        ((W.ι.appIso V).hom y))) = y
    change (W.ι.appIso V).inv
      ((frame.inv.app V ≫ frame.hom.app V)
        ((W.ι.appIso V).hom y)) = y
    rw [hframe₁]
    change (W.ι.appIso V).inv ((W.ι.appIso V).hom y) = y
    exact Iso.hom_inv_id_apply _ y
  let coeffLinear : M →ₗ[R] R := {
    toFun := coeff
    map_add' := by
      intro x y
      dsimp only [coeff]
      rw [map_add, map_add]
      exact (W.ι.appIso V).inv.hom.map_add _ _
    map_smul' := by
      intro r x
      dsimp only [coeff]
      rw [Scheme.Modules.smul_restrictAppIso_inv_apply]
      erw [Scheme.Modules.Hom.app_smul]
      change (W.ι.appIso V).inv.hom
        ((W.ι.appIso V).hom.hom r * _) = r * _
      erw [map_mul]
      erw [Iso.hom_inv_id_apply]
  }
  let frameEquiv : M ≃ₗ[R] R :=
    LinearEquiv.ofBijective coeffLinear ⟨by
      intro x y hxy
      have h := congrArg invCoeff hxy
      change invCoeff (coeff x) = invCoeff (coeff y) at h
      simpa only [hleft] using h,
      by
        intro y
        exact ⟨invCoeff y, hright y⟩⟩
  exact ⟨frameEquiv, fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
private lemma frame_coefficient_zero (X Y : Scheme) (L : X.Modules) (f : Y ⟶ X)
    (s : Γ(L, ⊤))
    (h : ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app ⊤ s = 0)
    (W : X.Opens)
    (frame : (Scheme.Modules.restrictFunctor W.ι).obj L ≅
      SheafOfModules.unit W.toScheme.ringCatSheaf)
    (e : Γ(L, W.ι ''ᵁ ⊤) ≃ₗ[Γ(X, W.ι ''ᵁ ⊤)] Γ(X, W.ι ''ᵁ ⊤))
    (he : ∀ t, e t = (W.ι.appIso ⊤).inv
      (frame.hom.app ⊤ ((L.restrictAppIso W.ι ⊤).inv t))) :
    f.app (W.ι ''ᵁ ⊤)
      (e (L.presheaf.map (homOfLE (show W.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op s)) = 0 := by
  have hz := frame_pullback_zero X Y L f s h W frame
  rw [morphismRestrict_app] at hz
  have hi : Function.Injective
      (Y.presheaf.map (eqToHom (image_morphismRestrict_preimage f W ⊤)).op) :=
    (ConcreteCategory.bijective_of_isIso _).1
  rw [he, Scheme.Opens.ι_appIso]
  change f.app (W.ι ''ᵁ ⊤)
    (frame.hom.app ⊤
      (L.presheaf.map (homOfLE (show W.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op s)) = 0
  apply hi
  exact hz.trans (map_zero _).symm

private lemma restrict_frame (X : Scheme) (L : X.Modules) (W V : X.Opens)
    (hVW : V ≤ W)
    (frame : (Scheme.Modules.restrictFunctor W.ι).obj L ≅
      SheafOfModules.unit W.toScheme.ringCatSheaf) :
    Nonempty ((Scheme.Modules.restrictFunctor V.ι).obj L ≅
      SheafOfModules.unit V.toScheme.ringCatSheaf) := by
  let g := X.homOfLE hVW
  exact ⟨((Scheme.Modules.restrictFunctorCongr (Scheme.homOfLE_ι X hVW).symm).app L) ≪≫
    ((Scheme.Modules.restrictFunctorComp g W.ι).app L) ≪≫
    ((Scheme.Modules.restrictFunctor g).mapIso frame) ≪≫
    Scheme.Modules.restrictUnitIso g⟩

set_option backward.isDefEq.respectTransparency false in
private lemma trivializing_ideal_zero (X Y : Scheme) (L : X.Modules) (f : Y ⟶ X)
    (s : Γ(L, ⊤))
    (h : ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app ⊤ s = 0)
    (I : X.IdealSheafData)
    (hI : ∀ U : X.affineOpens,
      I.ideal U = Ideal.span (Set.range fun φ : Module.Dual Γ(X, U) Γ(L, U) =>
        φ (L.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op s)))
    (W : X.affineOpens)
    (frame : (Scheme.Modules.restrictFunctor W.1.ι).obj L ≅
      SheafOfModules.unit W.1.toScheme.ringCatSheaf) :
    I.ideal W ≤ RingHom.ker (f.app W).hom := by
  let A : X.affineOpens := ⟨W.1.ι ''ᵁ ⊤, by simpa only [Scheme.Opens.ι_image_top] using W.2⟩
  have hA : I.ideal A ≤ RingHom.ker (f.app A).hom := by
    obtain ⟨e, he⟩ := frame_equiv X L W.1 frame ⊤
    have hz := frame_coefficient_zero X Y L f s h W.1 frame e he
    rw [hI A]
    apply Ideal.span_le.mpr
    rintro _ ⟨ψ, rfl⟩
    let t := L.presheaf.map (homOfLE (show A.1 ≤ ⊤ from le_top)).op s
    have ht : t = e t • e.symm 1 := by
      apply e.injective
      rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
    change (f.app A).hom (ψ t) = 0
    rw [ht, ψ.map_smul, smul_eq_mul, map_mul]
    change f.app A (e t) * _ = 0
    rw [hz, zero_mul]
  have hAW : A = W := Subtype.ext (Scheme.Opens.ι_image_top W.1)
  exact hAW ▸ hA

private lemma ideal_kernel_of_pullback_zero (X Y : Scheme) (L : X.Modules)
    (hInv : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.1.ι).obj L ≅
        SheafOfModules.unit U.1.toScheme.ringCatSheaf))
    (f : Y ⟶ X) (s : Γ(L, ⊤))
    (h : ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app ⊤ s = 0)
    (I : X.IdealSheafData)
    (hI : ∀ U : X.affineOpens,
      I.ideal U = Ideal.span (Set.range fun φ : Module.Dual Γ(X, U) Γ(L, U) =>
        φ (L.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op s))) :
    I ≤ f.ker := by
  change I ≤ Scheme.IdealSheafData.ofIdeals _
  apply Scheme.IdealSheafData.le_ofIdeals_iff.mpr
  intro U r hr
  apply RingHom.mem_ker.mpr
  apply Y.IsSheaf.section_ext
  intro y hy
  obtain ⟨W, hyW, ⟨frame⟩⟩ := hInv (f y)
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show f y ∈ U.1 ⊓ W.1 from ⟨hy, hyW⟩) (U.1 ⊓ W.1).2
  have hVU' : V ≤ U.1 := fun x hx => (hVU hx).1
  have hVW : V ≤ W.1 := fun x hx => (hVU hx).2
  obtain ⟨frameV⟩ := restrict_frame X L W.1 V hVW frame
  have hrV : X.presheaf.map (homOfLE hVU').op r ∈ I.ideal ⟨V, hV⟩ :=
    I.ideal_le_comap_ideal hVU' hr
  have hz := trivializing_ideal_zero X Y L f s h I hI ⟨V, hV⟩ frameV hrV
  refine ⟨f ⁻¹ᵁ V, f.preimage_mono hVU', hyV, ?_⟩
  rw [map_zero]
  have hn := ConcreteCategory.congr_hom (f.naturality (homOfLE hVU').op) r
  exact hn.symm.trans (RingHom.mem_ker.mp hz)

private lemma pullback_zero_of_dual_zero (X Y : Scheme) (L : X.Modules)
    (hInv : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.1.ι).obj L ≅
        SheafOfModules.unit U.1.toScheme.ringCatSheaf))
    (f : Y ⟶ X) (s : Γ(L, ⊤))
    (h : ∀ U : X.affineOpens, ∀ φ : Module.Dual Γ(X, U) Γ(L, U),
      (f.app U).hom
        (φ (L.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op s)) = 0) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app ⊤ s = 0 := by
  let P : Y.Modules := (Scheme.Modules.pullback f).obj L
  let α : L ⟶ (Scheme.Modules.pushforward f).obj P :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L
  change α.app ⊤ s = 0
  apply ((Scheme.Modules.pushforward f).obj P).isSheaf.section_ext
  intro x _
  obtain ⟨W, hxW, ⟨frame⟩⟩ := hInv x
  let A : X.affineOpens := ⟨W.1.ι ''ᵁ ⊤,
    by simpa only [Scheme.Opens.ι_image_top] using W.2⟩
  obtain ⟨e, _⟩ := frame_equiv X L W.1 frame ⊤
  let t := L.presheaf.map (homOfLE (show A.1 ≤ ⊤ from le_top)).op s
  have ht : t = e t • e.symm 1 := by
    apply e.injective
    rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
  have hz := h A e.toLinearMap
  have hα : α.app A.1 t = 0 := by
    rw [ht, Scheme.Modules.Hom.app_smul]
    let v : Γ(P, f ⁻¹ᵁ A.1) := α.app A.1 (e.symm 1)
    change (f.app A).hom (e t) • v = 0
    exact (congrArg (fun r : Γ(Y, f ⁻¹ᵁ A.1) => r • v) hz).trans (zero_smul _ _)
  refine ⟨A.1, le_top, ?_, ?_⟩
  · simpa only [A, Scheme.Opens.ι_image_top] using hxW
  · rw [map_zero]
    have hn := ConcreteCategory.congr_hom
      (α.mapPresheaf.naturality (homOfLE (show A.1 ≤ ⊤ from le_top)).op) s
    exact hn.symm.trans hα


/-- On an invertible module, the vanishing of the canonical pullback of a section
is equivalent to containment of its zero-scheme ideal in the kernel of the map. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.pullback_section_ideal_kernel"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.pullback_section_ideal_kernel»
    (X : Scheme) (L : X.Modules)
    (hInv : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.1.ι).obj L ≅
        SheafOfModules.unit U.1.toScheme.ringCatSheaf))
    (s : Γ(L, ⊤)) (Y : Scheme) (f : Y ⟶ X) (I : X.IdealSheafData)
    (hI : ∀ U : X.affineOpens,
      I.ideal U = Ideal.span (Set.range fun φ : Module.Dual Γ(X, U) Γ(L, U) =>
        φ (L.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op s))) :
    (show Γ((Scheme.Modules.pullback f).obj L, ⊤) from
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app ⊤ s) = 0 ↔
      I ≤ f.ker := by
  have hkernel : I ≤ f.ker ↔ ∀ U : X.affineOpens,
      ∀ φ : Module.Dual Γ(X, U) Γ(L, U),
        (f.app U).hom
          (φ (L.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op s)) = 0 := by
    change I ≤ Scheme.IdealSheafData.ofIdeals
      (fun U : X.affineOpens => RingHom.ker (f.app U).hom) ↔ _
    rw [Scheme.IdealSheafData.le_ofIdeals_iff]
    constructor
    · intro h U φ
      apply RingHom.mem_ker.mp
      apply h U
      rw [hI U]
      exact Ideal.subset_span (Set.mem_range_self φ)
    · intro h U
      rw [hI U]
      apply Ideal.span_le.mpr
      rintro _ ⟨φ, rfl⟩
      exact RingHom.mem_ker.mpr (h U φ)
  rw [hkernel]
  constructor
  · intro h
    exact hkernel.mp (ideal_kernel_of_pullback_zero X Y L hInv f s h I hI)
  · exact pullback_zero_of_dual_zero X Y L hInv f s

/-- For an invertible module and a global section, the pullback section vanishes
along an arbitrary scheme morphism exactly when that morphism factors through the
zero scheme. The zero scheme and its canonical closed immersion are represented by
the exact ideal sheaf supplied by the existing `section_zero_scheme_ideal` theorem. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback»
    (X : Scheme) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (hInv : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.1.ι).obj L.obj ≅
        SheafOfModules.unit U.1.toScheme.ringCatSheaf))
    (s : Γ(L.obj, ⊤)) (Y : Scheme) (f : Y ⟶ X) :
    (show Γ((Scheme.Modules.pullback f).obj L.obj, ⊤) from
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L.obj).app ⊤ s) = 0 ↔
      ∃ g,
        g ≫
          eqToHom ((Classical.choose_spec
            («ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal»
              X L s)).2.2.1 hInv).symm ≫
          (Classical.choose
            («ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal»
              X L s)).subschemeι = f := by
  let certificate :=
    «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal»
      X L s
  let I : X.IdealSheafData := Classical.choose certificate
  have hspec := Classical.choose_spec certificate
  have hI : ∀ U : X.affineOpens,
      I.ideal U = Ideal.span (Set.range fun φ : Module.Dual Γ(X, U) Γ(L.obj, U) =>
        φ (L.obj.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op s)) := hspec.2.1
  have hsub : I.subscheme =
      «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.zero_scheme_definition»
        X L.obj hInv s := hspec.2.2.1 hInv
  have hsection :=
    «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.pullback_section_ideal_kernel»
      X L.obj hInv s Y f I hI
  have hfactor : I ≤ f.ker ↔
      ∃ g, g ≫ eqToHom hsub.symm ≫ I.subschemeι = f := by
    constructor
    · intro hIker
      have hker : I.subschemeι.ker ≤ f.ker := by
        rw [I.ker_subschemeι]
        exact hIker
      let lift := IsClosedImmersion.lift I.subschemeι f hker
      refine ⟨lift ≫ eqToHom hsub, ?_⟩
      calc
        (lift ≫ eqToHom hsub) ≫ eqToHom hsub.symm ≫ I.subschemeι =
            lift ≫ I.subschemeι := by simp [Category.assoc]
        _ = f := IsClosedImmersion.lift_fac I.subschemeι f hker
    · rintro ⟨g, hg⟩
      calc
        I = I.subschemeι.ker := I.ker_subschemeι.symm
        _ ≤ (eqToHom hsub.symm ≫ I.subschemeι).ker :=
          (eqToHom hsub.symm).le_ker_comp I.subschemeι
        _ ≤ f.ker := by
          rw [← hg]
          exact g.le_ker_comp (eqToHom hsub.symm ≫ I.subschemeι)
  exact hsection.trans hfactor

end
