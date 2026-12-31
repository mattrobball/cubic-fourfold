module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.chart_trivialization.pullback_twist_trivialization
public import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
public import HodgeAtoms.Nodes.def.ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules Opposite

universe u v

namespace HodgeAtoms

/-- The iterated sheaf tensor power is isomorphic to the library's right-nested tensor power. -/
theorem nonempty_nFoldSheafTensorPower_iso_tensorPow
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (H : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)) (n : ℕ) :
    Nonempty ((TauCeti.SheafOfModules.nFoldSheafTensorPower R H n).1 ≅
      TauCeti.tensorPow H n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨Iso.refl _⟩
  | one => exact ⟨(ρ_ H).symm⟩
  | more n _ ih =>
    obtain ⟨e⟩ := ih
    refine ⟨?_⟩
    change TauCeti.SheafOfModules.tensorProduct R H
        (TauCeti.SheafOfModules.nFoldSheafTensorPower R H (n + 1)).1 ≅
      H ⊗ TauCeti.tensorPow H (n + 1)
    exact TauCeti.SheafOfModules.tensorProductCongrRight R e ≪≫
      TauCeti.SheafOfModules.tensorProductIso R H _ ≪≫
      (H.tensorUnderlyingIso _).symm

/-- A section over `U` whose associated map from the structure sheaf is an isomorphism on `U`
is nonvanishing on all of `U`. -/
theorem le_nonvanishingLocus_of_restrict_unit {X : Scheme.{u}} (H : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X H] (h : Γ(H, ⊤)) (U : X.Opens)
    (ψ : (show U.toScheme.Modules from SheafOfModules.unit U.toScheme.ringCatSheaf) ⟶
      (Modules.restrictFunctor U.ι).obj H) [IsIso ψ]
    (hψ : ψ.app ⊤ (1 : Γ(U.toScheme, ⊤)) =
      (H.restrictAppIso U.ι ⊤).inv
        (H.presheaf.map (homOfLE (show U.ι ''ᵁ (⊤ : U.toScheme.Opens) ≤ ⊤ from le_top)).op h)) :
    U ≤ H.nonvanishingLocus h := by
  rw [le_nonvanishingLocus_iff h (homOfLE le_top : U ⟶ ⊤)]
  intro W' j
  obtain ⟨W, rfl⟩ : ∃ W : U.toScheme.Opens, U.ι ''ᵁ W = W' :=
    ⟨U.ι ⁻¹ᵁ W', by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.mpr j.le⟩
  have hψb : Function.Bijective (ψ.app W) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hone : ψ.app W (1 : Γ(U.toScheme, W)) =
      ((Modules.restrictFunctor U.ι).obj H).presheaf.map (homOfLE le_top : W ⟶ ⊤).op
        (ψ.app ⊤ (1 : Γ(U.toScheme, ⊤))) := by
    have hnat := ψ.mapPresheaf.naturality_apply (homOfLE le_top : W ⟶ ⊤).op
      (show Γ((show U.toScheme.Modules from SheafOfModules.unit U.toScheme.ringCatSheaf), ⊤) from
        (1 : Γ(U.toScheme, ⊤)))
    refine Eq.trans ?_ hnat
    exact congrArg (ψ.app W) (map_one (U.toScheme.presheaf.map (homOfLE le_top : W ⟶ ⊤).op).hom).symm
  have hfun : (fun r : Γ(X, U.ι ''ᵁ W) ↦
      r • H.presheaf.map (j ≫ (homOfLE le_top : U ⟶ ⊤)).op h) =
      (H.restrictAppIso U.ι W).hom ∘ ψ.app W ∘ (U.ι.appIso W).hom := by
    funext r
    have hsmul := Hom.app_smul ψ ((U.ι.appIso W).hom r)
      (show Γ((show U.toScheme.Modules from SheafOfModules.unit U.toScheme.ringCatSheaf), W) from
        (1 : Γ(U.toScheme, W)))
    have hr1 : ((U.ι.appIso W).hom r : Γ(U.toScheme, W)) * 1 = (U.ι.appIso W).hom r := mul_one _
    have hmul : ψ.app W ((U.ι.appIso W).hom r) =
        (U.ι.appIso W).hom r • ψ.app W (1 : Γ(U.toScheme, W)) :=
      (congrArg (fun y : Γ(U.toScheme, W) => ψ.app W y) hr1.symm).trans hsmul
    change r • H.presheaf.map (j ≫ (homOfLE le_top : U ⟶ ⊤)).op h =
      (H.restrictAppIso U.ι W).hom (ψ.app W ((U.ι.appIso W).hom r))
    rw [hmul, hone, hψ]
    let y : Γ((Modules.restrictFunctor U.ι).obj H, W) :=
      ((Modules.restrictFunctor U.ι).obj H).presheaf.map (homOfLE le_top : W ⟶ ⊤).op
        ((H.restrictAppIso U.ι ⊤).inv
          (H.presheaf.map (homOfLE (show U.ι ''ᵁ (⊤ : U.toScheme.Opens) ≤ ⊤ from le_top)).op h))
    have hy : (H.restrictAppIso U.ι W).hom y =
        H.presheaf.map (j ≫ (homOfLE le_top : U ⟶ ⊤)).op h := by
      simp only [y]
      rw [map_restrictAppIso_hom_apply, Iso.inv_hom_id_apply, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp]
      rfl
    have hs := ConcreteCategory.congr_hom
      (H.smul_restrictAppIso_hom U.ι W ((U.ι.appIso W).hom r)) y
    have hs' : (H.restrictAppIso U.ι W).hom ((U.ι.appIso W).hom r • y) =
        (U.ι.appIso W).inv ((U.ι.appIso W).hom r) • (H.restrictAppIso U.ι W).hom y := hs
    rw [Iso.hom_inv_id_apply, hy] at hs'
    exact hs'.symm
  rw [hfun]
  have hb1 : Function.Bijective (H.restrictAppIso U.ι W).hom :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hb2 : Function.Bijective (U.ι.appIso W).hom :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  exact hb1.comp (hψb.comp hb2)

/-- The pullback of a global section is nonvanishing on the preimage of the nonvanishing locus. -/
theorem le_nonvanishingLocus_pullback_unit {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y E]
    (t : Γ(E, ⊤)) :
    f ⁻¹ᵁ E.nonvanishingLocus t ≤ ((Modules.pullback f).obj E).nonvanishingLocus
      (((Modules.pullbackPushforwardAdjunction f).unit.app E).app ⊤ t) := by
  let s : E.sections := (Scheme.Modules.sectionsEquivTop E).symm t
  have hsTop : s.val (op ⊤) = t := by
    rw [← Scheme.Modules.sectionsEquivTop_apply]
    exact (Scheme.Modules.sectionsEquivTop E).apply_symm_apply t
  let V : Y.Opens := E.nonvanishingLocus t
  let φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶ E :=
    (SheafOfModules.unitHomEquiv E).symm s
  have hφ1 (W : Y.Opens) (i : W ⟶ ⊤) : φ.app W (1 : Γ(Y, W)) = E.presheaf.map i.op t := by
    have h1 : φ.app W (1 : Γ(Y, W)) = s.val (op W) :=
      congrArg (fun q => q.val (op W)) ((SheafOfModules.unitHomEquiv E).apply_symm_apply s)
    rw [h1, ← hsTop]
    exact (s.property i.op).symm
  have hφapp (W : Y.Opens) (i : W ⟶ ⊤) (r : Γ(Y, W)) :
      φ.app W r = r • E.presheaf.map i.op t := by
    rw [← hφ1 W i]
    have hr1 : r * (1 : Γ(Y, W)) = r := mul_one r
    exact (congrArg (fun y : Γ(Y, W) => φ.app W y) hr1.symm).trans (Hom.app_smul φ r
      (show Γ((show Y.Modules from SheafOfModules.unit Y.ringCatSheaf), W) from (1 : Γ(Y, W))))
  have hiso : ∀ W ≤ V, IsIso (φ.app W) := fun W hW => by
    have hb := (le_nonvanishingLocus_iff t (homOfLE le_top : V ⟶ ⊤)).mp le_rfl W (homOfLE hW)
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
    have hbij : Function.Bijective (fun r : Γ(Y, W) => φ.app W r) := by
      rw [show (fun r : Γ(Y, W) => φ.app W r) =
          fun r : Γ(Y, W) => r • E.presheaf.map (homOfLE hW ≫ homOfLE le_top : W ⟶ ⊤).op t from
        funext fun r => hφapp W _ r]
      exact hb
    exact hbij
  have hVI : IsIso ((Modules.restrictUnitIso V.ι).inv ≫ (Modules.restrictFunctor V.ι).map φ) := by
    have hmap := isIso_restrictFunctor_map_of_isIso_app φ V hiso
    exact IsIso.comp_isIso' ⟨⟨(Modules.restrictUnitIso V.ι).hom, Iso.inv_hom_id _, Iso.hom_inv_id _⟩⟩ hmap
  obtain ⟨⟨ψ, hψ⟩, hall, -⟩ := «ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.chart_trivialization.pullback_twist_trivialization» f E s V hVI
  have := hall ψ hψ
  refine le_nonvanishingLocus_of_restrict_unit _ _ (f ⁻¹ᵁ V) ψ (hψ.trans ?_)
  rw [hsTop]

/-- Over the preimage of the nonvanishing locus of `e`, the pullback of `s` can be nonvanishing
only over the nonvanishing locus of `s`. -/
theorem inf_nonvanishingLocus_pullback_unit_le {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y E]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X ((Modules.pullback f).obj E)]
    (s e : Γ(E, ⊤)) :
    f ⁻¹ᵁ E.nonvanishingLocus e ⊓ ((Modules.pullback f).obj E).nonvanishingLocus
        (((Modules.pullbackPushforwardAdjunction f).unit.app E).app ⊤ s) ≤
      f ⁻¹ᵁ E.nonvanishingLocus s := by
  let V : Y.Opens := E.nonvanishingLocus e
  let iV : V ⟶ ⊤ := homOfLE le_top
  have hV : V ≤ E.nonvanishingLocus (E.presheaf.map iV.op e) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl le_rfl
  obtain ⟨b, hb⟩ := surjective_smul_of_le_nonvanishingLocus hV (E.presheaf.map iV.op s)
  beta_reduce at hb
  have hY : V ⊓ E.nonvanishingLocus s = Y.basicOpen b ⊓ V := by
    rw [← nonvanishingLocus_map iV s, ← hb, nonvanishingLocus_smul, nonvanishingLocus_map]
    exact congrArg (Y.basicOpen b ⊓ ·) (inf_idem V)
  let η := (Modules.pullbackPushforwardAdjunction f).unit.app E
  let H : X.Modules := (Modules.pullback f).obj E
  let W : X.Opens := f ⁻¹ᵁ V
  let jW : W ⟶ ⊤ := homOfLE le_top
  have hηres (t : Γ(E, ⊤)) :
      η.app V (E.presheaf.map iV.op t) = H.presheaf.map jW.op (η.app ⊤ t) := by
    have hnat := η.mapPresheaf.naturality_apply iV.op t
    simp only [mapPresheaf_app, unop_op] at hnat
    exact hnat
  have hηsmul : (show Γ(H, W) from η.app V (b • E.presheaf.map iV.op e)) =
      (f.app V b) • (show Γ(H, W) from η.app V (E.presheaf.map iV.op e)) :=
    Hom.app_smul η b _
  have hres : H.presheaf.map jW.op (show Γ(H, ⊤) from η.app ⊤ s) =
      (f.app V b) • H.presheaf.map jW.op (show Γ(H, ⊤) from η.app ⊤ e) := by
    refine (hηres s).symm.trans ?_
    refine (congrArg (fun z => (show Γ(H, W) from η.app V z)) hb.symm).trans ?_
    exact hηsmul.trans (congrArg (fun z : Γ(H, W) => (f.app V b) • z) (hηres e))
  have hHinv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X H := ‹_›
  have hX : W ⊓ H.nonvanishingLocus (show Γ(H, ⊤) from η.app ⊤ s) ≤
      X.basicOpen (f.app V b) := by
    have hl : H.nonvanishingLocus (H.presheaf.map jW.op (show Γ(H, ⊤) from η.app ⊤ s)) =
        W ⊓ H.nonvanishingLocus (show Γ(H, ⊤) from η.app ⊤ s) := nonvanishingLocus_map jW _
    rw [hres, nonvanishingLocus_smul] at hl
    exact hl.symm.le.trans inf_le_left
  intro x hx
  have hxb : x ∈ X.basicOpen (f.app V b) := hX hx
  rw [← Scheme.preimage_basicOpen] at hxb
  have hmem : f x ∈ Y.basicOpen b ⊓ V := ⟨hxb, hx.1⟩
  rw [← hY] at hmem
  exact hmem.2

end HodgeAtoms
