module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.center_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.product_exceptional_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.center_section_identification.strict_transform_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.center_section_identification.strict_transform_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.center_section_identification.translation_automorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.center_section_identification.trivial_section

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

/-- The center section of the exceptional divisor of the deformation to the normal cone.
Notation as in `HodgeAtoms.deformation_exceptional_bundle`: `W` is the blow-up of `X × ℙ¹`
along `K`, the ideal of `Z × {0}`; `E` is its exceptional divisor `D̂`; `G` is the dual of
`N ⊞ O`, so that Hironaka's `G.projectiveBundle` is `P(N ⊕ O_Z)`, the space of lines.
`S` is the ideal of `Z × ℙ¹` and `T` its strict transform in `W`.
`L` is the dual of `O`; the map `k` is induced on affine charts by the transpose of the
trivial-summand inclusion `O → N ⊞ O`, and `inv L.projectiveBundleπ ≫ k` is the section
`s : Z → P(N ⊕ O_Z)` given by the trivial summand.
The identification `eHat` of `D̂` with `P(N ⊕ O_Z)` lies over `Z` and is the one of the used
lemma: the strict transform of `X × {0}` meets `D̂` in the infinity divisor `P(N)` (the map
`j` there). Conclusions: the strict transform of `Z × ℙ¹` is `Z × ℙ¹` itself, and its
scheme-theoretic intersection with `D̂` is the image of `s`, which lies over `Z × {0}`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.center_section_identification"]
theorem HodgeAtoms.center_section_identification
    {X : Scheme.{0}} (I : X.IdealSheafData)
    (fX : X ⟶ Spec (.of ℂ))
    (fZ : I.subscheme ⟶ Spec (.of ℂ))
    (hcompat : I.subschemeι ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth fX] [IsProjective fX] [Smooth fZ]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (zero : Spec (.of ℂ) ⟶ ProjectiveSpace (Fin 2) (Spec (.of ℂ)))
    [IsClosedImmersion zero]
    (hzero : zero ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) = 𝟙 _) :
    let p := ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
    let slice : X ⟶ pullback fX p :=
      pullback.lift (𝟙 X) (fX ≫ zero) (by
        change 𝟙 X ≫ fX = (fX ≫ zero) ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
        rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
    let J := slice.ker
    let K := I.comap (pullback.fst fX p) ⊔ J
    let S := I.comap (pullback.fst fX p)
    let T := S.strictTransform K
    let E := K.exceptionalDivisor
    let N : Scheme.Modules _ := SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj
    let O := 𝟙_ I.subscheme.Modules
    let F : Scheme.Modules _ := SheafOfModules.dual N
    let L : Scheme.Modules _ := SheafOfModules.dual O
    let G : Scheme.Modules _ := SheafOfModules.dual (N ⊞ O)
    ∃ hF : F.IsQuasicoherent, ∃ hL : L.IsQuasicoherent, ∃ hG : G.IsQuasicoherent,
      letI := hF
      letI := hL
      letI := hG
      (∃ eT : T.subscheme ≅ S.subscheme,
        eT.hom ≫ S.subschemeι = T.subschemeι ≫ K.blowUpπ) ∧
      ∃ eZ : K.subscheme ≅ I.subscheme,
        eZ.hom ≫ I.subschemeι = K.subschemeι ≫ pullback.fst fX p ∧
      ∃ eHat : E.subscheme ≅ G.projectiveBundle,
        eHat.hom ≫ G.projectiveBundleπ =
          (K.comapIso K.blowUpπ).hom ≫ pullback.snd K.blowUpπ K.subschemeι ≫ eZ.hom ∧
      ∃ j : F.projectiveBundle ⟶ G.projectiveBundle,
        (∀ U : I.subscheme.affineOpens,
          let q := (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ O)).app O
          let qU : Γ(G, U.1) →ₗ[Γ(I.subscheme, U.1)] Γ(F, U.1) :=
            (q.val.app (Opposite.op U.1)).hom
          ∃ hq : Submodule.span Γ(I.subscheme, U) (Set.range qU) = ⊤,
            colimit.ι (projectiveBundleGluingData F).functor U ≫ j =
              affineProjectiveBundle.map (RingHom.id Γ(I.subscheme, U)) qU hq ≫
                colimit.ι (projectiveBundleGluingData G).functor U) ∧
        J.strictTransform K ⊔ E = (j ≫ eHat.inv ≫ E.subschemeι).ker ∧
      ∃ k : L.projectiveBundle ⟶ G.projectiveBundle,
        (∀ U : I.subscheme.affineOpens,
          let q := (MonoidalClosed.pre (biprod.inr : O ⟶ N ⊞ O)).app O
          let qU : Γ(G, U.1) →ₗ[Γ(I.subscheme, U.1)] Γ(L, U.1) :=
            (q.val.app (Opposite.op U.1)).hom
          ∃ hq : Submodule.span Γ(I.subscheme, U) (Set.range qU) = ⊤,
            colimit.ι (projectiveBundleGluingData L).functor U ≫ k =
              affineProjectiveBundle.map (RingHom.id Γ(I.subscheme, U)) qU hq ≫
                colimit.ι (projectiveBundleGluingData G).functor U) ∧
      ∃ _ : IsIso L.projectiveBundleπ,
        inv L.projectiveBundleπ ≫ k ≫ eHat.inv ≫ E.subschemeι ≫ K.blowUpπ =
          I.subschemeι ≫ slice ∧
        T ⊔ E = (inv L.projectiveBundleπ ≫ k ≫ eHat.inv ≫ E.subschemeι).ker := by
  extract_lets p slice J K S T E N O F L G
  obtain ⟨hF, hG, eZ, heZ, eS, heS, eD, eHat0, j, d, hj, hjcart, hdimm, heDπ, heHat0π,
    hjπ, hdinc, hdcomm, hjchart⟩ :=
    HodgeAtoms.deformation_exceptional_bundle I fX fZ hcompat r hr hcodim zero hzero
  obtain ⟨⟨eT, heT⟩, eInt, heInt⟩ :=
    HodgeAtoms.iritaniCenterSectionStrictTransformComparison
      I fX fZ hcompat r hr hcodim zero hzero
  have heT' : eT.hom ≫ S.subschemeι = T.subschemeι ≫ K.blowUpπ := heT
  have heInt' : eInt.hom ≫ K.subschemeι = (T ⊔ E).subschemeι ≫ K.blowUpπ := heInt
  have hO : Scheme.Modules.isFiniteLocallyFree I.subscheme O :=
    ObjectProperty.prop_unit (Scheme.Modules.isFiniteLocallyFree I.subscheme)
  have hLflf : Scheme.Modules.isFiniteLocallyFree I.subscheme L := by
    have hfree : SheafOfModules.IsLocallyFree O := hO.1
    have hpres : SheafOfModules.IsFinitePresentation O := hO.2
    have : SheafOfModules.IsFiniteType O :=
      @SheafOfModules.instIsFiniteTypeOfIsFinitePresentation _ _ _ _ _ _ O hpres
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit (R := I.subscheme.sheaf) O
  have hL : L.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree L hLflf
  obtain ⟨hC, -⟩ :=
    HodgeAtoms.finite_locally_free_conormal_bidualevaluation_iso
      X I.subscheme I.subschemeι r fX fZ hcompat hr hcodim
  have hN : Scheme.Modules.isFiniteLocallyFree I.subscheme N := by
    have hfree : SheafOfModules.IsLocallyFree (Scheme.Hom.conormal I.subschemeι).obj := hC.1
    have hpres : SheafOfModules.IsFinitePresentation
        (Scheme.Hom.conormal I.subschemeι).obj := hC.2
    have : SheafOfModules.IsFiniteType (Scheme.Hom.conormal I.subschemeι).obj :=
      @SheafOfModules.instIsFiniteTypeOfIsFinitePresentation _ _ _ _ _ _
        (Scheme.Hom.conormal I.subschemeι).obj hpres
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit (R := I.subscheme.sheaf)
      (Scheme.Hom.conormal I.subschemeι).obj
  letI := hF
  letI := hL
  letI := hG
  obtain ⟨e₀, he₀, hker⟩ :=
    HodgeAtoms.deformation_exceptional_bundle_product_exceptional_comparison
      I fX fZ hcompat r hr hcodim zero hzero hF hG eZ heZ j hj hjπ hjchart
  have he₀' : e₀.hom ≫ G.projectiveBundleπ =
      (K.comapIso K.blowUpπ).hom ≫ pullback.snd K.blowUpπ K.subschemeι ≫ eZ.hom := he₀
  have hker' : j.ker = (J.strictTransform K).comap (e₀.inv ≫ E.subschemeι) := hker
  obtain ⟨k, hkchart, hkπ, hπLiso⟩ :=
    HodgeAtoms.centerSectionTrivialSummandSection N hF hL hG
  haveI : IsIso L.projectiveBundleπ := hπLiso
  obtain ⟨eX, heX, eZ', heZ'⟩ :=
    HodgeAtoms.deformation_exceptional_bundle_center_comparison I fX zero hzero
  have heX' : eX.hom ≫ J.subschemeι = slice := heX
  have hfst : slice ≫ pullback.fst fX p = 𝟙 X := pullback.lift_fst _ _ _
  have hsnd : slice ≫ pullback.snd fX p = fX ≫ zero := pullback.lift_snd _ _ _
  have hsndp : slice ≫ pullback.snd fX p ≫ p = fX := by
    rw [← Category.assoc, hsnd, Category.assoc, hzero, Category.comp_id]
  have hbker : (e₀.inv ≫ E.subschemeι).ker = E := by
    rw [Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]
  have hcker : ((eInt ≪≫ eZ).inv ≫ (T ⊔ E).subschemeι).ker = T ⊔ E := by
    rw [Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]
  have hbc : (e₀.inv ≫ E.subschemeι).ker ≤
      ((eInt ≪≫ eZ).inv ≫ (T ⊔ E).subschemeι).ker := by
    rw [hbker, hcker]; exact le_sup_right
  haveI : IsClosedImmersion (e₀.inv ≫ E.subschemeι) := inferInstance
  let a : I.subscheme ⟶ G.projectiveBundle :=
    IsClosedImmersion.lift (e₀.inv ≫ E.subschemeι)
      ((eInt ≪≫ eZ).inv ≫ (T ⊔ E).subschemeι) hbc
  have hfac : a ≫ (e₀.inv ≫ E.subschemeι) =
      (eInt ≪≫ eZ).inv ≫ (T ⊔ E).subschemeι :=
    IsClosedImmersion.lift_fac _ _ _
  have heZinv : (eInt ≪≫ eZ).inv = eZ.inv ≫ eInt.inv := rfl
  have hcπK : ((eInt ≪≫ eZ).inv ≫ (T ⊔ E).subschemeι) ≫ K.blowUpπ =
      eZ.inv ≫ K.subschemeι := by
    calc ((eInt ≪≫ eZ).inv ≫ (T ⊔ E).subschemeι) ≫ K.blowUpπ
        = eZ.inv ≫ (eInt.inv ≫ (eInt.hom ≫ K.subschemeι)) := by
          simp only [heZinv, Category.assoc]; rw [← heInt']
      _ = eZ.inv ≫ ((eInt.inv ≫ eInt.hom) ≫ K.subschemeι) := by
          rw [Category.assoc]
      _ = eZ.inv ≫ K.subschemeι := by rw [Iso.inv_hom_id, Category.id_comp]
  have hfsteq : (eZ.inv ≫ K.subschemeι) ≫ pullback.fst fX p = I.subschemeι := by
    calc (eZ.inv ≫ K.subschemeι) ≫ pullback.fst fX p
        = eZ.inv ≫ (K.subschemeι ≫ pullback.fst fX p) := Category.assoc _ _ _
      _ = eZ.inv ≫ (eZ.hom ≫ I.subschemeι) := by rw [heZ]
      _ = (eZ.inv ≫ eZ.hom) ≫ I.subschemeι := (Category.assoc _ _ _).symm
      _ = I.subschemeι := by rw [Iso.inv_hom_id, Category.id_comp]
  have hsliceJ : eX.inv ≫ slice = J.subschemeι := by
    calc eX.inv ≫ slice
        = eX.inv ≫ (eX.hom ≫ J.subschemeι) :=
          congrArg (fun f => eX.inv ≫ f) heX'.symm
      _ = (eX.inv ≫ eX.hom) ≫ J.subschemeι := (Category.assoc _ _ _).symm
      _ = J.subschemeι := by rw [Iso.inv_hom_id, Category.id_comp]
  let incl : K.subscheme ⟶ J.subscheme :=
    IsClosedImmersion.lift J.subschemeι K.subschemeι (by
      rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]
      exact le_sup_right)
  have hincl : incl ≫ J.subschemeι = K.subschemeι := IsClosedImmersion.lift_fac _ _ _
  have hKfact : K.subschemeι = (incl ≫ eX.inv) ≫ slice := by
    rw [← hincl, ← hsliceJ, Category.assoc]
  have hψslice : (eZ.inv ≫ incl ≫ eX.inv) ≫ slice = eZ.inv ≫ K.subschemeι := by
    calc (eZ.inv ≫ incl ≫ eX.inv) ≫ slice
        = eZ.inv ≫ ((incl ≫ eX.inv) ≫ slice) := by simp only [Category.assoc]
      _ = eZ.inv ≫ K.subschemeι := by rw [← hKfact]
  have hψfX : (eZ.inv ≫ incl ≫ eX.inv) ≫ fX = I.subschemeι ≫ fX := by
    calc (eZ.inv ≫ incl ≫ eX.inv) ≫ fX
        = (eZ.inv ≫ incl ≫ eX.inv) ≫ slice ≫ pullback.snd fX p ≫ p := by rw [hsndp]
      _ = (eZ.inv ≫ K.subschemeι) ≫ pullback.snd fX p ≫ p :=
          congrArg (fun f => f ≫ pullback.snd fX p ≫ p) hψslice
      _ = (eZ.inv ≫ K.subschemeι) ≫ pullback.fst fX p ≫ fX := by
          rw [← pullback.condition]
      _ = I.subschemeι ≫ fX := by rw [← Category.assoc, hfsteq]
  have hcπ : ((eInt ≪≫ eZ).inv ≫ (T ⊔ E).subschemeι) ≫ K.blowUpπ =
      I.subschemeι ≫ slice := by
    rw [hcπK]
    apply pullback.hom_ext
    · calc (eZ.inv ≫ K.subschemeι) ≫ pullback.fst fX p
          = I.subschemeι := hfsteq
        _ = I.subschemeι ≫ 𝟙 X := (Category.comp_id _).symm
        _ = I.subschemeι ≫ (slice ≫ pullback.fst fX p) := by rw [hfst]
        _ = (I.subschemeι ≫ slice) ≫ pullback.fst fX p := (Category.assoc _ _ _).symm
    · calc (eZ.inv ≫ K.subschemeι) ≫ pullback.snd fX p
          = (eZ.inv ≫ incl ≫ eX.inv) ≫ slice ≫ pullback.snd fX p := by
            rw [← hψslice]; simp only [Category.assoc]
        _ = (eZ.inv ≫ incl ≫ eX.inv) ≫ (fX ≫ zero) :=
            congrArg (fun f => (eZ.inv ≫ incl ≫ eX.inv) ≫ f) hsnd
        _ = I.subschemeι ≫ (fX ≫ zero) := by
            have h2 := congrArg (fun g => g ≫ zero) hψfX
            simp only [Category.assoc] at h2 ⊢
            exact h2
        _ = I.subschemeι ≫ slice ≫ pullback.snd fX p :=
            congrArg (fun f => I.subschemeι ≫ f) hsnd.symm
        _ = (I.subschemeι ≫ slice) ≫ pullback.snd fX p := (Category.assoc _ _ _).symm
  have h1 : (e₀.hom ≫ G.projectiveBundleπ) ≫ I.subschemeι =
      E.subschemeι ≫ K.blowUpπ ≫ pullback.fst fX p := by
    have step1 : ((K.comapIso K.blowUpπ).hom ≫ pullback.snd K.blowUpπ K.subschemeι ≫
          eZ.hom) ≫ I.subschemeι
        = (K.comapIso K.blowUpπ).hom ≫ pullback.snd K.blowUpπ K.subschemeι ≫
          K.subschemeι ≫ pullback.fst fX p := by
      simp only [Category.assoc]; rw [heZ]
    have step2 : (K.comapIso K.blowUpπ).hom ≫ pullback.snd K.blowUpπ K.subschemeι ≫
          K.subschemeι ≫ pullback.fst fX p
        = (K.comapIso K.blowUpπ).hom ≫ pullback.fst K.blowUpπ K.subschemeι ≫
          K.blowUpπ ≫ pullback.fst fX p := by
      calc (K.comapIso K.blowUpπ).hom ≫ pullback.snd K.blowUpπ K.subschemeι ≫
            K.subschemeι ≫ pullback.fst fX p
          = (K.comapIso K.blowUpπ).hom ≫
            ((pullback.snd K.blowUpπ K.subschemeι ≫ K.subschemeι) ≫
              pullback.fst fX p) := by simp only [Category.assoc]
        _ = (K.comapIso K.blowUpπ).hom ≫
            ((pullback.fst K.blowUpπ K.subschemeι ≫ K.blowUpπ) ≫
              pullback.fst fX p) := by rw [← pullback.condition]
        _ = (K.comapIso K.blowUpπ).hom ≫ pullback.fst K.blowUpπ K.subschemeι ≫
            K.blowUpπ ≫ pullback.fst fX p := by simp only [Category.assoc]
    have hfstK : (K.comapIso K.blowUpπ).hom ≫ pullback.fst K.blowUpπ K.subschemeι =
        E.subschemeι :=
      Scheme.IdealSheafData.comapIso_hom_fst K K.blowUpπ
    have step3 : (K.comapIso K.blowUpπ).hom ≫ pullback.fst K.blowUpπ K.subschemeι ≫
          K.blowUpπ ≫ pullback.fst fX p
        = E.subschemeι ≫ K.blowUpπ ≫ pullback.fst fX p := by
      simp only [← Category.assoc, hfstK]
      exact rfl
    have h3 : ((K.comapIso K.blowUpπ).hom ≫ pullback.snd K.blowUpπ K.subschemeι ≫
          eZ.hom) ≫ I.subschemeι
        = E.subschemeι ≫ K.blowUpπ ≫ pullback.fst fX p :=
      step1.trans (step2.trans step3)
    exact (congrArg (fun f => f ≫ I.subschemeι) he₀').trans h3
  have hπI : G.projectiveBundleπ ≫ I.subschemeι =
      (e₀.inv ≫ E.subschemeι) ≫ K.blowUpπ ≫ pullback.fst fX p := by
    calc G.projectiveBundleπ ≫ I.subschemeι
        = e₀.inv ≫ (e₀.hom ≫ (G.projectiveBundleπ ≫ I.subschemeι)) := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = e₀.inv ≫ ((e₀.hom ≫ G.projectiveBundleπ) ≫ I.subschemeι) := by
          rw [Category.assoc]
      _ = e₀.inv ≫ (E.subschemeι ≫ K.blowUpπ ≫ pullback.fst fX p) := by rw [h1]
      _ = (e₀.inv ≫ E.subschemeι) ≫ K.blowUpπ ≫ pullback.fst fX p := by
          simp only [Category.assoc]
  have haπ : a ≫ G.projectiveBundleπ = 𝟙 I.subscheme := by
    apply (cancel_mono I.subschemeι).mp
    calc (a ≫ G.projectiveBundleπ) ≫ I.subschemeι
        = a ≫ ((e₀.inv ≫ E.subschemeι) ≫ K.blowUpπ ≫ pullback.fst fX p) := by
          rw [Category.assoc, hπI]
      _ = (a ≫ (e₀.inv ≫ E.subschemeι)) ≫ K.blowUpπ ≫ pullback.fst fX p :=
          (Category.assoc _ _ _).symm
      _ = ((eInt ≪≫ eZ).inv ≫ (T ⊔ E).subschemeι) ≫ K.blowUpπ ≫
            pullback.fst fX p := by rw [hfac]
      _ = (I.subschemeι ≫ slice) ≫ pullback.fst fX p := by
          rw [← Category.assoc, hcπ]
      _ = I.subschemeι := by rw [Category.assoc, hfst, Category.comp_id]
      _ = 𝟙 I.subscheme ≫ I.subschemeι := (Category.id_comp _).symm
  have htop : T ⊔ J.strictTransform K = ⊤ := HodgeAtoms.strictTransformSupEqTop S J
  have hTEcomap : (T ⊔ E).comap ((eInt ≪≫ eZ).inv ≫ (T ⊔ E).subschemeι) = ⊥ := by
    rw [Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_subschemeι_eq_bot, Scheme.IdealSheafData.comap_bot]
  have hTcomap : T.comap ((eInt ≪≫ eZ).inv ≫ (T ⊔ E).subschemeι) = ⊥ := by
    apply le_antisymm _ bot_le
    calc T.comap ((eInt ≪≫ eZ).inv ≫ (T ⊔ E).subschemeι)
        ≤ (T ⊔ E).comap ((eInt ≪≫ eZ).inv ≫ (T ⊔ E).subschemeι) :=
          Scheme.IdealSheafData.comap_mono _ le_sup_left
      _ = ⊥ := hTEcomap
  have hJcomap : (J.strictTransform K).comap
      ((eInt ≪≫ eZ).inv ≫ (T ⊔ E).subschemeι) = ⊤ := by
    have h2 : (T ⊔ J.strictTransform K).comap
        ((eInt ≪≫ eZ).inv ≫ (T ⊔ E).subschemeι) = ⊤ := by
      rw [htop]; exact Scheme.IdealSheafData.comap_top _
    rw [Scheme.IdealSheafData.comap_sup, hTcomap, bot_sup_eq] at h2
    exact h2
  have haker : j.ker.comap a = ⊤ := by
    calc j.ker.comap a
        = (J.strictTransform K).comap (a ≫ (e₀.inv ≫ E.subschemeι)) := by
          rw [hker', ← Scheme.IdealSheafData.comap_comp]
      _ = (J.strictTransform K).comap ((eInt ≪≫ eZ).inv ≫ (T ⊔ E).subschemeι) := by
          rw [hfac]
      _ = ⊤ := hJcomap
  obtain ⟨u, huπ, huju, hu0⟩ :=
    HodgeAtoms.centerSectionTranslationAutomorphism N hN hF hL hG j hjchart hjπ hj
      k hkchart hkπ hπLiso a haπ haker
  have huπ' : u.hom ≫ G.projectiveBundleπ = G.projectiveBundleπ := huπ
  have huju' : j ≫ u.hom = j := huju
  have hu0' : (inv L.projectiveBundleπ ≫ k) ≫ u.hom = a := hu0
  let eHat : E.subscheme ≅ G.projectiveBundle := e₀ ≪≫ u.symm
  have heHat : eHat.inv = u.hom ≫ e₀.inv := rfl
  have huinvπ : u.inv ≫ G.projectiveBundleπ = G.projectiveBundleπ :=
    (Iso.inv_comp_eq u).mpr huπ'.symm
  have heHatπ : eHat.hom ≫ G.projectiveBundleπ =
      (K.comapIso K.blowUpπ).hom ≫ pullback.snd K.blowUpπ K.subschemeι ≫ eZ.hom :=
    (Category.assoc e₀.hom u.inv G.projectiveBundleπ).trans
      ((congrArg (fun f => e₀.hom ≫ f) huinvπ).trans he₀')
  have h1E : eHat.inv ≫ E.subschemeι = u.hom ≫ (e₀.inv ≫ E.subschemeι) :=
    Category.assoc _ _ _
  have hcompA : j ≫ eHat.inv ≫ E.subschemeι = j ≫ (e₀.inv ≫ E.subschemeι) := by
    calc j ≫ eHat.inv ≫ E.subschemeι
        = j ≫ (u.hom ≫ (e₀.inv ≫ E.subschemeι)) := congrArg (fun f => j ≫ f) h1E
      _ = (j ≫ u.hom) ≫ (e₀.inv ≫ E.subschemeι) := (Category.assoc _ _ _).symm
      _ = j ≫ (e₀.inv ≫ E.subschemeι) :=
          congrArg (fun f => f ≫ (e₀.inv ≫ E.subschemeι)) huju'
  have hgoalA : J.strictTransform K ⊔ E =
      (j ≫ eHat.inv ≫ E.subschemeι).ker := by
    rw [hcompA, Scheme.Hom.ker_comp, hker']
    have hEcomap : E.comap (e₀.inv ≫ E.subschemeι) = ⊥ := by
      rw [Scheme.IdealSheafData.comap_comp,
        Scheme.IdealSheafData.comap_subschemeι_eq_bot, Scheme.IdealSheafData.comap_bot]
    have hsupcomap : (J.strictTransform K ⊔ E).comap (e₀.inv ≫ E.subschemeι) =
        (J.strictTransform K).comap (e₀.inv ≫ E.subschemeι) := by
      rw [Scheme.IdealSheafData.comap_sup, hEcomap, sup_bot_eq]
    rw [← hsupcomap]
    exact (AlgebraicGeometry.map_comap_of_ker_le (e₀.inv ≫ E.subschemeι)
      (J.strictTransform K ⊔ E) (by rw [hbker]; exact le_sup_right)).symm
  have hcompB : inv L.projectiveBundleπ ≫ k ≫ eHat.inv ≫ E.subschemeι =
      (eInt ≪≫ eZ).inv ≫ (T ⊔ E).subschemeι := by
    calc inv L.projectiveBundleπ ≫ k ≫ eHat.inv ≫ E.subschemeι
        = (inv L.projectiveBundleπ ≫ k) ≫ (eHat.inv ≫ E.subschemeι) := by
          simp only [Category.assoc]
      _ = (inv L.projectiveBundleπ ≫ k) ≫ (u.hom ≫ (e₀.inv ≫ E.subschemeι)) :=
          congrArg (fun f => (inv L.projectiveBundleπ ≫ k) ≫ f) h1E
      _ = ((inv L.projectiveBundleπ ≫ k) ≫ u.hom) ≫ (e₀.inv ≫ E.subschemeι) :=
          (Category.assoc _ _ _).symm
      _ = a ≫ (e₀.inv ≫ E.subschemeι) :=
          congrArg (fun f => f ≫ (e₀.inv ≫ E.subschemeι)) hu0'
      _ = (eInt ≪≫ eZ).inv ≫ (T ⊔ E).subschemeι := hfac
  have hgoalB : T ⊔ E =
      (inv L.projectiveBundleπ ≫ k ≫ eHat.inv ≫ E.subschemeι).ker := by
    rw [hcompB, hcker]
  have hproj : inv L.projectiveBundleπ ≫ k ≫ eHat.inv ≫ E.subschemeι ≫ K.blowUpπ =
      I.subschemeι ≫ slice := by
    have h2 := congrArg (fun f => f ≫ K.blowUpπ) hcompB
    rw [hcπ] at h2
    simp only [Category.assoc] at h2
    exact h2
  refine ⟨hF, hL, hG, ⟨eT, heT'⟩, eZ, heZ, eHat, heHatπ, j, hjchart, hgoalA, k, hkchart,
    hπLiso, hproj, hgoalB⟩
