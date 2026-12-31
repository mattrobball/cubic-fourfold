module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Glue.Global
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle
public import Hironaka.Scheme.BlowUp.Transform.StrictTransform
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.ProjectiveBundle.Affine.Map
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
public import Hironaka.Scheme.Modules.IdealSheaf
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.exceptional_bundle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra_public.ConormalComparisonIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.boundary_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.canonical_projective_basechange
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.ProjectiveBundle.BlowUp

import Hironaka.Scheme.ProjectiveBundle.Proper
import Hironaka.Scheme.Modules.IdealSheafFinite
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.strict_transform_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.ideal_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.ideal_sum_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.projective_bundle_postcompose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.blowup_exceptional_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

/-- Kernel step for `product_exceptional_comparison`.

Given the normalised module identification `Ψ2` of the previous step, the
kernel of the boundary closed immersion `j` is the inverse image of the
strict transform of the zero slice along the exceptional divisor,
transported through the exceptional identification built from `Ψ2`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.product_exceptional_comparison_kernel"]
theorem HodgeAtoms.deformation_exceptional_bundle_product_exceptional_comparison_kernel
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
    let N : Scheme.Modules _ := SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj
    let O := 𝟙_ I.subscheme.Modules
    let F : Scheme.Modules _ := SheafOfModules.dual N
    let G : Scheme.Modules _ := SheafOfModules.dual (N ⊞ O)
    ∀ [Smooth (pullback.fst fX p)] [K.toModules.IsQuasicoherent],
      ∀ (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent),
        letI := hF
        letI := hG
        ∀ (eZ : K.subscheme ≅ I.subscheme),
          eZ.hom ≫ I.subschemeι = K.subschemeι ≫ pullback.fst fX p →
        ∀ (hιZ : eZ.inv ≫ K.subschemeι = I.subschemeι ≫ slice),
          ∀ (eb : (Scheme.Hom.conormal I.subschemeι).obj ≅ F),
            eb.hom = TauCeti.doubleDualMap (Scheme.Hom.conormal I.subschemeι).obj →
          ∀ (eJ : (Scheme.Modules.pullback (eZ.inv ≫ K.subschemeι)).obj J.toModules ≅ O),
            let inclJK : J.toModules ⟶ K.toModules :=
              (HodgeAtoms.sheafToModulesIso J).inv ≫ J.sheafHomOfLE le_sup_right ≫
                (HodgeAtoms.sheafToModulesIso K).hom
            let inclJ : O ⟶ (Scheme.Modules.pullback (eZ.inv ≫ K.subschemeι)).obj
                K.toModules :=
              eJ.inv ≫ (Scheme.Modules.pullback (eZ.inv ≫ K.subschemeι)).map inclJK
            let inclAK : (I.comap (pullback.fst fX p)).toModules ⟶ K.toModules :=
              (HodgeAtoms.sheafToModulesIso (I.comap (pullback.fst fX p))).inv ≫
                (I.comap (pullback.fst fX p)).sheafHomOfLE le_sup_left ≫
                  (HodgeAtoms.sheafToModulesIso K).hom
            let iso1 : (Scheme.Modules.pullback (pullback.fst fX p)).obj I.toModules ≅
                (I.comap (pullback.fst fX p)).toModules :=
              ((Scheme.Modules.pullback (pullback.fst fX p)).mapIso
                (HodgeAtoms.sheafToModulesIso I)).symm ≪≫
                asIso (I.pullbackSheafHom (pullback.fst fX p)) ≪≫
                  HodgeAtoms.sheafToModulesIso (I.comap (pullback.fst fX p))
            let inclAiso : (Scheme.Modules.pullback slice).obj
                (I.comap (pullback.fst fX p)).toModules ≅ I.toModules :=
              (Scheme.Modules.pullback slice).mapIso iso1.symm ≪≫
                asIso ((Scheme.Modules.pullbackComp slice (pullback.fst fX p)).hom.app
                  I.toModules) ≪≫
                eqToIso (congrArg (fun g => (Scheme.Modules.pullback g).obj I.toModules)
                  (pullback.lift_fst (𝟙 X) (fX ≫ zero) _)) ≪≫
                asIso ((Scheme.Modules.pullbackId X).hom.app I.toModules)
            let inclA : F ⟶ (Scheme.Modules.pullback (eZ.inv ≫ K.subschemeι)).obj
                K.toModules :=
              eb.inv ≫ (Scheme.Hom.conormalObjIsoPullbackKer I.subschemeι).hom ≫
                eqToHom (congrArg
                  (fun D : X.IdealSheafData =>
                    (Scheme.Modules.pullback I.subschemeι).obj D.sheaf)
                  (Scheme.IdealSheafData.ker_subschemeι I)) ≫
                ((Scheme.Modules.pullback I.subschemeι).mapIso
                  (HodgeAtoms.sheafToModulesIso I)).hom ≫
                ((Scheme.Modules.pullback I.subschemeι).mapIso inclAiso.symm).hom ≫
                (Scheme.Modules.pullback I.subschemeι).map
                  ((Scheme.Modules.pullback slice).map inclAK) ≫
                (Scheme.Modules.pullbackComp I.subschemeι slice).hom.app K.toModules ≫
                (Scheme.Modules.pullbackCongr hιZ).inv.app K.toModules
            ∀ (Ψ2 : (Scheme.Modules.pullback (eZ.inv ≫ K.subschemeι)).obj K.toModules ≅
                F ⊞ O),
              biprod.inl ≫ Ψ2.inv = inclA → biprod.inr ≫ Ψ2.inv = inclJ →
            let q : G ⟶ F := (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ O)).app O
            ∀ (θ : G ≅ F ⊞ O), θ.hom ≫ biprod.fst = q →
            ∀ (j : F.projectiveBundle ⟶ G.projectiveBundle),
              IsClosedImmersion j →
              j ≫ G.projectiveBundleπ = F.projectiveBundleπ →
              (∀ U : I.subscheme.affineOpens,
                let qU : Γ(G, U.1) →ₗ[Γ(I.subscheme, U.1)] Γ(F, U.1) :=
                  (q.val.app (Opposite.op U.1)).hom
                ∃ hq : Submodule.span Γ(I.subscheme, U) (Set.range qU) = ⊤,
                  colimit.ι (projectiveBundleGluingData F).functor U ≫ j =
                    affineProjectiveBundle.map (RingHom.id Γ(I.subscheme, U)) qU hq ≫
                      colimit.ι (projectiveBundleGluingData G).functor U) →
            ∀ (a34 : pullback K.toModules.projectiveBundleπ K.subschemeι ≅
                pullback K.toModules.projectiveBundleπ (eZ.inv ≫ K.subschemeι)),
              a34.hom ≫ pullback.snd K.toModules.projectiveBundleπ
                  (eZ.inv ≫ K.subschemeι) =
                pullback.snd K.toModules.projectiveBundleπ K.subschemeι ≫ eZ.hom →
              a34.hom ≫ pullback.fst K.toModules.projectiveBundleπ
                  (eZ.inv ≫ K.subschemeι) =
                pullback.fst K.toModules.projectiveBundleπ K.subschemeι →
            ∀ (hcmpK : ∀ U : (pullback fX p).affineOpens,
                HodgeAtoms.ConormalComparisonIso (K.ideal U)),
              ∀ (hG' : G.IsQuasicoherent)
                (e₁ : @Scheme.Modules.projectiveBundle I.subscheme G hG' ≅
                  pullback K.toModules.projectiveBundleπ (eZ.inv ≫ K.subschemeι)),
                e₁.hom ≫ pullback.snd K.toModules.projectiveBundleπ
                    (eZ.inv ≫ K.subschemeι) =
                  @Scheme.Modules.projectiveBundleπ I.subscheme G hG' →
              (∀ (U : (pullback fX p).affineOpens) (V : I.subscheme.affineOpens)
                  (hVU : (V : I.subscheme.Opens) ≤
                    (eZ.inv ≫ K.subschemeι) ⁻¹ᵁ (U : (pullback fX p).Opens)),
                ∃ sectionMap : Γ(K.toModules, (U : (pullback fX p).Opens)) →ₛₗ[
                    (I.subscheme.presheaf.map (homOfLE hVU).op).hom.comp
                      ((eZ.inv ≫ K.subschemeι).app (U : (pullback fX p).Opens)).hom]
                  Γ(G, (V : I.subscheme.Opens)),
                  (∀ s, sectionMap s =
                    ((θ ≪≫ Ψ2.symm).inv.app (V : I.subscheme.Opens))
                      (((Scheme.Modules.pullback
                          (eZ.inv ≫ K.subschemeι)).obj K.toModules).presheaf.map
                        (homOfLE hVU).op
                        (((Scheme.Modules.pullbackPushforwardAdjunction
                            (eZ.inv ≫ K.subschemeι)).unit.app K.toModules).app
                          (U : (pullback fX p).Opens) s))) ∧
                  ∃ hspan : Submodule.span Γ(I.subscheme, (V : I.subscheme.Opens))
                      (Set.range sectionMap) = ⊤,
                    colimit.ι (projectiveBundleGluingData G).functor V ≫
                        e₁.hom ≫ pullback.fst K.toModules.projectiveBundleπ
                          (eZ.inv ≫ K.subschemeι) =
                      affineProjectiveBundle.mapHom
                        (CommRingCat.ofHom
                          ((I.subscheme.presheaf.map (homOfLE hVU).op).hom.comp
                            ((eZ.inv ≫ K.subschemeι).app
                              (U : (pullback fX p).Opens)).hom))
                        sectionMap hspan ≫
                      colimit.ι (projectiveBundleGluingData K.toModules).functor U) →
              let hKiso : IsIso (pullback.map K.blowUpπ K.subschemeι
                  K.toModules.projectiveBundleπ K.subschemeι
                  K.blowUpToProjectiveBundle (𝟙 _) (𝟙 _)
                  (by rw [Scheme.IdealSheafData.blowUpToProjectiveBundle_π, Category.comp_id])
                  (by rw [Category.comp_id, Category.id_comp])) :=
                HodgeAtoms.exceptional_bundle_comparison K hcmpK
              let e₂ : pullback K.blowUpπ K.subschemeι ≅
                  pullback K.toModules.projectiveBundleπ K.subschemeι :=
                @asIso _ _ _ _ _ hKiso
              let eHat : K.exceptionalDivisor.subscheme ≅
                  @Scheme.Modules.projectiveBundle I.subscheme G hG' :=
                (K.comapIso K.blowUpπ) ≪≫ e₂ ≪≫ a34 ≪≫ e₁.symm
              j.ker = (J.strictTransform K).comap
                (eHat.inv ≫ K.exceptionalDivisor.subschemeι) := by
  extract_lets p slice J K N O F G inclJK inclAK iso1 inclAiso q
  intro hsm hK hF hG eZ _heZ hιZ eb _heb eJ
  have := hF
  have := hG
  extract_lets inclJ inclA
  intro Ψ hA hJ θ hθ j _hj _hjπ hjchart a34 _ha34 ha34fst hcmpK hG' e₁ _he₁ hchart
  extract_lets hKiso e₂ eHat
  have hfst : slice ≫ pullback.fst fX p = 𝟙 X := pullback.lift_fst _ _ _
  have h0 : J.comap slice = ⊥ := Scheme.Hom.comap_ker_self slice
  have hslice : K.comap slice = I := by
    unfold K
    rw [Scheme.IdealSheafData.comap_sup, h0, sup_bot_eq,
      ← Scheme.IdealSheafData.comap_comp, hfst, Scheme.IdealSheafData.comap_id]
  have : Flat (slice ≫ pullback.fst fX p) := by rw [hfst]; infer_instance
  have hm := HodgeAtoms.mono_pullback_comap_sheafι I (pullback.fst fX p) slice
  let c : F ≅ (Scheme.Modules.pullback I.subschemeι).obj I.toModules :=
    eb.symm ≪≫ Scheme.Hom.conormalObjIsoPullbackKer I.subschemeι ≪≫
      eqToIso (congrArg
        (fun D : X.IdealSheafData => (Scheme.Modules.pullback I.subschemeι).obj D.sheaf)
        (Scheme.IdealSheafData.ker_subschemeι I)) ≪≫
      (Scheme.Modules.pullback I.subschemeι).mapIso (HodgeAtoms.sheafToModulesIso I)
  have hc : c.hom = eb.inv ≫ (Scheme.Hom.conormalObjIsoPullbackKer I.subschemeι).hom ≫
      eqToHom (congrArg
        (fun D : X.IdealSheafData => (Scheme.Modules.pullback I.subschemeι).obj D.sheaf)
        (Scheme.IdealSheafData.ker_subschemeι I)) ≫
      (Scheme.Modules.pullback I.subschemeι).map (HodgeAtoms.sheafToModulesIso I).hom := rfl
  obtain ⟨φ, hφ, hφF⟩ := HodgeAtoms.pullbackIdealSum_projection
    (I.comap (pullback.fst fX p)) J slice I.subschemeι (eZ.inv ≫ K.subschemeι)
    hιZ hm h0 inclAiso c eJ Ψ (by
      rw [hc]
      erw [Category.assoc, Category.assoc, Category.assoc]
      exact hA) hJ
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian fX
  have : IsLocallyNoetherian (pullback fX p) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst fX p)
  have : K.toModules.IsFinitePresentation := K.isFinitePresentation_toModules
  have : IsProper K.toModules.projectiveBundleπ :=
    Scheme.Modules.isProper_projectiveBundleπ K.toModules
  obtain ⟨σ, -⟩ := I.isFinitePresentation_toModules.exists_quasicoherentData
  have : I.toModules.IsQuasicoherent := σ.isQuasicoherent
  have hcmpI := HodgeAtoms.smooth_center_normal_cone X I.subscheme I.subschemeι r fX fZ hcompat
    hr hcodim
  rw [Scheme.IdealSheafData.ker_subschemeι] at hcmpI
  obtain ⟨eS, ha⟩ := HodgeAtoms.deformation_exceptional_bundle_strict_transform_comparison
    I fX zero hzero
  let a := eS.hom ≫ (J.strictTransform K).subschemeι
  let b := eHat.inv ≫ K.exceptionalDivisor.subschemeι
  have ha' : a ≫ K.blowUpπ = I.blowUpπ ≫ slice := by
    unfold a
    rw [Category.assoc]
    exact ha
  have hb : b.ker = K.exceptionalDivisor := by
    unfold b
    rw [Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]
  have hb' : b ≫ K.blowUpToProjectiveBundle =
      e₁.hom ≫ pullback.fst K.toModules.projectiveBundleπ (eZ.inv ≫ K.subschemeι) := by
    have h₂ : e₂.hom ≫ pullback.fst K.toModules.projectiveBundleπ K.subschemeι =
        pullback.fst K.blowUpπ K.subschemeι ≫ K.blowUpToProjectiveBundle := by
      simp only [e₂, asIso_hom, pullback.lift_fst]
    simp only [b, eHat, Category.assoc]
    change e₁.hom ≫ a34.inv ≫ e₂.inv ≫ (K.comapIso K.blowUpπ).inv ≫
      (K.comap K.blowUpπ).subschemeι ≫ K.blowUpToProjectiveBundle = _
    rw [← Category.assoc (K.comapIso K.blowUpπ).inv,
      Scheme.IdealSheafData.comapIso_inv_subschemeι, ← h₂, Iso.inv_hom_id_assoc,
      ← ha34fst, Iso.inv_hom_id_assoc]
  obtain ⟨_, eI, ⟨_, hIchart⟩, -⟩ :=
    HodgeAtoms.existsUnique_projectiveBundleBaseChange_chartCanonical I.subschemeι I.toModules F c
  have heI : eI.hom ≫ pullback.fst I.toModules.projectiveBundleπ I.subschemeι =
      Scheme.Modules.projectiveBundleMap I.subschemeι I.toModules F c.inv := by
    rw [← Category.id_comp (eI.hom ≫ _)]
    refine HodgeAtoms.projectiveBundleMap_postcompose_chart I.subschemeι I.toModules F F
      c.inv (𝟙 F) c.inv (Category.comp_id _).symm _ (𝟙 _) hIchart ?_
    intro V qV
    have hq : Submodule.span Γ(I.subscheme, V) (Set.range qV) = ⊤ := by
      apply top_unique
      intro x _
      exact Submodule.subset_span ⟨x, rfl⟩
    refine ⟨hq, ?_⟩
    rw [affineProjectiveBundle.map_eq_id rfl qV (fun _ => rfl) hq]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  let l := Scheme.Modules.projectiveBundleMap slice K.toModules I.toModules φ
  let τ := (Scheme.Modules.pullbackComp I.subschemeι slice).inv.app K.toModules ≫
    (Scheme.Modules.pullback I.subschemeι).map φ ≫ c.inv
  have : Epi τ := by unfold τ; infer_instance
  have : Epi (Ψ.hom ≫ biprod.fst) := by infer_instance
  have hθ' : Ψ.hom ≫ biprod.fst = (θ ≪≫ Ψ.symm).inv ≫ q := by
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, ← hθ, Iso.inv_hom_id_assoc]
  have hj' : j ≫ b ≫ K.blowUpToProjectiveBundle =
      eI.hom ≫ pullback.fst I.toModules.projectiveBundleπ I.subschemeι ≫ l := by
    rw [hb', ← Category.assoc eI.hom, heI]
    refine (HodgeAtoms.projectiveBundleMap_postcompose_chart _ _ _ _
      (θ ≪≫ Ψ.symm).inv q (Ψ.hom ≫ biprod.fst) hθ' _ _ hchart hjchart).trans ?_
    exact ((HodgeAtoms.projectiveBundleMap_comp_pullback I.subschemeι slice
      K.toModules I.toModules F φ c.inv).trans
        (HodgeAtoms.projectiveBundleMap_congr_pullback hιZ τ
          (Ψ.hom ≫ biprod.fst) hφF)).symm
  have result := HodgeAtoms.blowUp_exceptional_intersection_kernel I K hcmpI slice hslice
    a ha' b hb l (Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ _ _ _ φ) eI j hj'
  rw [show a.ker = J.strictTransform K by
    unfold a
    rw [Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]] at result
  exact result
