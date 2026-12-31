module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.free_bundle_fibre_iso.section_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.free_bundle_fibre_iso.affine_o1_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.free_bundle_fibre_iso.map_iso_twist_section
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

open ProjectiveBundles.projectiveBundle

namespace HodgeAtoms

/-- A basis, transported along β, identifies the fibre bundle with projective space
and its tautological sections with the coordinates. -/
@[blueprint "free_bundle_fibre_iso"]
theorem freeBundleFibreIso (K : Type) [Field K] (r : ℕ)
    {X : Scheme} [X.Over (Spec (.of K))]
    (F : (Spec (.of K)).Modules) [F.IsQuasicoherent] (G : X.Modules)
    (β : F ≅ (Scheme.Modules.pushforward (X ↘ Spec (.of K))).obj G)
    (b : Module.Basis (Fin r) K Γ(G, ⊤)) :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin r) K
    let q := Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap K (𝒜 0)))
    let π := projection (Spec (.of K)) F
    let T := (twistingSheaf (Spec (.of K)) F 1).obj
    ∃ Φ : Proj 𝒜 ≅ ProjectiveBundles.projectiveBundle (Spec (.of K)) F,
      Φ.hom ≫ π = q ∧
      ∃ τ : (Scheme.Modules.pullback Φ.inv).obj (Proj.twistingSheaf 𝒜 1) ≅ T,
        ∀ a : Fin r, τ.hom.app ⊤
          (Φ.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
            (Proj.toTwistingSheaf 𝒜 (n := 1) (j := 1) rfl ⊤
              ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) =
          (universalQuotient (Spec (.of K)) F).app ⊤
            (π.pullbackSectionsLE F ⊤ ⊤ (by simp) (β.inv.app ⊤ (b a))) := by
  -- Transport the basis to a basis of `Γ(F, ⊤)` over the global functions of `Spec K`.
  let eRing : K ≃+* Γ(Spec (.of K), ⊤) :=
    (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have heRing : ∀ c : K, eRing c = (Scheme.ΓSpecIso (.of K)).inv.hom c := fun c =>
    DFunLike.congr_fun
      (CategoryTheory.Iso.commRingCatIsoToRingEquiv_toRingHom
        (Scheme.ΓSpecIso (.of K)).symm) c
  obtain ⟨b', hb'⟩ : ∃ b' : Module.Basis (Fin r) Γ(Spec (.of K), ⊤) Γ(F, ⊤),
      ∀ a, b' a = β.inv.app ⊤ (b a) := by
    letI : Module Γ(Spec (.of K), ⊤) Γ(G, ⊤) :=
      Module.compHom Γ(G, ⊤) ((X ↘ Spec (.of K)).appTop).hom
    have hscal : ∀ (c : K) (x : Γ(G, ⊤)), eRing c • x = c • x := by
      intro c x
      have he : eRing c = (Scheme.ΓSpecIso (.of K)).inv.hom c := heRing c
      have h1 : ((X ↘ Spec (.of K)).appTop).hom (eRing c) =
          Scheme.Modules.baseRingToGlobalSections K X c := by
        rw [he, Scheme.Modules.baseRingToGlobalSections_apply]
      exact congrArg (fun r : Γ(X, ⊤) => r • x) h1
    let bR : Module.Basis (Fin r) Γ(Spec (.of K), ⊤) Γ(G, ⊤) := b.mapCoeffs eRing hscal
    let eβ : Γ(G, ⊤) ≃ₗ[Γ(Spec (.of K), ⊤)] Γ(F, ⊤) :=
      { toFun := fun x => β.inv.app ⊤ x
        map_add' := fun x y => map_add (β.inv.app ⊤).hom x y
        map_smul' := fun s x => by
          exact map_smul ((Scheme.Modules.sectionsFunctor ⊤).map β.inv).hom s x
        invFun := fun y => β.hom.app ⊤ y
        left_inv := fun x => by
          have h := congrArg (fun φ : (Scheme.Modules.pushforward (X ↘ Spec (.of K))).obj G ⟶
              (Scheme.Modules.pushforward (X ↘ Spec (.of K))).obj G => φ.app ⊤ x) β.inv_hom_id
          simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
            Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h ⊢
          exact h
        right_inv := fun y => by
          have h := congrArg (fun φ : F ⟶ F => φ.app ⊤ y) β.hom_inv_id
          simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
            Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h ⊢
          exact h }
    exact ⟨bR.map eβ, fun a => by
      rw [Module.Basis.map_apply, Module.Basis.mapCoeffs_apply]
      rfl⟩
  -- The ring isomorphism `K ≃ Γ(Spec K, ⊤)` and the induced graded isomorphisms of
  -- polynomial rings.
  let fKΓ : MvPolynomial.homogeneousSubmodule (Fin r) K →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤) :=
    { toRingHom := MvPolynomial.map eRing.toRingHom
      map_mem := fun {n p} h => (MvPolynomial.mem_homogeneousSubmodule n _).2
        (((MvPolynomial.mem_homogeneousSubmodule n p).1 h).map eRing.toRingHom) }
  let gΓK : MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤) →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin r) K :=
    { toRingHom := MvPolynomial.map eRing.symm.toRingHom
      map_mem := fun {n p} h => (MvPolynomial.mem_homogeneousSubmodule n _).2
        (((MvPolynomial.mem_homogeneousSubmodule n p).1 h).map eRing.symm.toRingHom) }
  have hfg : Function.RightInverse gΓK fKΓ := fun p => by
    show MvPolynomial.map eRing.toRingHom (MvPolynomial.map eRing.symm.toRingHom p) = p
    rw [MvPolynomial.map_map]
    have hc : eRing.toRingHom.comp eRing.symm.toRingHom = RingHom.id _ := by
      ext c
      simp
    rw [hc]
    exact MvPolynomial.map_id p
  have hgf : Function.LeftInverse gΓK fKΓ := fun p => by
    show MvPolynomial.map eRing.symm.toRingHom (MvPolynomial.map eRing.toRingHom p) = p
    rw [MvPolynomial.map_map]
    have hc : eRing.symm.toRingHom.comp eRing.toRingHom = RingHom.id _ := by
      ext c
      simp
    rw [hc]
    exact MvPolynomial.map_id p
  have hfKΓ : HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤)) ≤
      HomogeneousIdeal.map fKΓ
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin r) K)) :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective fKΓ hfg.surjective
  have hgΓK : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin r) K) ≤
      HomogeneousIdeal.map gΓK
        (HomogeneousIdeal.irrelevant
          (MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤))) :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective gΓK hgf.surjective
  let transIso : Proj (MvPolynomial.homogeneousSubmodule (Fin r) K) ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤)) :=
    (Proj.mapIso fKΓ gΓK hfg hgf).symm
  have htransinv : transIso.inv = Proj.map fKΓ hfKΓ :=
    Proj.mapIso_hom fKΓ gΓK hfg hgf
  have htranshom : transIso.hom = Proj.map gΓK hgΓK :=
    Proj.mapIso_inv fKΓ gΓK hfg hgf
  have hcoverK : ⨆ i, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin r) K)
      (MvPolynomial.X i) = ⊤ :=
    Proj.iSup_basicOpen_X_eq_top K (Fin r)
  -- The twisting-sheaf comparison for the coefficient transport.
  let stepA : (Scheme.Modules.pullback transIso.inv).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1) ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤)) 1 :=
    (Scheme.Modules.pullbackCongr htransinv).app _ ≪≫
      Proj.pullbackTwistingSheafIso fKΓ hfKΓ (fun i => MvPolynomial.X i)
        (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
          (MvPolynomial.isHomogeneous_X K i)) hcoverK 1
  have hstepA : ∀ a : Fin r, stepA.hom.app ⊤
      (transIso.inv.pullbackSectionsLE
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1) ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) rfl ⊤
          ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) =
      Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤))
        rfl ⊤ ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩ := fun a ↦
    pullbackMapIsoTwistSection fKΓ hfKΓ transIso htransinv (fun i => MvPolynomial.X i)
      (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
        (MvPolynomial.isHomogeneous_X K i)) hcoverK
      (by simp [fKΓ, MvPolynomial.map_X])
  -- The affine comparison and its twisting-sheaf isomorphism.
  let affineIso := HodgeAtoms.affineBundleBasisComparison (Spec (.of K)) F (Fin r) b'
  obtain ⟨α, hα⟩ := affineBundleBasisComparison_o1_section F (Fin r) b'
  let isoRel := HodgeAtoms.Stack.projectiveBundleIsoRelativeProj
    (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf (Spec (.of K)))
  have eqObj : (Scheme.Modules.pullback isoRel.hom).obj
        (twistingSheaf (Spec (.of K)) F 1).obj =
      (HodgeAtoms.Stack.schemeTautologicalO1
        (⟨F, inferInstance⟩ :
          TauCeti.AlgebraicGeometry.QuasicoherentSheaf (Spec (.of K)))).obj :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj _ _).symm
  -- Assemble the comparisons through the abstract composite lemma.
  let Φ' : Proj (MvPolynomial.homogeneousSubmodule (Fin r) K) ≅ F.projectiveBundle :=
    transIso ≪≫ affineIso
  let Φ : Proj (MvPolynomial.homogeneousSubmodule (Fin r) K) ≅
      ProjectiveBundles.projectiveBundle (Spec (.of K)) F :=
    Φ' ≪≫ isoRel
  obtain ⟨τ, hτ⟩ := compositePullbackSection transIso affineIso isoRel stepA α eqObj
  have hover : Φ.hom ≫ projection (Spec (.of K)) F =
      Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin r) K) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K
          ((MvPolynomial.homogeneousSubmodule (Fin r) K) 0))) := by
    have hπ : projection (Spec (.of K)) F =
        (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra (Spec (.of K))).obj
          ⟨F, inferInstance⟩).obj.relativeProjToBase) :=
      TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection_def _ _
    have hisoΓ : (affineOpens_isAffineOpen
          (⟨⊤, isAffineOpen_top (Spec (.of K))⟩ :
            (Spec (.of K)).affineOpens)).isoSpec.inv ≫
          (⊤ : (Spec (.of K)).Opens).ι =
        Spec.map (Scheme.ΓSpecIso (.of K)).inv :=
      IsAffineOpen.fromSpec_top.trans (Scheme.isoSpec_Spec_inv (.of K))
    calc Φ.hom ≫ projection (Spec (.of K)) F
        = transIso.hom ≫ affineIso.hom ≫ F.projectiveBundleπ := by
          rw [hπ]
          exact congrArg (fun f => transIso.hom ≫ affineIso.hom ≫ f)
            (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj_toBase
              (⟨F, inferInstance⟩ :
                TauCeti.AlgebraicGeometry.QuasicoherentSheaf (Spec (.of K))))
      _ = transIso.hom ≫ Proj.toSpecCoeff
            (MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤)) ≫
            (affineOpens_isAffineOpen
              (⟨⊤, isAffineOpen_top (Spec (.of K))⟩ :
                (Spec (.of K)).affineOpens)).isoSpec.inv ≫
              (⊤ : (Spec (.of K)).Opens).ι := by
          rw [show affineIso.hom =
              (HodgeAtoms.affineBundleBasisComparison (Spec (.of K)) F (Fin r) b').hom from rfl,
            HodgeAtoms.affineBundleBasisComparison_hom_comp_projectiveBundleπ]
      _ = Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin r) K) ≫
            Spec.map (CommRingCat.ofHom (algebraMap K
              ((MvPolynomial.homogeneousSubmodule (Fin r) K) 0))) := by
          rw [hisoΓ, htranshom, Proj.toSpecCoeff_def]
          simp only [Category.assoc]
          rw [Proj.map_toSpecZero_assoc]
          simp only [← Spec.map_comp]
          exact congrArg (fun f => Proj.toSpecZero
              (MvPolynomial.homogeneousSubmodule (Fin r) K) ≫ Spec.map f)
            (by
              apply CommRingCat.hom_ext
              apply RingHom.ext
              intro k
              apply Subtype.ext
              simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
                GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap]
              show MvPolynomial.map eRing.symm.toRingHom
                  (MvPolynomial.C ((Scheme.ΓSpecIso (.of K)).inv.hom k)) =
                (MvPolynomial.C k : MvPolynomial (Fin r) K)
              rw [MvPolynomial.map_C, ← heRing]
              simp)
  refine ⟨Φ, hover, τ, fun a ↦ ?_⟩
  have ha := hα a
  rw [hb'] at ha
  exact hτ (hstepA a) ha rfl

end HodgeAtoms
