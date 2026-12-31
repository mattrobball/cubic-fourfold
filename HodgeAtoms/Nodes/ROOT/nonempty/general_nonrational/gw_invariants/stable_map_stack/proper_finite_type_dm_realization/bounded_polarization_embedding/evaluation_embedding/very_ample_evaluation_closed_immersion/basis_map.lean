module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.free_bundle_fibre_iso.section_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.free_bundle_fibre_iso.map_iso_twist_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.free_bundle_fibre_iso.affine_o1_section
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

open ProjectiveBundles.projectiveBundle

universe u

namespace HodgeAtoms

/-- A basis, transported along β, identifies the fibre bundle with projective space
and its tautological sections with the coordinates, in arbitrary universe `u`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.basis_map"]
theorem freeBundleFibreIsoU (K : Type u) [Field K] (r : ℕ)
    {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (F : (Spec (.of K)).Modules) [F.IsQuasicoherent] (G : X.Modules)
    (β : F ≅ (Scheme.Modules.pushforward (X ↘ Spec (.of K))).obj G)
    (b : Module.Basis (Fin r) K Γ(G, ⊤)) :
    ∃ Φ : Proj (MvPolynomial.homogeneousSubmodule (Fin r) K) ≅
        ProjectiveBundles.projectiveBundle (Spec (.of K)) F,
      Φ.hom ≫ projection (Spec (.of K)) F =
        Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin r) K) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K
            ((MvPolynomial.homogeneousSubmodule (Fin r) K) 0))) ∧
      ∃ τ : (Scheme.Modules.pullback Φ.inv).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1) ≅
        (twistingSheaf (Spec (.of K)) F 1).obj,
        ∀ a : Fin r, τ.hom.app ⊤
          (Φ.inv.pullbackSectionsLE
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1) ⊤ ⊤ (by simp)
            (Proj.toTwistingSheaf _ (n := 1) (j := 1) rfl ⊤
              ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) =
          (universalQuotient (Spec (.of K)) F).app ⊤
            ((projection (Spec (.of K)) F).pullbackSectionsLE F ⊤ ⊤ (by simp)
              (β.inv.app ⊤ (b a))) := by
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
  -- The ring isomorphism `K ≃ Γ(Spec K, ⊤)` and the induced graded isomorphisms.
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
        (HomogeneousIdeal.irrelevant
          (MvPolynomial.homogeneousSubmodule (Fin r) K)) :=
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
    Proj.iSup_basicOpen_eq_top _ MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin r) K).le
  have hcoverΓ : ⨆ i, Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤))
      (MvPolynomial.X i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top _ MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin r) Γ(Spec (.of K), ⊤)).le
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
  -- Lift the index type to universe `u` for the affine comparison.
  let b'U : Module.Basis (ULift.{u} (Fin r)) Γ(Spec (.of K), ⊤) Γ(F, ⊤) :=
    b'.reindex Equiv.ulift.symm
  have hb'U : ∀ a : Fin r, b'U (ULift.up a) = b' a := fun a => by
    rw [Module.Basis.reindex_apply]
    rfl
  let Fup : MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤) →+*ᵍ
      MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin r)) Γ(Spec (.of K), ⊤) :=
    { toRingHom := (MvPolynomial.rename ULift.up).toRingHom
      map_mem := by
        intro d x hx
        rw [MvPolynomial.mem_homogeneousSubmodule] at hx ⊢
        exact hx.rename_isHomogeneous }
  let Fdown : MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin r)) Γ(Spec (.of K), ⊤) →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤) :=
    { toRingHom := (MvPolynomial.rename ULift.down).toRingHom
      map_mem := by
        intro d x hx
        rw [MvPolynomial.mem_homogeneousSubmodule] at hx ⊢
        exact hx.rename_isHomogeneous }
  have hupdown : (ULift.up ∘ ULift.down :
      ULift.{u} (Fin r) → ULift.{u} (Fin r)) = id :=
    funext fun ⟨a⟩ ↦ rfl
  have hdownup : (ULift.down ∘ ULift.up : Fin r → Fin r) = id :=
    funext fun a ↦ rfl
  have hFG : Function.RightInverse Fdown Fup := by
    intro x
    show MvPolynomial.rename ULift.up (MvPolynomial.rename ULift.down x) = x
    rw [MvPolynomial.rename_rename, hupdown]
    simp
  have hGF : Function.LeftInverse Fdown Fup := by
    intro x
    show MvPolynomial.rename ULift.down (MvPolynomial.rename ULift.up x) = x
    rw [MvPolynomial.rename_rename, hdownup]
    simp
  have hFup : HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin r)) Γ(Spec (.of K), ⊤)) ≤
      HomogeneousIdeal.map Fup
        (HomogeneousIdeal.irrelevant
          (MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤))) :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective Fup hFG.surjective
  have hFdown : HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤)) ≤
      HomogeneousIdeal.map Fdown
        (HomogeneousIdeal.irrelevant
          (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin r)) Γ(Spec (.of K), ⊤))) :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective Fdown hGF.surjective
  let isoR : Proj (MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤)) ≅
      Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin r)) Γ(Spec (.of K), ⊤)) :=
    (Proj.mapIso Fup Fdown hFG hGF).symm
  have hisoRinv : isoR.inv = Proj.map Fup hFup :=
    Proj.mapIso_hom Fup Fdown hFG hGF
  have hisoRhom : isoR.hom = Proj.map Fdown hFdown :=
    Proj.mapIso_inv Fup Fdown hFG hGF
  let stepAup : (Scheme.Modules.pullback isoR.inv).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤)) 1) ≅
      Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin r)) Γ(Spec (.of K), ⊤)) 1 :=
    (Scheme.Modules.pullbackCongr hisoRinv).app _ ≪≫
      Proj.pullbackTwistingSheafIso Fup hFup (fun i => MvPolynomial.X i)
        (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
          (MvPolynomial.isHomogeneous_X _ i)) hcoverΓ 1
  have hstepAup : ∀ a : Fin r, stepAup.hom.app ⊤
      (isoR.inv.pullbackSectionsLE
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤)) 1)
        ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤))
          rfl ⊤ ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)) =
      Proj.toTwistingSheaf
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin r)) Γ(Spec (.of K), ⊤))
        rfl ⊤ ⟨MvPolynomial.X (ULift.up a), MvPolynomial.isHomogeneous_X _ _⟩ := fun a ↦
    pullbackMapIsoTwistSection Fup hFup isoR hisoRinv (fun i => MvPolynomial.X i)
      (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
        (MvPolynomial.isHomogeneous_X _ i)) hcoverΓ
      (by simp [Fup, MvPolynomial.rename_X])
  -- The combined coefficient-and-index transport.
  let transC : Proj (MvPolynomial.homogeneousSubmodule (Fin r) K) ≅
      Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin r)) Γ(Spec (.of K), ⊤)) :=
    transIso ≪≫ isoR
  have htransCinv : transC.inv = isoR.inv ≫ transIso.inv := rfl
  let stepAC : (Scheme.Modules.pullback transC.inv).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1) ≅
      Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin r)) Γ(Spec (.of K), ⊤)) 1 :=
    (Scheme.Modules.pullbackCongr htransCinv).app _ ≪≫
      (Scheme.Modules.pullbackComp isoR.inv transIso.inv).symm.app _ ≪≫
      (Scheme.Modules.pullback isoR.inv).mapIso stepA ≪≫ stepAup
  have hstepAC : ∀ a : Fin r, stepAC.hom.app ⊤
      (transC.inv.pullbackSectionsLE
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1) ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) rfl ⊤
          ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) =
      Proj.toTwistingSheaf
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin r)) Γ(Spec (.of K), ⊤))
        rfl ⊤ ⟨MvPolynomial.X (ULift.up a), MvPolynomial.isHomogeneous_X _ _⟩ := by
    intro a
    set w : Γ(Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1, ⊤) :=
      Proj.toTwistingSheaf _ rfl ⊤ ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩ with hw
    have hcompStep : ((Scheme.Modules.pullbackComp isoR.inv transIso.inv).symm.app
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1)).hom.app ⊤
        ((isoR.inv ≫ transIso.inv).pullbackSectionsLE
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1) ⊤ ⊤ (by simp) w) =
        isoR.inv.pullbackSectionsLE
          ((Scheme.Modules.pullback transIso.inv).obj
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1)) ⊤ ⊤ (by simp)
          (transIso.inv.pullbackSectionsLE
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1) ⊤ ⊤ (by simp) w) :=
      Scheme.Hom.pullbackSectionsLE_comp transIso.inv _ ⊤ isoR.inv ⊤ (by simp) (by simp) w
    have hnatStep : ((Scheme.Modules.pullback isoR.inv).mapIso stepA).hom.app ⊤
        (isoR.inv.pullbackSectionsLE
          ((Scheme.Modules.pullback transIso.inv).obj
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1)) ⊤ ⊤ (by simp)
          (transIso.inv.pullbackSectionsLE
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1) ⊤ ⊤ (by simp) w)) =
        isoR.inv.pullbackSectionsLE
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤)) 1)
          ⊤ ⊤ (by simp)
          (stepA.hom.app ⊤ (transIso.inv.pullbackSectionsLE
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1) ⊤ ⊤ (by simp) w)) :=
      Scheme.Hom.pullbackSectionsLE_naturality isoR.inv _ ⊤ ⊤ (by simp) stepA.hom _
    calc stepAC.hom.app ⊤ (transC.inv.pullbackSectionsLE _ ⊤ ⊤ (by simp) w)
        = stepAup.hom.app ⊤ (((Scheme.Modules.pullback isoR.inv).mapIso stepA).hom.app ⊤
            (isoR.inv.pullbackSectionsLE _ ⊤ ⊤ (by simp)
              (transIso.inv.pullbackSectionsLE _ ⊤ ⊤ (by simp) w))) := by
          simp only [stepAC, Iso.trans_hom, Scheme.Modules.Hom.comp_app,
            ConcreteCategory.comp_apply, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
            Scheme.Hom.pullbackSectionsLE_congr transC.inv
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1) ⊤ ⊤ (by simp)
              htransCinv w]
          exact congrArg _ (congrArg _ hcompStep)
      _ = stepAup.hom.app ⊤ (isoR.inv.pullbackSectionsLE _ ⊤ ⊤ (by simp)
            (Proj.toTwistingSheaf _ rfl ⊤ ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)) :=
          congrArg _ (hnatStep.trans (congrArg _ (hstepA a)))
      _ = Proj.toTwistingSheaf _ rfl ⊤ ⟨MvPolynomial.X (ULift.up a),
            MvPolynomial.isHomogeneous_X _ _⟩ := hstepAup a
  -- The affine comparison at the lifted index type and its twisting isomorphism.
  let affineIsoU := HodgeAtoms.affineBundleBasisComparison (Spec (.of K)) F
    (ULift.{u} (Fin r)) b'U
  obtain ⟨α, hα⟩ := affineBundleBasisComparison_o1_section F (ULift.{u} (Fin r)) b'U
  let isoRel := HodgeAtoms.Stack.projectiveBundleIsoRelativeProj
    (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf (Spec (.of K)))
  have eqObj : (Scheme.Modules.pullback isoRel.hom).obj
        (twistingSheaf (Spec (.of K)) F 1).obj =
      (HodgeAtoms.Stack.schemeTautologicalO1
        (⟨F, inferInstance⟩ :
          TauCeti.AlgebraicGeometry.QuasicoherentSheaf (Spec (.of K)))).obj :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj _ _).symm
  let Φ' : Proj (MvPolynomial.homogeneousSubmodule (Fin r) K) ≅ F.projectiveBundle :=
    transC ≪≫ affineIsoU
  let Φ : Proj (MvPolynomial.homogeneousSubmodule (Fin r) K) ≅
      ProjectiveBundles.projectiveBundle (Spec (.of K)) F :=
    Φ' ≪≫ isoRel
  obtain ⟨τ, hτ⟩ := compositePullbackSection transC affineIsoU isoRel stepAC α eqObj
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
    have hconstR : ∀ c : Γ(Spec (.of K), ⊤),
        Fdown.gradedZeroRingHom (algebraMap Γ(Spec (.of K), ⊤)
          (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin r)) Γ(Spec (.of K), ⊤) 0) c) =
        algebraMap Γ(Spec (.of K), ⊤)
          (MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤) 0) c := by
      intro c
      apply Subtype.ext
      simp only [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
        MvPolynomial.algebraMap_eq]
      show MvPolynomial.rename ULift.down (MvPolynomial.C c) = MvPolynomial.C c
      rw [MvPolynomial.rename_C]
    have hmid : transC.hom ≫ Proj.toSpecCoeff
          (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin r)) Γ(Spec (.of K), ⊤)) =
        transIso.hom ≫ Proj.toSpecCoeff
          (MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤)) := by
      rw [show transC.hom = transIso.hom ≫ isoR.hom from rfl, Category.assoc, hisoRhom]
      exact congrArg (transIso.hom ≫ ·) (Proj.map_toSpecCoeff _ Fdown hFdown hconstR)
    calc Φ.hom ≫ projection (Spec (.of K)) F
        = transC.hom ≫ affineIsoU.hom ≫ F.projectiveBundleπ := by
          rw [hπ]
          exact congrArg (fun f => transC.hom ≫ affineIsoU.hom ≫ f)
            (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj_toBase
              (⟨F, inferInstance⟩ :
                TauCeti.AlgebraicGeometry.QuasicoherentSheaf (Spec (.of K))))
      _ = transC.hom ≫ Proj.toSpecCoeff
            (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin r)) Γ(Spec (.of K), ⊤)) ≫
            (affineOpens_isAffineOpen
              (⟨⊤, isAffineOpen_top (Spec (.of K))⟩ :
                (Spec (.of K)).affineOpens)).isoSpec.inv ≫
              (⊤ : (Spec (.of K)).Opens).ι := by
          rw [show affineIsoU.hom =
              (HodgeAtoms.affineBundleBasisComparison (Spec (.of K)) F
                (ULift.{u} (Fin r)) b'U).hom from rfl,
            HodgeAtoms.affineBundleBasisComparison_hom_comp_projectiveBundleπ]
      _ = transIso.hom ≫ Proj.toSpecCoeff
            (MvPolynomial.homogeneousSubmodule (Fin r) Γ(Spec (.of K), ⊤)) ≫
            (affineOpens_isAffineOpen
              (⟨⊤, isAffineOpen_top (Spec (.of K))⟩ :
                (Spec (.of K)).affineOpens)).isoSpec.inv ≫
            (⊤ : (Spec (.of K)).Opens).ι := by
          simp only [← Category.assoc, hmid]
      _ = Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin r) K) ≫
            Spec.map (CommRingCat.ofHom (algebraMap K
              ((MvPolynomial.homogeneousSubmodule (Fin r) K) 0))) := by
          rw [hisoΓ, htranshom, Proj.toSpecCoeff_def, Category.assoc, Proj.map_toSpecZero_assoc]
          simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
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
  have ha := hα (ULift.up a)
  rw [hb'U, hb'] at ha
  exact hτ (hstepAC a) ha rfl

end HodgeAtoms
