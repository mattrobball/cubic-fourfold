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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.dual_unit_projective_bundle_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

/-- The section of `P(N ⊕ O_Z)` induced by the trivial summand `O_Z`, together with its
affine-chart description and compatibility with the projection to `Z`. -/
@[blueprint "iritani_center_section_trivial_section"]
theorem HodgeAtoms.centerSectionTrivialSummandSection
    {Z : Scheme.{0}} (N : Z.Modules)
    (hF : (SheafOfModules.dual N).IsQuasicoherent)
    (hL : (SheafOfModules.dual (𝟙_ Z.Modules)).IsQuasicoherent)
    (hG : (SheafOfModules.dual (N ⊞ 𝟙_ Z.Modules : Z.Modules)).IsQuasicoherent) :
    let F : Scheme.Modules _ := SheafOfModules.dual N
    let L : Scheme.Modules _ := SheafOfModules.dual (𝟙_ Z.Modules)
    let G : Scheme.Modules _ := SheafOfModules.dual (N ⊞ 𝟙_ Z.Modules : Z.Modules)
    letI := hF
    letI := hL
    letI := hG
  ∃ k : L.projectiveBundle ⟶ G.projectiveBundle,
    (∀ U : Z.affineOpens,
      let q := (MonoidalClosed.pre (biprod.inr : (𝟙_ Z.Modules) ⟶ (N ⊞ 𝟙_ Z.Modules : Z.Modules))).app (𝟙_ Z.Modules)
      let qU : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(L, U.1) :=
        (q.val.app (Opposite.op U.1)).hom
      ∃ hq : Submodule.span Γ(Z, U) (Set.range qU) = ⊤,
        colimit.ι (projectiveBundleGluingData L).functor U ≫ k =
          affineProjectiveBundle.map (RingHom.id Γ(Z, U)) qU hq ≫
            colimit.ι (projectiveBundleGluingData G).functor U) ∧
    k ≫ G.projectiveBundleπ = L.projectiveBundleπ ∧
    IsIso L.projectiveBundleπ := by
  extract_lets F L G
  letI := hF
  letI := hL
  letI := hG
  let q : G ⟶ L := (MonoidalClosed.pre (biprod.inr : (𝟙_ Z.Modules) ⟶ (N ⊞ 𝟙_ Z.Modules : Z.Modules))).app (𝟙_ Z.Modules)
  let sec : L ⟶ G := (MonoidalClosed.pre (biprod.snd : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)
  have hsq : sec ≫ q = 𝟙 L := by
    have h : MonoidalClosed.pre (biprod.snd : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶ 𝟙_ Z.Modules) ≫
        MonoidalClosed.pre (biprod.inr : (𝟙_ Z.Modules) ⟶ (N ⊞ 𝟙_ Z.Modules : Z.Modules)) = 𝟙 (ihom (𝟙_ Z.Modules)) := by
      rw [← MonoidalClosed.pre_map, biprod.inr_snd, MonoidalClosed.pre_id]
    exact NatTrans.congr_app h (𝟙_ Z.Modules)
  haveI : Epi q := SplitEpi.epi ⟨sec, hsq⟩
  let φ : (Scheme.Modules.pullback (𝟙 Z)).obj G ⟶ L :=
    (Scheme.Modules.pullbackId Z).hom.app G ≫ q
  haveI : Epi φ := inferInstanceAs
    (Epi ((Scheme.Modules.pullbackId Z).hom.app G ≫ q))
  let k : L.projectiveBundle ⟶ G.projectiveBundle :=
    Scheme.Modules.projectiveBundleMap (𝟙 Z) G L φ
  have hk_chart : ∀ U : Z.affineOpens,
      let q := (MonoidalClosed.pre (biprod.inr : (𝟙_ Z.Modules) ⟶ (N ⊞ 𝟙_ Z.Modules : Z.Modules))).app (𝟙_ Z.Modules)
      let qU : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(L, U.1) :=
        (q.val.app (Opposite.op U.1)).hom
      ∃ hq : Submodule.span Γ(Z, U) (Set.range qU) = ⊤,
        colimit.ι (projectiveBundleGluingData L).functor U ≫ k =
          affineProjectiveBundle.map (RingHom.id Γ(Z, U)) qU hq ≫
            colimit.ι (projectiveBundleGluingData G).functor U := by
    intro U
    obtain ⟨m, hm, hs, hchart⟩ :=
      Scheme.Modules.projectiveBundleMap_chart (𝟙 Z) G L φ U U le_rfl
    have hσ : (Z.presheaf.map
        (homOfLE (le_rfl : (U : Z.Opens) ≤
          (𝟙 Z : Z ⟶ Z) ⁻¹ᵁ (U : Z.Opens))).op).hom.comp
        (Scheme.Hom.app (𝟙 Z) (U : Z.Opens)).hom =
        RingHom.id Γ(Z, (U : Z.Opens)) := by
      have hpre : Z.presheaf.map
          (homOfLE (le_rfl : (U : Z.Opens) ≤
            (𝟙 Z : Z ⟶ Z) ⁻¹ᵁ (U : Z.Opens))).op = 𝟙 _ := by
        have hmorph : (homOfLE (le_rfl : (U : Z.Opens) ≤
            (𝟙 Z : Z ⟶ Z) ⁻¹ᵁ (U : Z.Opens))).op = 𝟙 _ :=
          Subsingleton.elim _ _
        rw [hmorph]
        exact CategoryTheory.Functor.map_id _ _
      rw [hpre, Scheme.Hom.id_app, CommRingCat.hom_id]
      ext x
      rfl
    have hpoint : ∀ s : Γ(G, (U : Z.Opens)),
        m s = ((q.val.app (Opposite.op (U : Z.Opens))).hom) s := by
      intro s
      have hle : Scheme.Hom.pullbackSectionsLE (𝟙 Z) G
            (U : Z.Opens) (U : Z.Opens) le_rfl s =
          Scheme.Hom.pullbackSections (𝟙 Z) G (U : Z.Opens) s :=
        Scheme.Hom.pullbackSectionsLE_self (𝟙 Z) G (U : Z.Opens) s
      rw [hm s, hle]
      change (((Scheme.Modules.pullbackId Z).hom.app G ≫ q).app
          (U : Z.Opens))
          (Scheme.Hom.pullbackSections (𝟙 Z) G (U : Z.Opens) s) = _
      simp only [Scheme.Modules.Hom.comp_app]
      have hcomp : (ConcreteCategory.hom
            (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId Z).hom.app G)
              (U : Z.Opens) ≫
              Scheme.Modules.Hom.app q (U : Z.Opens)))
          (Scheme.Hom.pullbackSections (𝟙 Z) G (U : Z.Opens) s) =
        (ConcreteCategory.hom (Scheme.Modules.Hom.app q (U : Z.Opens)))
          ((ConcreteCategory.hom
              (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId Z).hom.app G)
                (U : Z.Opens)))
            (Scheme.Hom.pullbackSections (𝟙 Z) G (U : Z.Opens) s)) :=
        ConcreteCategory.comp_apply _ _ _
      rw [hcomp, Scheme.Hom.pullbackSections_id]
      rfl
    have hq : Submodule.span Γ(Z, (U : Z.Opens))
        (Set.range ((q.val.app (Opposite.op (U : Z.Opens))).hom)) = ⊤ := by
      have hfun : (⇑((q.val.app (Opposite.op (U : Z.Opens))).hom) :
          Γ(G, (U : Z.Opens)) → Γ(L, (U : Z.Opens))) = ⇑m := by
        funext s
        exact (hpoint s).symm
      rw [hfun]
      exact hs
    refine ⟨hq, ?_⟩
    have hmap : ∀ (σ : Γ(Z, (U : Z.Opens)) →+*
          Γ(Z, (U : Z.Opens)))
        (hσ' : σ = RingHom.id Γ(Z, (U : Z.Opens)))
        (m' : Γ(G, (U : Z.Opens)) →ₛₗ[σ] Γ(L, (U : Z.Opens)))
        (hm' : ∀ s, m' s = ((q.val.app (Opposite.op (U : Z.Opens))).hom) s)
        (hs' : Submodule.span Γ(Z, (U : Z.Opens)) (Set.range m') = ⊤),
        affineProjectiveBundle.mapHom (CommRingCat.ofHom σ) m' hs' =
          affineProjectiveBundle.map (RingHom.id Γ(Z, (U : Z.Opens)))
            ((q.val.app (Opposite.op (U : Z.Opens))).hom) hq := by
      intro σ hσ' m' hm' hs'
      subst hσ'
      have hEq : m' = ((q.val.app (Opposite.op (U : Z.Opens))).hom) := by
        ext s
        exact hm' s
      subst hEq
      rfl
    rw [hchart]
    congr 1
    exact hmap _ hσ m hpoint hs
  have hk_over : k ≫ G.projectiveBundleπ = L.projectiveBundleπ := by
    have h := AlgebraicGeometry.Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ
      (𝟙 Z) G L φ
    simpa using h
  have hIsoL : IsIso L.projectiveBundleπ :=
    HodgeAtoms.dualUnit_projectiveBundlePi_isIso
  refine ⟨k, hk_chart, hk_over, hIsoL⟩
