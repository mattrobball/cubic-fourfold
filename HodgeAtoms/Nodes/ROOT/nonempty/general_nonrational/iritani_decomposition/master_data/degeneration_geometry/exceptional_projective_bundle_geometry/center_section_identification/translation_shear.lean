module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.ProjectiveBundle.Affine.Map
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

/-- The projective shear for a given section `v : O_Z ⟶ N`: an automorphism of `P(N ⊕ O_Z)`
over `Z` fixing the infinity divisor, sending the trivial-summand section to the section
`[v : 1]`. Step of `HodgeAtoms.centerSectionTranslationAutomorphism`. -/
@[blueprint "iritani_center_section_translation_shear"]
theorem HodgeAtoms.centerSectionTranslationShear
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
    ∀ (j : F.projectiveBundle ⟶ G.projectiveBundle),
      (∀ U : Z.affineOpens,
        let q := (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)
        let qU : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(F, U.1) :=
          (q.val.app (Opposite.op U.1)).hom
        ∃ hq : Submodule.span Γ(Z, U.1) (Set.range qU) = ⊤,
          colimit.ι (projectiveBundleGluingData F).functor U ≫ j =
            affineProjectiveBundle.map (RingHom.id Γ(Z, U.1)) qU hq ≫
              colimit.ι (projectiveBundleGluingData G).functor U) →
      ∀ (k : L.projectiveBundle ⟶ G.projectiveBundle),
        (∀ U : Z.affineOpens,
          let q := (MonoidalClosed.pre (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)
          let qU : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(L, U.1) :=
            (q.val.app (Opposite.op U.1)).hom
          ∃ hq : Submodule.span Γ(Z, U.1) (Set.range qU) = ⊤,
            colimit.ι (projectiveBundleGluingData L).functor U ≫ k =
              affineProjectiveBundle.map (RingHom.id Γ(Z, U.1)) qU hq ≫
                colimit.ι (projectiveBundleGluingData G).functor U) →
        (hπL : IsIso L.projectiveBundleπ) →
        ∀ v : (𝟙_ Z.Modules) ⟶ N,
          ∃ u : G.projectiveBundle ≅ G.projectiveBundle,
            u.hom ≫ G.projectiveBundleπ = G.projectiveBundleπ ∧
            j ≫ u.hom = j ∧
            ∃ kv : L.projectiveBundle ⟶ G.projectiveBundle,
              (∀ U : Z.affineOpens,
                let q := (MonoidalClosed.pre
                  (biprod.lift v (𝟙 (𝟙_ Z.Modules)) : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)).app
                    (𝟙_ Z.Modules)
                let qU : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(L, U.1) :=
                  (q.val.app (Opposite.op U.1)).hom
                ∃ hq : Submodule.span Γ(Z, U.1) (Set.range qU) = ⊤,
                  colimit.ι (projectiveBundleGluingData L).functor U ≫ kv =
                    affineProjectiveBundle.map (RingHom.id Γ(Z, U.1)) qU hq ≫
                      colimit.ι (projectiveBundleGluingData G).functor U) ∧
              (inv L.projectiveBundleπ ≫ k) ≫ u.hom = inv L.projectiveBundleπ ≫ kv := by
  extract_lets F L G
  letI := hF
  letI := hL
  letI := hG
  intro j hj k hk hπL v
  -- The shear on `N ⊕ O` and its inverse.
  let e : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶ (N ⊞ 𝟙_ Z.Modules : Z.Modules) :=
    biprod.snd ≫ v ≫ biprod.inl
  let S : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶ (N ⊞ 𝟙_ Z.Modules : Z.Modules) := 𝟙 _ + e
  let T : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶ (N ⊞ 𝟙_ Z.Modules : Z.Modules) := 𝟙 _ - e
  have hee : e ≫ e = 0 := by
    show (biprod.snd ≫ v ≫ biprod.inl) ≫ (biprod.snd ≫ v ≫ biprod.inl) = 0
    simp [CategoryTheory.Category.assoc, biprod.inl_snd]
  have hST : S ≫ T = 𝟙 (N ⊞ 𝟙_ Z.Modules : Z.Modules) := by
    show (𝟙 _ + e) ≫ (𝟙 _ - e) = _
    simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp, Preadditive.comp_sub, CategoryTheory.Category.id_comp,
      CategoryTheory.Category.comp_id, hee, add_zero, sub_zero, zero_add, zero_sub]
    abel
  have hTS : T ≫ S = 𝟙 (N ⊞ 𝟙_ Z.Modules : Z.Modules) := by
    show (𝟙 _ - e) ≫ (𝟙 _ + e) = _
    simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp, Preadditive.comp_sub, CategoryTheory.Category.id_comp,
      CategoryTheory.Category.comp_id, hee, add_zero, sub_zero, zero_add, zero_sub]
    abel
  have hS_inl : biprod.inl ≫ S = biprod.inl := by
    have h0 : biprod.inl ≫ e = 0 := by
      show biprod.inl ≫ (biprod.snd ≫ v ≫ biprod.inl) = 0
      simp [CategoryTheory.Category.assoc, biprod.inl_snd]
    show biprod.inl ≫ (𝟙 _ + e) = _
    rw [Preadditive.comp_add, CategoryTheory.Category.comp_id, h0, add_zero]
  have hS_inr : biprod.inr ≫ S =
      biprod.lift v (𝟙 (𝟙_ Z.Modules)) := by
    have h0 : biprod.inr ≫ e = v ≫ biprod.inl := by
      show biprod.inr ≫ (biprod.snd ≫ v ≫ biprod.inl) = v ≫ biprod.inl
      simp [CategoryTheory.Category.assoc, biprod.inr_snd]
    show biprod.inr ≫ (𝟙 _ + e) = _
    rw [Preadditive.comp_add, CategoryTheory.Category.comp_id, h0]
    apply biprod.hom_ext <;> simp [Preadditive.add_comp]
  -- Dualize the shear.
  let dS : G ⟶ G := (MonoidalClosed.pre S).app (𝟙_ Z.Modules)
  let dT : G ⟶ G := (MonoidalClosed.pre T).app (𝟙_ Z.Modules)
  have hdST : dS ≫ dT = 𝟙 G := by
    have h : MonoidalClosed.pre S ≫ MonoidalClosed.pre T =
        𝟙 (ihom (N ⊞ 𝟙_ Z.Modules : Z.Modules)) := by
      rw [← MonoidalClosed.pre_map, hTS, MonoidalClosed.pre_id]
    exact NatTrans.congr_app h (𝟙_ Z.Modules)
  have hdTS : dT ≫ dS = 𝟙 G := by
    have h : MonoidalClosed.pre T ≫ MonoidalClosed.pre S =
        𝟙 (ihom (N ⊞ 𝟙_ Z.Modules : Z.Modules)) := by
      rw [← MonoidalClosed.pre_map, hST, MonoidalClosed.pre_id]
    exact NatTrans.congr_app h (𝟙_ Z.Modules)
  have hdS_inl : dS ≫ (MonoidalClosed.pre
      (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules) =
      (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules) := by
    have h : MonoidalClosed.pre S ≫ MonoidalClosed.pre
        (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules) =
        MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules) := by
      rw [← MonoidalClosed.pre_map, hS_inl]
    exact NatTrans.congr_app h (𝟙_ Z.Modules)
  have hdS_inr : dS ≫ (MonoidalClosed.pre
      (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules) =
      (MonoidalClosed.pre (biprod.lift v (𝟙 (𝟙_ Z.Modules)) :
        (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules) := by
    have h : MonoidalClosed.pre S ≫ MonoidalClosed.pre
        (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules) =
        MonoidalClosed.pre (biprod.lift v (𝟙 (𝟙_ Z.Modules)) :
          (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules) := by
      rw [← MonoidalClosed.pre_map, hS_inr]
    exact NatTrans.congr_app h (𝟙_ Z.Modules)
  haveI : IsIso dS := ⟨⟨dT, hdST, hdTS⟩⟩
  haveI : IsIso dT := ⟨⟨dS, hdTS, hdST⟩⟩
  -- The dual of the inclusion sending `1` to `(v, 1)` is a split epimorphism.
  let ψlift : G ⟶ L := (MonoidalClosed.pre (biprod.lift v (𝟙 (𝟙_ Z.Modules)) :
    (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)
  have hψlift : Epi ψlift := by
    let sec : L ⟶ G := (MonoidalClosed.pre
      (biprod.snd : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)
    have hsq : sec ≫ ψlift = 𝟙 L := by
      have h : MonoidalClosed.pre
            (biprod.snd : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶ 𝟙_ Z.Modules) ≫
          MonoidalClosed.pre (biprod.lift v (𝟙 (𝟙_ Z.Modules)) :
            (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules) =
          𝟙 (ihom (𝟙_ Z.Modules)) := by
        rw [← MonoidalClosed.pre_map, biprod.lift_snd, MonoidalClosed.pre_id]
      exact NatTrans.congr_app h (𝟙_ Z.Modules)
    exact SplitEpi.epi ⟨sec, hsq⟩
  haveI := hψlift
  -- Pointwise form of a composite of module maps on sections.
  have hpt : ∀ {H1 H2 : Z.Modules} (a : G ⟶ H1) (b : H1 ⟶ H2) (c : G ⟶ H2),
      a ≫ b = c → ∀ (U : Z.affineOpens) (x : Γ(G, U.1)),
      (b.val.app (Opposite.op U.1)).hom ((a.val.app (Opposite.op U.1)).hom x) =
        (c.val.app (Opposite.op U.1)).hom x := by
    intro H1 H2 a b c h U x
    have h2 := congrArg (fun t : G ⟶ H2 => ((t.val.app (Opposite.op U.1)).hom) x) h
    change (b.val.app (Opposite.op U.1)).hom ((a.val.app (Opposite.op U.1)).hom x) =
      (c.val.app (Opposite.op U.1)).hom x at h2
    exact h2
  -- Chart formula for a projective-bundle map along the identity induced by `ψ`.
  have hchart : ∀ (H : Z.Modules) [H.IsQuasicoherent] (ψ : G ⟶ H)
      [Epi ((Scheme.Modules.pullbackId Z).hom.app G ≫ ψ)] (U : Z.affineOpens),
      ∃ hq : Submodule.span Γ(Z, U.1)
          (Set.range ((ψ.val.app (Opposite.op U.1)).hom)) = ⊤,
        colimit.ι (projectiveBundleGluingData H).functor U ≫
            Scheme.Modules.projectiveBundleMap (𝟙 Z) G H
              ((Scheme.Modules.pullbackId Z).hom.app G ≫ ψ) =
          affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              ((ψ.val.app (Opposite.op U.1)).hom) hq ≫
            colimit.ι (projectiveBundleGluingData G).functor U := by
    intro H _ ψ _ U
    obtain ⟨m, hm, hs, hchartU⟩ :=
      Scheme.Modules.projectiveBundleMap_chart (𝟙 Z) G H
        ((Scheme.Modules.pullbackId Z).hom.app G ≫ ψ) U U le_rfl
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
        m s = ((ψ.val.app (Opposite.op (U : Z.Opens))).hom) s := by
      intro s
      have hle : Scheme.Hom.pullbackSectionsLE (𝟙 Z) G
            (U : Z.Opens) (U : Z.Opens) le_rfl s =
          Scheme.Hom.pullbackSections (𝟙 Z) G (U : Z.Opens) s :=
        Scheme.Hom.pullbackSectionsLE_self (𝟙 Z) G (U : Z.Opens) s
      rw [hm s, hle]
      change ((((Scheme.Modules.pullbackId Z).hom.app G ≫ ψ).app
          (U : Z.Opens)))
          (Scheme.Hom.pullbackSections (𝟙 Z) G (U : Z.Opens) s) = _
      simp only [Scheme.Modules.Hom.comp_app]
      have hcomp : (ConcreteCategory.hom
            (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId Z).hom.app G)
              (U : Z.Opens) ≫
              Scheme.Modules.Hom.app ψ (U : Z.Opens)))
          (Scheme.Hom.pullbackSections (𝟙 Z) G (U : Z.Opens) s) =
        (ConcreteCategory.hom (Scheme.Modules.Hom.app ψ (U : Z.Opens)))
          ((ConcreteCategory.hom
              (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId Z).hom.app G)
                (U : Z.Opens)))
            (Scheme.Hom.pullbackSections (𝟙 Z) G (U : Z.Opens) s)) :=
        ConcreteCategory.comp_apply _ _ _
      rw [hcomp, Scheme.Hom.pullbackSections_id]
      rfl
    have hq : Submodule.span Γ(Z, (U : Z.Opens))
        (Set.range ((ψ.val.app (Opposite.op (U : Z.Opens))).hom)) = ⊤ := by
      have hfun : (⇑((ψ.val.app (Opposite.op (U : Z.Opens))).hom) :
          Γ(G, (U : Z.Opens)) → Γ(H, (U : Z.Opens))) = ⇑m := by
        funext s
        exact (hpoint s).symm
      rw [hfun]
      exact hs
    refine ⟨hq, ?_⟩
    have hmap : ∀ (σ : Γ(Z, (U : Z.Opens)) →+* Γ(Z, (U : Z.Opens)))
          (hσ' : σ = RingHom.id Γ(Z, (U : Z.Opens)))
          (m' : Γ(G, (U : Z.Opens)) →ₛₗ[σ] Γ(H, (U : Z.Opens)))
          (hm' : ∀ s, m' s = ((ψ.val.app (Opposite.op (U : Z.Opens))).hom) s)
          (hs' : Submodule.span Γ(Z, (U : Z.Opens)) (Set.range m') = ⊤),
          affineProjectiveBundle.mapHom (CommRingCat.ofHom σ) m' hs' =
            affineProjectiveBundle.map (RingHom.id Γ(Z, (U : Z.Opens)))
              ((ψ.val.app (Opposite.op (U : Z.Opens))).hom) hq := by
      intro σ hσ' m' hm' hs'
      subst hσ'
      have hEq : m' = ((ψ.val.app (Opposite.op (U : Z.Opens))).hom) := by
        ext s
        exact hm' s
      subst hEq
      rfl
    rw [hchartU]
    congr 1
    exact hmap _ hσ m hpoint hs
  -- Composites of affine chart maps from composites of module maps.
  have hcomp : ∀ {H1 H2 : Z.Modules} (a : G ⟶ H1) (b : H1 ⟶ H2) (c : G ⟶ H2),
      a ≫ b = c → ∀ (U : Z.affineOpens)
      (ha : Submodule.span Γ(Z, U.1) (Set.range ((a.val.app (Opposite.op U.1)).hom)) = ⊤)
      (hb : Submodule.span Γ(Z, U.1) (Set.range ((b.val.app (Opposite.op U.1)).hom)) = ⊤)
      (hc : Submodule.span Γ(Z, U.1) (Set.range ((c.val.app (Opposite.op U.1)).hom)) = ⊤),
      affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
          ((b.val.app (Opposite.op U.1)).hom) hb ≫
        affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
          ((a.val.app (Opposite.op U.1)).hom) ha =
      affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
        ((c.val.app (Opposite.op U.1)).hom) hc := by
    intro H1 H2 a b c hab U ha hb hc
    exact (affineProjectiveBundle.map_eq_comp (φ := RingHom.id Γ(Z, U.1))
      (ψ := RingHom.id Γ(Z, U.1)) (χ := RingHom.id Γ(Z, U.1))
      (RingHom.id_comp _).symm _ _ _ (fun x => (hpt a b c hab U x).symm)
      ha hb hc).symm
  -- The induced automorphism.
  let uhom : G.projectiveBundle ⟶ G.projectiveBundle :=
    Scheme.Modules.projectiveBundleMap (𝟙 Z) G G
      ((Scheme.Modules.pullbackId Z).hom.app G ≫ dS)
  let uinv : G.projectiveBundle ⟶ G.projectiveBundle :=
    Scheme.Modules.projectiveBundleMap (𝟙 Z) G G
      ((Scheme.Modules.pullbackId Z).hom.app G ≫ dT)
  let kv : L.projectiveBundle ⟶ G.projectiveBundle :=
    Scheme.Modules.projectiveBundleMap (𝟙 Z) G L
      ((Scheme.Modules.pullbackId Z).hom.app G ≫ ψlift)
  have huπ : uhom ≫ G.projectiveBundleπ = G.projectiveBundleπ := by
    have h := Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ
      (𝟙 Z) G G ((Scheme.Modules.pullbackId Z).hom.app G ≫ dS)
    simpa using h
  have hhom_inv : uhom ≫ uinv = 𝟙 G.projectiveBundle := by
    apply colimit.hom_ext
    intro U
    obtain ⟨hqS, huU⟩ := hchart G dS U
    obtain ⟨hqT, huinvU⟩ := hchart G dT U
    have hσid : ∀ x : Γ(G, U.1), x =
        ((dS.val.app (Opposite.op U.1)).hom) (((dT.val.app (Opposite.op U.1)).hom) x) :=
      fun x => (hpt dT dS (𝟙 G) hdTS U x).symm.trans (by simp)
    have hsub : Submodule.span Γ(Z, U.1)
        (Set.range (LinearMap.id : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(G, U.1))) = ⊤ := by
      simp
    have hcompid :
        affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dS.val.app (Opposite.op U.1)).hom) hqS ≫
          affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dT.val.app (Opposite.op U.1)).hom) hqT =
        affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
          (LinearMap.id : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(G, U.1)) hsub :=
      (affineProjectiveBundle.map_eq_comp (φ := RingHom.id Γ(Z, U.1))
        (ψ := RingHom.id Γ(Z, U.1)) (χ := RingHom.id Γ(Z, U.1))
        (RingHom.id_comp _).symm _ _ _ (fun x => hσid x) hqT hqS hsub).symm
    have hidmap : affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
        (LinearMap.id : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(G, U.1)) hsub =
        𝟙 (affineProjectiveBundle Γ(Z, U.1) Γ(G, U.1)) :=
      affineProjectiveBundle.map_eq_id rfl _ (fun x => rfl) hsub
    have e1 : colimit.ι (projectiveBundleGluingData G).functor U ≫ (uhom ≫ uinv) =
        (colimit.ι (projectiveBundleGluingData G).functor U ≫ uhom) ≫ uinv :=
      (CategoryTheory.Category.assoc _ _ _).symm
    have e2 : (colimit.ι (projectiveBundleGluingData G).functor U ≫ uhom) ≫ uinv =
        (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dS.val.app (Opposite.op U.1)).hom) hqS ≫
          colimit.ι (projectiveBundleGluingData G).functor U) ≫ uinv :=
      congrArg (· ≫ uinv) huU
    have e3 : (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dS.val.app (Opposite.op U.1)).hom) hqS ≫
          colimit.ι (projectiveBundleGluingData G).functor U) ≫ uinv =
        affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dS.val.app (Opposite.op U.1)).hom) hqS ≫
          (colimit.ι (projectiveBundleGluingData G).functor U ≫ uinv) :=
      CategoryTheory.Category.assoc _ _ _
    have e4 : affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dS.val.app (Opposite.op U.1)).hom) hqS ≫
          (colimit.ι (projectiveBundleGluingData G).functor U ≫ uinv) =
        affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dS.val.app (Opposite.op U.1)).hom) hqS ≫
          (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dT.val.app (Opposite.op U.1)).hom) hqT ≫
            (colimit.ι (projectiveBundleGluingData G).functor U :
              (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle)) :=
      congrArg _ huinvU
    have e5 : affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dS.val.app (Opposite.op U.1)).hom) hqS ≫
          (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dT.val.app (Opposite.op U.1)).hom) hqT ≫
            (colimit.ι (projectiveBundleGluingData G).functor U :
              (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle)) =
        (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dS.val.app (Opposite.op U.1)).hom) hqS ≫
          affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dT.val.app (Opposite.op U.1)).hom) hqT) ≫
            (colimit.ι (projectiveBundleGluingData G).functor U :
              (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle) :=
      (CategoryTheory.Category.assoc _ _ _).symm
    have e6 : (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dS.val.app (Opposite.op U.1)).hom) hqS ≫
          affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dT.val.app (Opposite.op U.1)).hom) hqT) ≫
            (colimit.ι (projectiveBundleGluingData G).functor U :
              (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle) =
        colimit.ι (projectiveBundleGluingData G).functor U ≫ 𝟙 G.projectiveBundle :=
      (congrArg (· ≫ (colimit.ι (projectiveBundleGluingData G).functor U :
          (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle))
        hcompid).trans
        ((congrArg (· ≫ (colimit.ι (projectiveBundleGluingData G).functor U :
            (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle))
          hidmap).trans
          ((CategoryTheory.Category.id_comp _).trans
            (CategoryTheory.Category.comp_id _).symm))
    exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))
  have hhinv_hom : uinv ≫ uhom = 𝟙 G.projectiveBundle := by
    apply colimit.hom_ext
    intro U
    obtain ⟨hqS, huU⟩ := hchart G dS U
    obtain ⟨hqT, huinvU⟩ := hchart G dT U
    have hσid : ∀ x : Γ(G, U.1), x =
        ((dT.val.app (Opposite.op U.1)).hom) (((dS.val.app (Opposite.op U.1)).hom) x) :=
      fun x => (hpt dS dT (𝟙 G) hdST U x).symm.trans (by simp)
    have hsub : Submodule.span Γ(Z, U.1)
        (Set.range (LinearMap.id : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(G, U.1))) = ⊤ := by
      simp
    have hcompid :
        affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dT.val.app (Opposite.op U.1)).hom) hqT ≫
          affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dS.val.app (Opposite.op U.1)).hom) hqS =
        affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
          (LinearMap.id : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(G, U.1)) hsub :=
      (affineProjectiveBundle.map_eq_comp (φ := RingHom.id Γ(Z, U.1))
        (ψ := RingHom.id Γ(Z, U.1)) (χ := RingHom.id Γ(Z, U.1))
        (RingHom.id_comp _).symm _ _ _ (fun x => hσid x) hqS hqT hsub).symm
    have hidmap : affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
        (LinearMap.id : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(G, U.1)) hsub =
        𝟙 (affineProjectiveBundle Γ(Z, U.1) Γ(G, U.1)) :=
      affineProjectiveBundle.map_eq_id rfl _ (fun x => rfl) hsub
    have e1 : colimit.ι (projectiveBundleGluingData G).functor U ≫ (uinv ≫ uhom) =
        (colimit.ι (projectiveBundleGluingData G).functor U ≫ uinv) ≫ uhom :=
      (CategoryTheory.Category.assoc _ _ _).symm
    have e2 : (colimit.ι (projectiveBundleGluingData G).functor U ≫ uinv) ≫ uhom =
        (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dT.val.app (Opposite.op U.1)).hom) hqT ≫
          colimit.ι (projectiveBundleGluingData G).functor U) ≫ uhom :=
      congrArg (· ≫ uhom) huinvU
    have e3 : (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dT.val.app (Opposite.op U.1)).hom) hqT ≫
          colimit.ι (projectiveBundleGluingData G).functor U) ≫ uhom =
        affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dT.val.app (Opposite.op U.1)).hom) hqT ≫
          (colimit.ι (projectiveBundleGluingData G).functor U ≫ uhom) :=
      CategoryTheory.Category.assoc _ _ _
    have e4 : affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dT.val.app (Opposite.op U.1)).hom) hqT ≫
          (colimit.ι (projectiveBundleGluingData G).functor U ≫ uhom) =
        affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dT.val.app (Opposite.op U.1)).hom) hqT ≫
          (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dS.val.app (Opposite.op U.1)).hom) hqS ≫
            (colimit.ι (projectiveBundleGluingData G).functor U :
              (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle)) :=
      congrArg _ huU
    have e5 : affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dT.val.app (Opposite.op U.1)).hom) hqT ≫
          (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dS.val.app (Opposite.op U.1)).hom) hqS ≫
            (colimit.ι (projectiveBundleGluingData G).functor U :
              (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle)) =
        (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dT.val.app (Opposite.op U.1)).hom) hqT ≫
          affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dS.val.app (Opposite.op U.1)).hom) hqS) ≫
            (colimit.ι (projectiveBundleGluingData G).functor U :
              (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle) :=
      (CategoryTheory.Category.assoc _ _ _).symm
    have e6 : (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dT.val.app (Opposite.op U.1)).hom) hqT ≫
          affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
            ((dS.val.app (Opposite.op U.1)).hom) hqS) ≫
            (colimit.ι (projectiveBundleGluingData G).functor U :
              (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle) =
        colimit.ι (projectiveBundleGluingData G).functor U ≫ 𝟙 G.projectiveBundle :=
      (congrArg (· ≫ (colimit.ι (projectiveBundleGluingData G).functor U :
          (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle))
        hcompid).trans
        ((congrArg (· ≫ (colimit.ι (projectiveBundleGluingData G).functor U :
            (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle))
          hidmap).trans
          ((CategoryTheory.Category.id_comp _).trans
            (CategoryTheory.Category.comp_id _).symm))
    exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))
  have hjfix : j ≫ uhom = j := by
    apply colimit.hom_ext
    intro U
    obtain ⟨hqF, hjU⟩ := hj U
    obtain ⟨hqS, huU⟩ := hchart G dS U
    have hcompU := hcomp dS
      ((MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules))
      ((MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules))
      hdS_inl U hqS hqF hqF
    have e1 : colimit.ι (projectiveBundleGluingData F).functor U ≫ (j ≫ uhom) =
        (colimit.ι (projectiveBundleGluingData F).functor U ≫ j) ≫ uhom :=
      (CategoryTheory.Category.assoc _ _ _).symm
    have e2 : (colimit.ι (projectiveBundleGluingData F).functor U ≫ j) ≫ uhom =
        (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              (((MonoidalClosed.pre (biprod.inl : N ⟶
                N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)).val.app
                  (Opposite.op U.1)).hom hqF ≫
          colimit.ι (projectiveBundleGluingData G).functor U) ≫ uhom :=
      congrArg (· ≫ uhom) hjU
    have e3 : (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              (((MonoidalClosed.pre (biprod.inl : N ⟶
                N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)).val.app
                  (Opposite.op U.1)).hom hqF ≫
          colimit.ι (projectiveBundleGluingData G).functor U) ≫ uhom =
        affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              (((MonoidalClosed.pre (biprod.inl : N ⟶
                N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)).val.app
                  (Opposite.op U.1)).hom hqF ≫
          (colimit.ι (projectiveBundleGluingData G).functor U ≫ uhom) :=
      CategoryTheory.Category.assoc _ _ _
    have e4 : affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              (((MonoidalClosed.pre (biprod.inl : N ⟶
                N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)).val.app
                  (Opposite.op U.1)).hom hqF ≫
          (colimit.ι (projectiveBundleGluingData G).functor U ≫ uhom) =
        affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              (((MonoidalClosed.pre (biprod.inl : N ⟶
                N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)).val.app
                  (Opposite.op U.1)).hom hqF ≫
          (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              ((dS.val.app (Opposite.op U.1)).hom) hqS ≫
            (colimit.ι (projectiveBundleGluingData G).functor U :
              (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle)) :=
      congrArg _ huU
    have e5 : affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              (((MonoidalClosed.pre (biprod.inl : N ⟶
                N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)).val.app
                  (Opposite.op U.1)).hom hqF ≫
          (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              ((dS.val.app (Opposite.op U.1)).hom) hqS ≫
            (colimit.ι (projectiveBundleGluingData G).functor U :
              (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle)) =
        (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              (((MonoidalClosed.pre (biprod.inl : N ⟶
                N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)).val.app
                  (Opposite.op U.1)).hom hqF ≫
          affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              ((dS.val.app (Opposite.op U.1)).hom) hqS) ≫
            (colimit.ι (projectiveBundleGluingData G).functor U :
              (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle) :=
      (CategoryTheory.Category.assoc _ _ _).symm
    have e6 : (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              (((MonoidalClosed.pre (biprod.inl : N ⟶
                N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)).val.app
                  (Opposite.op U.1)).hom hqF ≫
          affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              ((dS.val.app (Opposite.op U.1)).hom) hqS) ≫
            (colimit.ι (projectiveBundleGluingData G).functor U :
              (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle) =
        colimit.ι (projectiveBundleGluingData F).functor U ≫ j :=
      (congrArg (· ≫ (colimit.ι (projectiveBundleGluingData G).functor U :
              (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle)) hcompU).trans hjU.symm
    exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))
  have hkfix : k ≫ uhom = kv := by
    apply colimit.hom_ext
    intro U
    obtain ⟨hqL, hkU⟩ := hk U
    obtain ⟨hqS, huU⟩ := hchart G dS U
    obtain ⟨hqkv, hkvU⟩ := hchart L ψlift U
    have hcompU := hcomp dS
      ((MonoidalClosed.pre (biprod.inr : (𝟙_ Z.Modules) ⟶
        N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)) ψlift hdS_inr U hqS hqL hqkv
    have e1 : colimit.ι (projectiveBundleGluingData L).functor U ≫ (k ≫ uhom) =
        (colimit.ι (projectiveBundleGluingData L).functor U ≫ k) ≫ uhom :=
      (CategoryTheory.Category.assoc _ _ _).symm
    have e2 : (colimit.ι (projectiveBundleGluingData L).functor U ≫ k) ≫ uhom =
        (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              (((MonoidalClosed.pre (biprod.inr : (𝟙_ Z.Modules) ⟶
                N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)).val.app
                  (Opposite.op U.1)).hom hqL ≫
          colimit.ι (projectiveBundleGluingData G).functor U) ≫ uhom :=
      congrArg (· ≫ uhom) hkU
    have e3 : (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              (((MonoidalClosed.pre (biprod.inr : (𝟙_ Z.Modules) ⟶
                N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)).val.app
                  (Opposite.op U.1)).hom hqL ≫
          colimit.ι (projectiveBundleGluingData G).functor U) ≫ uhom =
        affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              (((MonoidalClosed.pre (biprod.inr : (𝟙_ Z.Modules) ⟶
                N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)).val.app
                  (Opposite.op U.1)).hom hqL ≫
          (colimit.ι (projectiveBundleGluingData G).functor U ≫ uhom) :=
      CategoryTheory.Category.assoc _ _ _
    have e4 : affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              (((MonoidalClosed.pre (biprod.inr : (𝟙_ Z.Modules) ⟶
                N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)).val.app
                  (Opposite.op U.1)).hom hqL ≫
          (colimit.ι (projectiveBundleGluingData G).functor U ≫ uhom) =
        affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              (((MonoidalClosed.pre (biprod.inr : (𝟙_ Z.Modules) ⟶
                N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)).val.app
                  (Opposite.op U.1)).hom hqL ≫
          (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              ((dS.val.app (Opposite.op U.1)).hom) hqS ≫
            (colimit.ι (projectiveBundleGluingData G).functor U :
              (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle)) :=
      congrArg _ huU
    have e5 : affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              (((MonoidalClosed.pre (biprod.inr : (𝟙_ Z.Modules) ⟶
                N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)).val.app
                  (Opposite.op U.1)).hom hqL ≫
          (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              ((dS.val.app (Opposite.op U.1)).hom) hqS ≫
            (colimit.ι (projectiveBundleGluingData G).functor U :
              (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle)) =
        (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              (((MonoidalClosed.pre (biprod.inr : (𝟙_ Z.Modules) ⟶
                N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)).val.app
                  (Opposite.op U.1)).hom hqL ≫
          affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              ((dS.val.app (Opposite.op U.1)).hom) hqS) ≫
            (colimit.ι (projectiveBundleGluingData G).functor U :
              (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle) :=
      (CategoryTheory.Category.assoc _ _ _).symm
    have e6 : (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              (((MonoidalClosed.pre (biprod.inr : (𝟙_ Z.Modules) ⟶
                N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)).val.app
                  (Opposite.op U.1)).hom hqL ≫
          affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              ((dS.val.app (Opposite.op U.1)).hom) hqS) ≫
            (colimit.ι (projectiveBundleGluingData G).functor U :
              (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle) =
        colimit.ι (projectiveBundleGluingData L).functor U ≫ kv :=
      (congrArg (· ≫ (colimit.ι (projectiveBundleGluingData G).functor U :
              (projectiveBundleGluingData G).functor.obj U ⟶ G.projectiveBundle)) hcompU).trans hkvU.symm
    exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))
  refine ⟨⟨uhom, uinv, hhom_inv, hhinv_hom⟩, huπ, hjfix, kv, ?_, ?_⟩
  · intro U
    exact hchart L ψlift U
  · rw [CategoryTheory.Category.assoc, hkfix]
