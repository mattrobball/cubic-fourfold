module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Biprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2.epi_projective_map_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

/-- Canonical form of the boundary inclusion: the map is the projective-bundle
map of `φ = (pullbackId).hom.app G ≫ q`, and on every affine chart it is the
affine projective-bundle map of the transpose `qU` over the identity ring map. -/
theorem HodgeAtoms.deformation_exceptional_bundle_boundary_map_canonical
    {Z : Scheme.{0}} (N : Z.Modules)
    (hF : (SheafOfModules.dual N).IsQuasicoherent)
    (hG : (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))).IsQuasicoherent)
    [hφ : Epi ((Scheme.Modules.pullbackId Z).hom.app
        (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))) ≫
      (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app
        (𝟙_ Z.Modules))] :
    letI := hF
    letI := hG
    ∃ j : Scheme.Modules.projectiveBundle (SheafOfModules.dual N) ⟶
        Scheme.Modules.projectiveBundle
          (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))),
      IsClosedImmersion j ∧
      j ≫ Scheme.Modules.projectiveBundleπ
          (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))) =
        Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N) ∧
      j = @Scheme.Modules.projectiveBundleMap _ _ (𝟙 Z) _ _ hG hF _ hφ ∧
      ∀ U : Z.affineOpens,
        let F : Z.Modules := SheafOfModules.dual N
        let G : Z.Modules := SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))
        let q := (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app
          (𝟙_ Z.Modules)
        let qU : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(F, U.1) :=
          (q.val.app (Opposite.op U.1)).hom
        ∃ hq : Submodule.span Γ(Z, U) (Set.range qU) = ⊤,
          colimit.ι (projectiveBundleGluingData F).functor U ≫ j =
            affineProjectiveBundle.map (RingHom.id Γ(Z, U)) qU hq ≫
              colimit.ι (projectiveBundleGluingData G).functor U := by
  let F : Z.Modules := SheafOfModules.dual N
  let G : Z.Modules := SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))
  haveI : F.IsQuasicoherent := hF
  haveI : G.IsQuasicoherent := hG
  let q : G ⟶ F :=
    (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)
  let φ : (Scheme.Modules.pullback (𝟙 Z)).obj G ⟶ F :=
    (Scheme.Modules.pullbackId Z).hom.app G ≫ q
  haveI : Epi φ := inferInstanceAs
    (Epi ((Scheme.Modules.pullbackId Z).hom.app
        (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))) ≫
      (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app
        (𝟙_ Z.Modules)))
  let j : F.projectiveBundle ⟶ G.projectiveBundle :=
    Scheme.Modules.projectiveBundleMap (𝟙 Z) G F φ
  have hjclosed : IsClosedImmersion j :=
    Scheme.Modules.projectiveBundleMap_id_isClosedImmersion_of_epi G F φ
  have hπ : j ≫ G.projectiveBundleπ = F.projectiveBundleπ ≫ 𝟙 Z := by
    let hle (U : Z.affineOpens) : (U : Z.Opens) ≤ (𝟙 Z : Z ⟶ Z) ⁻¹ᵁ U := le_rfl
    let ρ (U : Z.affineOpens) : Γ(Z, (U : Z.Opens)) ⟶ Γ(Z, (U : Z.Opens)) :=
      (𝟙 Z : Z ⟶ Z).appLE U U (hle U)
    have hg :
        (j ≫ G.projectiveBundleπ = F.projectiveBundleπ ≫ 𝟙 Z) ∧
        ∀ U : Z.affineOpens,
          ∃ (m : Γ(G, (U : Z.Opens)) →ₛₗ[(ρ U).hom] Γ(F, (U : Z.Opens)))
            (hs : Submodule.span (Γ(Z, (U : Z.Opens))) (Set.range m) = ⊤),
            colimit.ι (projectiveBundleGluingData F).functor U ≫ j =
              affineProjectiveBundle.mapHom (ρ U) m hs ≫
                colimit.ι (projectiveBundleGluingData G).functor U := by
      dsimp only [j, Scheme.Modules.projectiveBundleMap]
      generalize_proofs (config := { maxDepth := 0 }) _ _ _ _ hex
      have h := Classical.choose_spec hex
      exact ⟨h.1, fun U => ⟨_, h.2 U U (hle U)⟩⟩
    exact hg.1
  have haffine : ∀ U : Z.affineOpens,
      ∃ hq : Submodule.span Γ(Z, (U : Z.Opens))
          (Set.range ((q.val.app (Opposite.op (U : Z.Opens))).hom)) = ⊤,
        colimit.ι (projectiveBundleGluingData F).functor U ≫ j =
          affineProjectiveBundle.map (RingHom.id Γ(Z, (U : Z.Opens)))
            ((q.val.app (Opposite.op (U : Z.Opens))).hom) hq ≫
            colimit.ι (projectiveBundleGluingData G).functor U := by
    intro U
    obtain ⟨m, hm, hs, hchart⟩ :=
      Scheme.Modules.projectiveBundleMap_chart (𝟙 Z) G F φ U U le_rfl
    have hσ : (Z.presheaf.map
        (homOfLE (le_rfl : (U : Z.Opens) ≤ (𝟙 Z : Z ⟶ Z) ⁻¹ᵁ (U : Z.Opens))).op).hom.comp
        (Scheme.Hom.app (𝟙 Z) (U : Z.Opens)).hom =
        RingHom.id Γ(Z, (U : Z.Opens)) := by
      have hpre : Z.presheaf.map
          (homOfLE (le_rfl : (U : Z.Opens) ≤ (𝟙 Z : Z ⟶ Z) ⁻¹ᵁ (U : Z.Opens))).op = 𝟙 _ := by
        have hmorph : (homOfLE (le_rfl : (U : Z.Opens) ≤
            (𝟙 Z : Z ⟶ Z) ⁻¹ᵁ (U : Z.Opens))).op = 𝟙 _ := Subsingleton.elim _ _
        rw [hmorph]
        exact CategoryTheory.Functor.map_id _ _
      rw [hpre, Scheme.Hom.id_app, CommRingCat.hom_id]
      ext x
      rfl
    have hpoint : ∀ s : Γ(G, (U : Z.Opens)),
        m s = ((q.val.app (Opposite.op (U : Z.Opens))).hom) s := by
      intro s
      have hle : Scheme.Hom.pullbackSectionsLE (𝟙 Z) G (U : Z.Opens) (U : Z.Opens) le_rfl s =
          Scheme.Hom.pullbackSections (𝟙 Z) G (U : Z.Opens) s :=
        Scheme.Hom.pullbackSectionsLE_self (𝟙 Z) G (U : Z.Opens) s
      rw [hm s, hle]
      change (((Scheme.Modules.pullbackId Z).hom.app G ≫ q).app (U : Z.Opens))
          (Scheme.Hom.pullbackSections (𝟙 Z) G (U : Z.Opens) s) = _
      simp only [Scheme.Modules.Hom.comp_app]
      have hcomp : (ConcreteCategory.hom
            (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId Z).hom.app G) (U : Z.Opens) ≫
              Scheme.Modules.Hom.app q (U : Z.Opens)))
          (Scheme.Hom.pullbackSections (𝟙 Z) G (U : Z.Opens) s) =
        (ConcreteCategory.hom (Scheme.Modules.Hom.app q (U : Z.Opens)))
          ((ConcreteCategory.hom
              (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId Z).hom.app G) (U : Z.Opens)))
            (Scheme.Hom.pullbackSections (𝟙 Z) G (U : Z.Opens) s)) :=
        ConcreteCategory.comp_apply _ _ _
      rw [hcomp, Scheme.Hom.pullbackSections_id]
      rfl
    have hq : Submodule.span Γ(Z, (U : Z.Opens))
        (Set.range ((q.val.app (Opposite.op (U : Z.Opens))).hom)) = ⊤ := by
      have hfun : (⇑((q.val.app (Opposite.op (U : Z.Opens))).hom) :
          Γ(G, (U : Z.Opens)) → Γ(F, (U : Z.Opens))) = ⇑m := by
        funext s
        exact (hpoint s).symm
      rw [hfun]
      exact hs
    refine ⟨hq, ?_⟩
    have hmap : ∀ (σ : Γ(Z, (U : Z.Opens)) →+* Γ(Z, (U : Z.Opens)))
        (hσ' : σ = RingHom.id Γ(Z, (U : Z.Opens)))
        (m' : Γ(G, (U : Z.Opens)) →ₛₗ[σ] Γ(F, (U : Z.Opens)))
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
  refine ⟨j, hjclosed, hπ.trans (Category.comp_id _), rfl, ?_⟩
  intro U
  exact haffine U

/-- The boundary inclusion for the deformation exceptional bundle.

For a module `N` on a scheme `Z` whose duals `F = dual N` and
`G = dual (N ⊞ O_Z)` are quasi-coherent, the transpose `q` of the first
summand inclusion `biprod.inl : N ⟶ N ⊞ O_Z` is a split epimorphism `G ⟶ F`,
split by the transpose of `biprod.fst`.  The canonical projective-bundle map
of `q` over the identity is therefore a closed immersion
`j : P(F) ⟶ P(G)` lying over `Z`, and `j` is that canonical map:
`j = projectiveBundleMap (𝟙 Z) G F φ` for
`φ = (pullbackId Z).hom.app G ≫ q`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.boundary_map"]
theorem HodgeAtoms.deformation_exceptional_bundle_boundary_map
    {Z : Scheme.{0}} (N : Z.Modules)
    (hF : (SheafOfModules.dual N).IsQuasicoherent)
    (hG : (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))).IsQuasicoherent) :
    letI := hF
    letI := hG
    ∃ j : Scheme.Modules.projectiveBundle (SheafOfModules.dual N) ⟶
        Scheme.Modules.projectiveBundle (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))),
      IsClosedImmersion j ∧
      j ≫ Scheme.Modules.projectiveBundleπ
          (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))) =
        Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N) ∧
      j = @Scheme.Modules.projectiveBundleMap _ _ (𝟙 Z) _ _ hG hF
        ((Scheme.Modules.pullbackId Z).hom.app
            (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))) ≫
          (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app
            (𝟙_ Z.Modules))
        (epi_comp'
          (inferInstanceAs (Epi (((Scheme.Modules.pullbackId Z).app
            (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)))).hom)))
          (by
            have hsq :
                (MonoidalClosed.pre (biprod.fst : N ⊞ 𝟙_ Z.Modules ⟶ N)).app
                    (𝟙_ Z.Modules) ≫
                  (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app
                    (𝟙_ Z.Modules) =
                  𝟙 (SheafOfModules.dual N) := by
              have h : MonoidalClosed.pre
                  (biprod.fst : N ⊞ 𝟙_ Z.Modules ⟶ N) ≫
                  MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules) =
                  𝟙 (ihom N) := by
                rw [← MonoidalClosed.pre_map, biprod.inl_fst,
                  MonoidalClosed.pre_id]
              have h2 := NatTrans.congr_app h (𝟙_ Z.Modules)
              exact h2
            exact SplitEpi.epi ⟨(MonoidalClosed.pre
              (biprod.fst : N ⊞ 𝟙_ Z.Modules ⟶ N)).app (𝟙_ Z.Modules),
              hsq⟩)) := by
  let F : Z.Modules := SheafOfModules.dual N
  let G : Z.Modules := SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))
  haveI : F.IsQuasicoherent := hF
  haveI : G.IsQuasicoherent := hG
  let q : G ⟶ F :=
    (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)
  let s : F ⟶ G :=
    (MonoidalClosed.pre (biprod.fst : N ⊞ 𝟙_ Z.Modules ⟶ N)).app (𝟙_ Z.Modules)
  have hsq : s ≫ q = 𝟙 F := by
    have h : MonoidalClosed.pre (biprod.fst : N ⊞ 𝟙_ Z.Modules ⟶ N) ≫
        MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules) = 𝟙 (ihom N) := by
      rw [← MonoidalClosed.pre_map, biprod.inl_fst, MonoidalClosed.pre_id]
    have h2 := NatTrans.congr_app h (𝟙_ Z.Modules)
    exact h2
  haveI : Epi q := SplitEpi.epi ⟨s, hsq⟩
  haveI : Epi ((Scheme.Modules.pullbackId Z).hom.app
      (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))) ≫
    (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app
      (𝟙_ Z.Modules)) :=
    inferInstanceAs (Epi ((Scheme.Modules.pullbackId Z).hom.app G ≫ q))
  obtain ⟨j, hjclosed, hπ, hj_eq, -⟩ :=
    HodgeAtoms.deformation_exceptional_bundle_boundary_map_canonical N hF hG
  exact ⟨j, hjclosed, hπ, hj_eq⟩
