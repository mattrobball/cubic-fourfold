module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_scheme_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_twist_nat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import Hironaka.Scheme.ProjectiveBundle.Affine.Map
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The projective-bundle map induced by `pullbackId` over `𝟙 T` is the identity. -/
private theorem projectiveBundleMap_pullbackId_eq_id {T : Scheme.{u}}
    (X : T.Modules) [X.IsQuasicoherent] :
    haveI : Epi ((Scheme.Modules.pullbackId T).hom.app X) := IsIso.epi_of_iso _
    Scheme.Modules.projectiveBundleMap (𝟙 T) X X ((Scheme.Modules.pullbackId T).hom.app X) =
      𝟙 X.projectiveBundle := by
  have : Epi ((Scheme.Modules.pullbackId T).hom.app X) := IsIso.epi_of_iso _
  let D_X := projectiveBundleGluingData X
  apply D_X.cover.hom_ext
  intro U'
  let U : T.affineOpens := U'
  obtain ⟨m, hm, hs, hchart⟩ :=
    Scheme.Modules.projectiveBundleMap_chart (𝟙 T) X X
      ((Scheme.Modules.pullbackId T).hom.app X) U U (by simp)
  change colimit.ι D_X.functor U ≫
      Scheme.Modules.projectiveBundleMap (𝟙 T) X X ((Scheme.Modules.pullbackId T).hom.app X) =
    colimit.ι D_X.functor U ≫ 𝟙 _
  rw [hchart, Category.comp_id]
  have hφ : CommRingCat.ofHom
      ((T.presheaf.map (homOfLE (by simp : U.1 ≤ (𝟙 T) ⁻¹ᵁ U.1)).op).hom.comp
        (Scheme.Hom.app (𝟙 T) U.1).hom) = 𝟙 Γ(T, U.1) := by
    ext r
    simp only [CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
      Scheme.Hom.id_app]
    change (T.presheaf.map (𝟙 U.1).op) r = r
    simp
  have hm_id : ∀ s : Γ(X, U.1), m s = s := by
    intro s
    rw [hm, Scheme.Hom.pullbackSectionsLE_apply]
    have hnat := Scheme.Modules.Hom.naturality_apply ((Scheme.Modules.pullbackId T).hom.app X)
      (homOfLE (by simp : U.1 ≤ (𝟙 T) ⁻¹ᵁ U.1)) (Scheme.Hom.pullbackSections (𝟙 T) X U.1 s)
    have hId0 : (((Scheme.Modules.pullbackId T).hom.app X).app ((𝟙 T) ⁻¹ᵁ U.1))
        (Scheme.Hom.pullbackSections (𝟙 T) X U.1 s) = s :=
      Scheme.Hom.pullbackSections_id X U.1 s
    rw [hnat, hId0]
    change (X.presheaf.map (𝟙 U.1).op) s = s
    simp
  rw [affineProjectiveBundle.mapHom_eq_id hφ m hm_id hs]
  exact Category.id_comp _

/-- An isomorphism `e : A ≅ B` of quasi-coherent modules on `T` induces an isomorphism of
scheme projective bundles `P(B) ≅ P(A)` over `T`. -/
noncomputable def schemeProjectiveBundleMapIso {T : Scheme.{u}}
    (A B : T.Modules) [A.IsQuasicoherent] [B.IsQuasicoherent] (e : A ≅ B) :
    B.projectiveBundle ≅ A.projectiveBundle :=
  let φ : (Scheme.Modules.pullback (𝟙 T)).obj A ⟶ B :=
    (Scheme.Modules.pullbackId T).hom.app A ≫ e.hom
  let ψ : (Scheme.Modules.pullback (𝟙 T)).obj B ⟶ A :=
    (Scheme.Modules.pullbackId T).hom.app B ≫ e.inv
  haveI : IsIso φ := by dsimp only [φ]; infer_instance
  haveI : IsIso ψ := by dsimp only [ψ]; infer_instance
  haveI : Epi φ := IsIso.epi_of_iso φ
  haveI : Epi ψ := IsIso.epi_of_iso ψ
  let f : B.projectiveBundle ⟶ A.projectiveBundle :=
    Scheme.Modules.projectiveBundleMap (𝟙 T) A B φ
  let g : A.projectiveBundle ⟶ B.projectiveBundle :=
    Scheme.Modules.projectiveBundleMap (𝟙 T) B A ψ
  have hcomp : ∀ {X Y : T.Modules} [X.IsQuasicoherent] [Y.IsQuasicoherent] (α : X ≅ Y),
      let φ₁ : (Scheme.Modules.pullback (𝟙 T)).obj X ⟶ Y :=
        (Scheme.Modules.pullbackId T).hom.app X ≫ α.hom
      let ψ₁ : (Scheme.Modules.pullback (𝟙 T)).obj Y ⟶ X :=
        (Scheme.Modules.pullbackId T).hom.app Y ≫ α.inv
      haveI : Epi φ₁ := IsIso.epi_of_iso _
      haveI : Epi ψ₁ := IsIso.epi_of_iso _
      Scheme.Modules.projectiveBundleMap (𝟙 T) Y X ψ₁ ≫
        Scheme.Modules.projectiveBundleMap (𝟙 T) X Y φ₁ =
      𝟙 X.projectiveBundle := by
    intro X Y _ _ α φ₁ ψ₁
    have : Epi ((Scheme.Modules.pullbackId T).hom.app X) := IsIso.epi_of_iso _
    have h1 := projectiveBundleMap_comp_pullback_universe (𝟙 T) (𝟙 T) X Y X φ₁ ψ₁
    rw [h1]
    have h2 : (Scheme.Modules.pullbackComp (𝟙 T) (𝟙 T)).inv.app X ≫
        (Scheme.Modules.pullback (𝟙 T)).map φ₁ ≫ ψ₁ =
        (Scheme.Modules.pullbackCongr (Category.id_comp (𝟙 T))).hom.app X ≫
          (Scheme.Modules.pullbackId T).hom.app X := by
      dsimp only [φ₁, ψ₁]
      rw [Functor.map_comp, Category.assoc]
      have hnat := (Scheme.Modules.pullbackId T).hom.naturality α.hom
      rw [← Category.assoc ((Scheme.Modules.pullback (𝟙 T)).map α.hom), hnat, Category.assoc]
      simp only [Functor.id_map, Iso.hom_inv_id, Category.comp_id]
      rw [← Category.assoc]
      exact congrArg (· ≫ (Scheme.Modules.pullbackId T).hom.app X) (by
        have h := AlgebraicGeometry.Scheme.Modules.pseudofunctor_left_unitality_app (𝟙 T) X
        exact h.trans (by
          change eqToHom _ = (Scheme.Modules.pullbackCongr (Category.id_comp (𝟙 T))).hom.app X
          rfl))
    have : Epi ((Scheme.Modules.pullbackComp (𝟙 T) (𝟙 T)).inv.app X ≫
        (Scheme.Modules.pullback (𝟙 T)).map φ₁ ≫ ψ₁) := by
      rw [h2]; infer_instance
    refine (projectiveBundleMap_congr_pullback_universe (Category.id_comp (𝟙 T)).symm
      ((Scheme.Modules.pullbackComp (𝟙 T) (𝟙 T)).inv.app X ≫
        (Scheme.Modules.pullback (𝟙 T)).map φ₁ ≫ ψ₁)
      ((Scheme.Modules.pullbackId T).hom.app X)
      (by
        rw [h2, ← Category.assoc,
          show (Scheme.Modules.pullbackCongr (Category.id_comp (𝟙 T)).symm).hom.app X ≫
              (Scheme.Modules.pullbackCongr (Category.id_comp (𝟙 T))).hom.app X = 𝟙 _ from by
            exact (Scheme.Modules.pullbackCongr (Category.id_comp (𝟙 T))).inv_hom_id_app X,
          Category.id_comp])).trans (projectiveBundleMap_pullbackId_eq_id X)
  { hom := f
    inv := g
    hom_inv_id := by
      simpa only [f, g, φ, ψ, Iso.symm_hom, Iso.symm_inv] using hcomp e.symm
    inv_hom_id := by
      simpa only [f, g, φ, ψ] using hcomp e }

/-- `schemeProjectiveBundleMapIso` preserves the projective-bundle projection. -/
theorem schemeProjectiveBundleMapIso_hom_π {T : Scheme.{u}}
    (A B : T.Modules) [A.IsQuasicoherent] [B.IsQuasicoherent] (e : A ≅ B) :
    (schemeProjectiveBundleMapIso A B e).hom ≫ A.projectiveBundleπ = B.projectiveBundleπ := by
  let φ : (Scheme.Modules.pullback (𝟙 T)).obj A ≅ B :=
    (Scheme.Modules.pullbackId T).app A ≪≫ e
  have h := (projectiveBundleMap_ofIso_isPullback (𝟙 T) A B φ).w
  exact h.trans (Category.comp_id B.projectiveBundleπ)

/-- Three-step twisting isomorphism `P(A) ≅ P(B)` given `eA : A ≅ D ⊗ M` and `eB : B ≅ D`. -/
noncomputable def schemeProjectiveBundle_twistPtIso {T : Scheme.{u}}
    (D : T.Modules) [D.IsQuasicoherent] (M : InvertibleSheaf T)
    (A B : T.Modules) [A.IsQuasicoherent] [B.IsQuasicoherent]
    (eA : A ≅ D ⊗ M.obj) (eB : B ≅ D) :
    letI : SheafOfModules.isInvertible T M.obj := M.property
    letI : (D ⊗ M.obj).IsQuasicoherent := Scheme.Modules.isQuasicoherent_tensorObj T D M.obj
    A.projectiveBundle ≅ B.projectiveBundle :=
  letI : SheafOfModules.isInvertible T M.obj := M.property
  letI : (D ⊗ M.obj).IsQuasicoherent := Scheme.Modules.isQuasicoherent_tensorObj T D M.obj
  (schemeProjectiveBundleMapIso (D ⊗ M.obj) A eA.symm) ≪≫
    schemeProjectiveBundleTwistIso T D M ≪≫
    (schemeProjectiveBundleMapIso B D eB)

/-- `schemeProjectiveBundle_twistPtIso` preserves the projective-bundle projection. -/
theorem schemeProjectiveBundle_twistPtIso_hom_π {T : Scheme.{u}}
    (D : T.Modules) [D.IsQuasicoherent] (M : InvertibleSheaf T)
    (A B : T.Modules) [A.IsQuasicoherent] [B.IsQuasicoherent]
    (eA : A ≅ D ⊗ M.obj) (eB : B ≅ D) :
    (schemeProjectiveBundle_twistPtIso D M A B eA eB).hom ≫ B.projectiveBundleπ =
      A.projectiveBundleπ := by
  have : SheafOfModules.isInvertible T M.obj := M.property
  have : (D ⊗ M.obj).IsQuasicoherent := Scheme.Modules.isQuasicoherent_tensorObj T D M.obj
  dsimp only [schemeProjectiveBundle_twistPtIso, Iso.trans_hom]
  rw [Category.assoc, Category.assoc,
    schemeProjectiveBundleMapIso_hom_π B D eB,
    schemeProjectiveBundleTwistIso_hom_π T D M,
    schemeProjectiveBundleMapIso_hom_π (D ⊗ M.obj) A eA.symm]

/-- `schemeProjectiveBundleMapIso` of the identity isomorphism is the identity. -/
theorem schemeProjectiveBundleMapIso_refl_hom {T : Scheme.{u}}
    (A : T.Modules) [A.IsQuasicoherent] :
    (schemeProjectiveBundleMapIso A A (Iso.refl _)).hom = 𝟙 A.projectiveBundle := by
  dsimp only [schemeProjectiveBundleMapIso]
  simp only [Iso.refl_hom, Category.comp_id]
  exact projectiveBundleMap_pullbackId_eq_id A

end HodgeAtoms.Stack
