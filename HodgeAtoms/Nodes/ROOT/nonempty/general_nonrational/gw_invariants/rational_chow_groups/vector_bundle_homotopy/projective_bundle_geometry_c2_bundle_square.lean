module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_twist_nat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
  AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The pullback identification along an equality of morphisms is an `eqToHom`. -/
theorem pullbackCongr_hom_app_eq_eqToHom {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app M = eqToHom (by rw [h]) := by
  subst h
  simp [Scheme.Modules.pullbackCongr]

/-- Projective-bundle maps over the identity, induced by isomorphisms `θ : D₁ ≅ D₂` and
`θ' : D₁' ≅ D₂'`, commute with the projective-bundle maps of base changes `c₁, c₂` along
`g` whenever the module square `c₁ ≫ θ' = g^*θ ≫ c₂` commutes. -/
theorem projectiveBundleMap_isoSquare {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D₁ D₂ : T.Modules) (D₁' D₂' : T'.Modules)
    [D₁.IsQuasicoherent] [D₂.IsQuasicoherent] [D₁'.IsQuasicoherent] [D₂'.IsQuasicoherent]
    (θ : D₁ ≅ D₂) (θ' : D₁' ≅ D₂')
    (c₁ : (Scheme.Modules.pullback g).obj D₁ ⟶ D₁')
    (c₂ : (Scheme.Modules.pullback g).obj D₂ ⟶ D₂') [IsIso c₁] [IsIso c₂]
    (h : c₁ ≫ θ'.hom = (Scheme.Modules.pullback g).map θ.hom ≫ c₂) :
    Scheme.Modules.projectiveBundleMap (𝟙 T') D₁' D₂'
        ((Scheme.Modules.pullbackId T').hom.app D₁' ≫ θ'.hom) ≫
      Scheme.Modules.projectiveBundleMap g D₁ D₁' c₁ =
    Scheme.Modules.projectiveBundleMap g D₂ D₂' c₂ ≫
      Scheme.Modules.projectiveBundleMap (𝟙 T) D₁ D₂
        ((Scheme.Modules.pullbackId T).hom.app D₁ ≫ θ.hom) := by
  have hL : (Scheme.Modules.pullbackCongr (Category.id_comp g)).hom.app D₁ ≫
      ((Scheme.Modules.pullback g).map θ.hom ≫ c₂) =
      (Scheme.Modules.pullbackComp (𝟙 T') g).inv.app D₁ ≫
        (Scheme.Modules.pullback (𝟙 T')).map c₁ ≫
          (Scheme.Modules.pullbackId T').hom.app D₁' ≫ θ'.hom := by
    have hn : (Scheme.Modules.pullback (𝟙 T')).map c₁ ≫
        (Scheme.Modules.pullbackId T').hom.app D₁' =
        (Scheme.Modules.pullbackId T').hom.app ((Scheme.Modules.pullback g).obj D₁) ≫ c₁ :=
      (Scheme.Modules.pullbackId T').hom.naturality c₁
    rw [← h, ← Category.assoc ((Scheme.Modules.pullback (𝟙 T')).map c₁), hn, Category.assoc,
      Scheme.Modules.pseudofunctor_right_unitality_app_assoc, pullbackCongr_hom_app_eq_eqToHom]
  have hR : (Scheme.Modules.pullbackCongr (Category.comp_id g)).hom.app D₁ ≫
      ((Scheme.Modules.pullback g).map θ.hom ≫ c₂) =
      (Scheme.Modules.pullbackComp g (𝟙 T)).inv.app D₁ ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId T).hom.app D₁ ≫ θ.hom) ≫
          c₂ := by
    rw [Functor.map_comp, Category.assoc,
      Scheme.Modules.pseudofunctor_left_unitality_app_assoc, pullbackCongr_hom_app_eq_eqToHom]
  rw [projectiveBundleMap_comp_pullback_universe (𝟙 T') g D₁ D₁' D₂',
    projectiveBundleMap_comp_pullback_universe g (𝟙 T) D₁ D₂ D₂',
    ← projectiveBundleMap_congr_pullback_universe (Category.id_comp g) _ _ hL,
    ← projectiveBundleMap_congr_pullback_universe (Category.comp_id g) _ _ hR]

/-- Abstract naturality square of the pointwise twist isomorphism: the projective-bundle
iso `P(D ⊗ M) ≅ P(D₁)` of `θ : D₁ ≅ D ⊗ M`, followed by the twist `P(D ⊗ M) ≅ P(D)`,
commutes with base change along `g` when the module square for `θ`, `θ'` commutes. -/
theorem twistPoint_pullback_square {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D₁ D : T.Modules) (M : InvertibleSheaf T) (D₁' D' : T'.Modules) (M' : InvertibleSheaf T')
    [D₁.IsQuasicoherent] [D.IsQuasicoherent] [D₁'.IsQuasicoherent] [D'.IsQuasicoherent]
    (θ : D₁ ≅ D ⊗ M.obj) (θ' : D₁' ≅ D' ⊗ M'.obj)
    (c₁ : (Scheme.Modules.pullback g).obj D₁ ⟶ D₁') [IsIso c₁]
    (eD : (Scheme.Modules.pullback g).obj D ≅ D')
    (eM : (Scheme.Modules.pullback g).obj M.obj ≅ M'.obj)
    (h : c₁ ≫ θ'.hom = (Scheme.Modules.pullback g).map θ.hom ≫
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) D M.obj ≫ (eD.hom ⊗ₘ eM.hom))
    (hB : IsIso (Scheme.Modules.projectiveBundleMap (𝟙 T) D₁ (D ⊗ M.obj)
      ((Scheme.Modules.pullbackId T).hom.app D₁ ≫ θ.hom)))
    (hB' : IsIso (Scheme.Modules.projectiveBundleMap (𝟙 T') D₁' (D' ⊗ M'.obj)
      ((Scheme.Modules.pullbackId T').hom.app D₁' ≫ θ'.hom))) :
    Scheme.Modules.projectiveBundleMap g D₁ D₁' c₁ ≫
        inv (Scheme.Modules.projectiveBundleMap (𝟙 T) D₁ (D ⊗ M.obj)
          ((Scheme.Modules.pullbackId T).hom.app D₁ ≫ θ.hom)) ≫
        (schemeProjectiveBundleTwistIso T D M).hom =
      inv (Scheme.Modules.projectiveBundleMap (𝟙 T') D₁' (D' ⊗ M'.obj)
          ((Scheme.Modules.pullbackId T').hom.app D₁' ≫ θ'.hom)) ≫
        (schemeProjectiveBundleTwistIso T' D' M').hom ≫
        Scheme.Modules.projectiveBundleMap g D D' eD.hom := by
  have hA := projectiveBundleMap_isoSquare g D₁ (D ⊗ M.obj) D₁' (D' ⊗ M'.obj) θ θ' c₁
    (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) D M.obj ≫ (eD.hom ⊗ₘ eM.hom)) h
  have hT : Scheme.Modules.projectiveBundleMap g (D ⊗ M.obj) (D' ⊗ M'.obj)
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) D M.obj ≫ (eD.hom ⊗ₘ eM.hom)) ≫
        (schemeProjectiveBundleTwistIso T D M).hom =
      (schemeProjectiveBundleTwistIso T' D' M').hom ≫
        Scheme.Modules.projectiveBundleMap g D D' eD.hom :=
    schemeProjectiveBundleTwistIso_naturality g D D' M M' eD eM
  have hA' : Scheme.Modules.projectiveBundleMap g D₁ D₁' c₁ ≫
        inv (Scheme.Modules.projectiveBundleMap (𝟙 T) D₁ (D ⊗ M.obj)
          ((Scheme.Modules.pullbackId T).hom.app D₁ ≫ θ.hom)) =
      inv (Scheme.Modules.projectiveBundleMap (𝟙 T') D₁' (D' ⊗ M'.obj)
          ((Scheme.Modules.pullbackId T').hom.app D₁' ≫ θ'.hom)) ≫
        Scheme.Modules.projectiveBundleMap g (D ⊗ M.obj) (D' ⊗ M'.obj)
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) D M.obj ≫
            (eD.hom ⊗ₘ eM.hom)) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, hA, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  rw [← Category.assoc, hA', Category.assoc, hT]

end HodgeAtoms.Stack
