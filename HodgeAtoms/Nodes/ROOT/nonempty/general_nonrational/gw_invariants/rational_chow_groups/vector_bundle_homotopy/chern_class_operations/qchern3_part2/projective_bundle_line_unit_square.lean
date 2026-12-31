module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The module pullback congruence along equal maps is the identity transport. -/
theorem modulesPullbackCongr_hom_app {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app M = eqToHom (by rw [h]) := by
  subst h
  simp [Scheme.Modules.pullbackCongr]

/-- A square through a faithful image: from `Y ≫ p₂ = p₁ ≫ m` and `d₁ ≫ y' = m ≫ d₂`, with `ι Y`
written as `Ym` up to transport, the two composites after `ι` agree. -/
theorem iotaSquare_of_squares {C D : Type*} [Category C] [Category D] (ι : C ⥤ D)
    {a a₁ b b₁ c c₁ : C} {A A₁ : D}
    (p₁ : a ⟶ b) (d₁ : b ⟶ c) (y' : c ⟶ c₁) (Y : a ⟶ a₁) (p₂ : a₁ ⟶ b₁) (d₂ : b₁ ⟶ c₁)
    (m : b ⟶ b₁) (h1 : Y ≫ p₂ = p₁ ≫ m) (h3 : d₁ ≫ y' = m ≫ d₂)
    (hA : A = ι.obj a) (hA₁ : A₁ = ι.obj a₁) (Ym : A ⟶ A₁)
    (hY : ι.map Y = eqToHom hA.symm ≫ Ym ≫ eqToHom hA₁) :
    (eqToHom hA ≫ ι.map (p₁ ≫ d₁)) ≫ ι.map y' = Ym ≫ eqToHom hA₁ ≫ ι.map (p₂ ≫ d₂) := by
  have key : p₁ ≫ d₁ ≫ y' = Y ≫ p₂ ≫ d₂ := by rw [h3, reassoc_of% h1]
  have hk := congrArg ι.map key
  simp only [Functor.map_comp, hY, Category.assoc] at hk
  simp only [Functor.map_comp, Category.assoc, hk, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- Naturality of `dualPullbackIsoOfIso` in maps of the sheaves, given a commuting square of
the comparison isomorphisms. -/
theorem dualPullbackIsoOfIso_naturality {T' T : Scheme.{u}} (g : T' ⟶ T)
    {E E₁ : FiniteLocallyFreeSheaf T} {E' E₁' : FiniteLocallyFreeSheaf T'}
    (θ : E₁ ⟶ E) (θ' : E₁' ⟶ E')
    (e : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E')
    (e₁ : (FiniteLocallyFreeSheaf.pullback g).obj E₁ ≅ E₁')
    (hsq : (FiniteLocallyFreeSheaf.pullback g).map θ ≫ e.hom = e₁.hom ≫ θ') :
    (dualPullbackIsoOfIso g E E' e).hom ≫
        (Scheme.Modules.isFiniteLocallyFree T').ι.map
          (FiniteLocallyFreeSheaf.dualFunctor.map θ'.op) =
      (Scheme.Modules.pullback g).map
          ((Scheme.Modules.isFiniteLocallyFree T).ι.map
            (FiniteLocallyFreeSheaf.dualFunctor.map θ.op)) ≫
        (dualPullbackIsoOfIso g E₁ E₁' e₁).hom := by
  have h1 := FiniteLocallyFreeSheaf.pullbackDualIso_naturality g θ
  have h2 : θ' ≫ e.inv = e₁.inv ≫ (FiniteLocallyFreeSheaf.pullback g).map θ := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hsq, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h3 : FiniteLocallyFreeSheaf.dualFunctor.map e.inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map θ'.op =
      FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback g).map θ).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map e₁.inv.op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, h2]
  rw [dualPullbackIsoOfIso_hom_map, dualPullbackIsoOfIso_hom_map]
  exact iotaSquare_of_squares (Scheme.Modules.isFiniteLocallyFree T').ι
    (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom
    (FiniteLocallyFreeSheaf.dualFunctor.map e.inv.op)
    (FiniteLocallyFreeSheaf.dualFunctor.map θ'.op)
    ((FiniteLocallyFreeSheaf.pullback g).map (FiniteLocallyFreeSheaf.dualFunctor.map θ.op))
    (FiniteLocallyFreeSheaf.pullbackDualIso g E₁).hom
    (FiniteLocallyFreeSheaf.dualFunctor.map e₁.inv.op)
    (FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback g).map θ).op)
    h1 h3 (FiniteLocallyFreeSheaf.pullback_obj_obj g E.dual).symm
    (FiniteLocallyFreeSheaf.pullback_obj_obj g E₁.dual).symm _
    (FiniteLocallyFreeSheaf.pullback_map_hom g _)

/-- The unit square for module pullbacks: for `δ : g^* D ≅ D'`, `δ₁ : g^* D₁ ≅ D₁'`,
`t : D ≅ D₁`, `t' : D' ≅ D₁'` with `δ ≫ t' = g^* t ≫ δ₁`, the composite through the identity
pullback on `T'` agrees with the one through the identity pullback on `T`. -/
theorem modulesUnitSquare {T' T : Scheme.{u}} (g : T' ⟶ T) (hg : g ≫ 𝟙 T = 𝟙 T' ≫ g)
    {D D₁ : T.Modules} {D' D₁' : T'.Modules}
    (δ : (Scheme.Modules.pullback g).obj D ≅ D') (δ₁ : (Scheme.Modules.pullback g).obj D₁ ≅ D₁')
    (t : D ≅ D₁) (t' : D' ≅ D₁')
    (hn : δ.hom ≫ t'.hom = (Scheme.Modules.pullback g).map t.hom ≫ δ₁.hom) :
    (Scheme.Modules.pullbackCongr hg).hom.app D ≫
        ((Scheme.Modules.pullbackComp (𝟙 T') g).symm.app D ≪≫
          (Scheme.Modules.pullback (𝟙 T')).mapIso δ ≪≫
          ((Scheme.Modules.pullbackId T').app D' ≪≫ t')).hom =
      ((Scheme.Modules.pullbackComp g (𝟙 T)).symm.app D ≪≫
          (Scheme.Modules.pullback g).mapIso ((Scheme.Modules.pullbackId T).app D ≪≫ t) ≪≫
          δ₁).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  rw [(Scheme.Modules.pullbackId T').hom.naturality_assoc, Functor.id_map,
    Scheme.Modules.pseudofunctor_right_unitality_app_assoc,
    Scheme.Modules.pseudofunctor_left_unitality_app_assoc, ← hn,
    modulesPullbackCongr_hom_app]
  simp

/-- The unit square of the line base change: pulling back the dual of a comparison `θ` along
the identity and then along `g` agrees with doing it in the other order, given the square of
comparison isomorphisms. This is the module-level hypothesis of
`schemeTautologicalLineBaseChange_congr` for the two composites through the identity. -/
theorem lineBaseChange_unitSquare {T' T : Scheme.{u}} (g : T' ⟶ T)
    {E E₁ : FiniteLocallyFreeSheaf T} {E' E₁' : FiniteLocallyFreeSheaf T'}
    (θ : E₁ ≅ E) (θ' : E₁' ≅ E')
    (e : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E')
    (e₁ : (FiniteLocallyFreeSheaf.pullback g).obj E₁ ≅ E₁')
    (hsq : (FiniteLocallyFreeSheaf.pullback g).map θ.hom ≫ e.hom = e₁.hom ≫ θ'.hom)
    (hg : g ≫ 𝟙 T = 𝟙 T' ≫ g) :
    (Scheme.Modules.pullbackCongr hg).hom.app E.dual.obj ≫
        ((Scheme.Modules.pullbackComp (𝟙 T') g).symm.app E.dual.obj ≪≫
          (Scheme.Modules.pullback (𝟙 T')).mapIso (dualPullbackIsoOfIso g E E' e) ≪≫
          ((Scheme.Modules.pullbackId T').app E'.dual.obj ≪≫
            (Scheme.Modules.isFiniteLocallyFree T').ι.mapIso
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso θ'.op))).hom =
      ((Scheme.Modules.pullbackComp g (𝟙 T)).symm.app E.dual.obj ≪≫
          (Scheme.Modules.pullback g).mapIso
            ((Scheme.Modules.pullbackId T).app E.dual.obj ≪≫
              (Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
                (FiniteLocallyFreeSheaf.dualFunctor.mapIso θ.op)) ≪≫
          dualPullbackIsoOfIso g E₁ E₁' e₁).hom :=
  modulesUnitSquare g hg (dualPullbackIsoOfIso g E E' e) (dualPullbackIsoOfIso g E₁ E₁' e₁)
    ((Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso θ.op))
    ((Scheme.Modules.isFiniteLocallyFree T').ι.mapIso
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso θ'.op))
    (dualPullbackIsoOfIso_naturality g θ.hom θ'.hom e e₁ hsq)

end HodgeAtoms.Stack
