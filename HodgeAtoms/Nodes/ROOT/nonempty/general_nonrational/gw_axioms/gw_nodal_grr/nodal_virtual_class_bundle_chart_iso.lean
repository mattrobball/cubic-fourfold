module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bundle_equiv_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_conormal_degree_one_mono
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_section_iso_glue
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartClauseAux
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_comp
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ThickeningPushoutFlatEquivalence.Adjunction
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Factoring `chartSectionTransfer` along a composite arrow `a ≫ g` into `chartSectionTransfer`
along `a` with the conjugated pullback morphism. -/
theorem chartSectionTransfer_comp_eq {Z Z' : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom Z Z')
    (E : StackFiniteLocallyFreeModule Z) (E' : StackFiniteLocallyFreeModule Z')
    {x w u : Z.toSchPseudofunctor.CoGrothendieck} (a : x ⟶ w) (g : w ⟶ u)
    (ψ : E.pullback u ⟶ E'.pullback ((map e).obj u))
    (s : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op x)) :
    chartSectionTransfer e E E' (a ≫ g) ψ s =
      chartSectionTransfer e E E' a
        ((stackFiniteLocallyFree_trans E g).inv ≫
          (FiniteLocallyFreeSheaf.pullback g.base).map ψ ≫
          (stackFiniteLocallyFree_trans E' ((map e).map g)).hom) s := by
  refine chartSectionTransfer_eq_of_pullback_eq e E E' (a ≫ g) a ψ _ ?_ s
  have hE : stackFiniteLocallyFree_trans E (a ≫ g) =
      ((FiniteLocallyFreeSheaf.pullbackComp a.base g.base).symm.app (E.pullback u) ≪≫
        (FiniteLocallyFreeSheaf.pullback a.base).mapIso (stackFiniteLocallyFree_trans E g)) ≪≫
        stackFiniteLocallyFree_trans E a :=
    stackFiniteLocallyFree_trans_comp E a g
  have hE' : stackFiniteLocallyFree_trans E' ((map e).map a ≫ (map e).map g) =
      ((FiniteLocallyFreeSheaf.pullbackComp a.base g.base).symm.app (E'.pullback ((map e).obj u)) ≪≫
        (FiniteLocallyFreeSheaf.pullback a.base).mapIso (stackFiniteLocallyFree_trans E' ((map e).map g))) ≪≫
        stackFiniteLocallyFree_trans E' ((map e).map a) :=
    stackFiniteLocallyFree_trans_comp E' ((map e).map a) ((map e).map g)
  have hmap_comp : (map e).map (a ≫ g) = (map e).map a ≫ (map e).map g := (map e).map_comp a g
  have hE'eq : (stackFiniteLocallyFree_trans E' ((map e).map (a ≫ g))).hom =
      (stackFiniteLocallyFree_trans E' ((map e).map a ≫ (map e).map g)).hom := by
    have hgen : ∀ (k₁ k₂ : (map e).obj x ⟶ (map e).obj u) (hk : k₁ = k₂)
        (hb : k₁.base = k₂.base),
        (stackFiniteLocallyFree_trans E' k₁).hom =
          eqToHom (congrArg (fun f => (FiniteLocallyFreeSheaf.pullback f).obj
            (E'.pullback ((map e).obj u))) hb) ≫
            (stackFiniteLocallyFree_trans E' k₂).hom := by
      intro k₁ k₂ hk hb; subst hk; simp
    have h0 := hgen ((map e).map (a ≫ g)) ((map e).map a ≫ (map e).map g) hmap_comp rfl
    exact h0.trans ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _))
  have hE_inv : (stackFiniteLocallyFree_trans E (a ≫ g)).inv =
      (stackFiniteLocallyFree_trans E a).inv ≫
        (FiniteLocallyFreeSheaf.pullback a.base).map (stackFiniteLocallyFree_trans E g).inv ≫
        (FiniteLocallyFreeSheaf.pullbackComp a.base g.base).hom.app (E.pullback u) :=
    congrArg Iso.inv hE
  have hE'_hom : (stackFiniteLocallyFree_trans E' ((map e).map (a ≫ g))).hom =
      (FiniteLocallyFreeSheaf.pullbackComp a.base g.base).inv.app (E'.pullback ((map e).obj u)) ≫
        (FiniteLocallyFreeSheaf.pullback a.base).map (stackFiniteLocallyFree_trans E' ((map e).map g)).hom ≫
        (stackFiniteLocallyFree_trans E' ((map e).map a)).hom :=
    hE'eq.trans ((congrArg Iso.hom hE').trans (Category.assoc _ _ _))
  have hnat : (FiniteLocallyFreeSheaf.pullbackComp a.base g.base).hom.app (E.pullback u) ≫
      (FiniteLocallyFreeSheaf.pullback (a.base ≫ g.base)).map ψ =
      (FiniteLocallyFreeSheaf.pullback a.base).map ((FiniteLocallyFreeSheaf.pullback g.base).map ψ) ≫
      (FiniteLocallyFreeSheaf.pullbackComp a.base g.base).hom.app (E'.pullback ((map e).obj u)) :=
    ((FiniteLocallyFreeSheaf.pullbackComp a.base g.base).hom.naturality ψ).symm
  have hnat' : (FiniteLocallyFreeSheaf.pullbackComp a.base g.base).hom.app (E.pullback u) ≫
      (FiniteLocallyFreeSheaf.pullback (a.base ≫ g.base)).map ψ ≫
      (FiniteLocallyFreeSheaf.pullbackComp a.base g.base).inv.app (E'.pullback ((map e).obj u)) =
      (FiniteLocallyFreeSheaf.pullback a.base).map ((FiniteLocallyFreeSheaf.pullback g.base).map ψ) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hnat).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) ((FiniteLocallyFreeSheaf.pullbackComp a.base g.base).hom_inv_id_app _)).trans
            (Category.comp_id _))))
  have hpb_rhs : (FiniteLocallyFreeSheaf.pullback a.base).map
        ((stackFiniteLocallyFree_trans E g).inv ≫
          (FiniteLocallyFreeSheaf.pullback g.base).map ψ ≫
          (stackFiniteLocallyFree_trans E' ((map e).map g)).hom) =
      (FiniteLocallyFreeSheaf.pullback a.base).map (stackFiniteLocallyFree_trans E g).inv ≫
        (FiniteLocallyFreeSheaf.pullback a.base).map ((FiniteLocallyFreeSheaf.pullback g.base).map ψ) ≫
        (FiniteLocallyFreeSheaf.pullback a.base).map (stackFiniteLocallyFree_trans E' ((map e).map g)).hom :=
    ((FiniteLocallyFreeSheaf.pullback a.base).map_comp _ _).trans
      (congrArg (_ ≫ ·) ((FiniteLocallyFreeSheaf.pullback a.base).map_comp _ _))
  have hdiag : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : FiniteLocallyFreeSheaf x.base}
      {lhs_inv : X₀ ⟶ X₃} {lhs_hom : X₄ ⟶ X₇} {p_rhs : X₁ ⟶ X₆}
      {i_a : X₀ ⟶ X₁} {i_g : X₁ ⟶ X₂} {c_hom : X₂ ⟶ X₃} {m_ag : X₃ ⟶ X₄}
      {c_inv : X₄ ⟶ X₅} {t_g : X₅ ⟶ X₆} {t_a : X₆ ⟶ X₇} {m_ag' : X₂ ⟶ X₅},
      lhs_inv = i_a ≫ i_g ≫ c_hom →
      lhs_hom = c_inv ≫ t_g ≫ t_a →
      c_hom ≫ m_ag ≫ c_inv = m_ag' →
      p_rhs = i_g ≫ m_ag' ≫ t_g →
      lhs_inv ≫ m_ag ≫ lhs_hom = i_a ≫ p_rhs ≫ t_a := by
    intro X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ lhs_inv lhs_hom p_rhs i_a i_g c_hom m_ag c_inv t_g t_a m_ag'
      h1 h2 h3 h4
    rw [h1, h2, h4, ← h3]
    simp only [Category.assoc]
  exact hdiag hE_inv hE'_hom hnat' hpb_rhs

/-- Helper: for a vertical automorphism `δ : u ≅ u` (`δ.hom.base = 𝟙 u.base`), `bundleChartTransition`
is induced by a bundle automorphism `α_δ : E.pullback u ≅ E.pullback u`. -/
private theorem exists_bundleAut_of_verticalAut {Z : StackInGroupoids.{u}}
    (E : StackFiniteLocallyFreeModule Z)
    {u : Z.toSchPseudofunctor.CoGrothendieck} (δ : u ≅ u) (hδ : δ.hom.base = 𝟙 u.base) :
    ∃ α : E.pullback u ≅ E.pullback u,
      ∀ {T : Scheme.{u}} {f : T ⟶ u.base}
        (φ : Over.mk f ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
          ((totalSpaceScheme u.base).obj (E.pullback u))),
        ((Over.map δ.hom.base).map φ ≫ bundleChartTransition E δ.hom).left =
          (φ ≫ (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map α.hom)).left := by
  let e_cong : (FiniteLocallyFreeSheaf.pullback δ.hom.base).obj (E.pullback u) ≅
      (FiniteLocallyFreeSheaf.pullback (𝟙 u.base)).obj (E.pullback u) :=
    eqToIso (congrArg (fun k : u.base ⟶ u.base => (FiniteLocallyFreeSheaf.pullback k).obj (E.pullback u)) hδ)
  let α : E.pullback u ≅ E.pullback u :=
    (stackFiniteLocallyFree_trans E δ.hom).symm ≪≫ e_cong ≪≫
      (FiniteLocallyFreeSheaf.pullbackId u.base).app (E.pullback u)
  refine ⟨α, fun {T} {f} φ => ?_⟩
  have hfst : ∀ (k : u.base ⟶ u.base) (hk : k = 𝟙 u.base),
      ((Over.map k).map ((MorphismProperty.Over.forget _ _ u.base).map
        ((totalSpaceScheme u.base).map (eqToIso (congrArg (fun m : u.base ⟶ u.base =>
          (FiniteLocallyFreeSheaf.pullback m).obj (E.pullback u)) hk)).inv)) ≫
        totalSpacePullbackFst k (E.pullback u)).left =
      ((MorphismProperty.Over.forget _ _ u.base).map
        ((totalSpaceScheme u.base).map ((FiniteLocallyFreeSheaf.pullbackId u.base).hom.app (E.pullback u)))).left := by
    intro k hk
    subst hk
    simp only [eqToIso_refl, Iso.refl_inv, CategoryTheory.Functor.map_id, Category.id_comp]
    let X₀ := (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj ((FiniteLocallyFreeSheaf.pullback (𝟙 u.base)).obj (E.pullback u)))
    let eX : (Over.map (𝟙 u.base)).obj X₀ ≅ X₀ := Over.isoMk (Iso.refl _) (by simp)
    have hOver : totalSpacePullbackFst (𝟙 u.base) (E.pullback u) =
        eX.hom ≫ (MorphismProperty.Over.forget _ _ u.base).map
          ((totalSpaceScheme u.base).map ((FiniteLocallyFreeSheaf.pullbackId u.base).hom.app (E.pullback u))) := by
      apply (totalSpaceHomEquiv (E.pullback u) _).injective
      have hL := totalSpaceHomEquiv_map_comp_totalSpacePullbackFst (𝟙 u.base) (E.pullback u) (𝟙 X₀)
      rw [CategoryTheory.Functor.map_id, Category.id_comp] at hL
      rw [hL, totalSpaceHomEquiv_comp_map]
      rw [FiniteLocallyFreeSheaf.pullbackId_app_hom_hom]
      have hcomp_id := Scheme.Modules.pullbackComp_id_hom X₀.hom (E.pullback u).obj
      let M₀ : u.base.Modules :=
        ((FiniteLocallyFreeSheaf.pullback (𝟙 u.base)).obj (E.pullback u)).obj
      have heX : totalSpaceHomEquiv ((FiniteLocallyFreeSheaf.pullback (𝟙 u.base)).obj (E.pullback u))
            ((Over.map (𝟙 u.base)).obj X₀) eX.hom =
          totalSpaceHomEquiv ((FiniteLocallyFreeSheaf.pullback (𝟙 u.base)).obj (E.pullback u))
            X₀ (𝟙 X₀) ≫
            (Scheme.Modules.pullbackCongr (Category.comp_id X₀.hom)).inv.app _ := by
        have hc := totalSpaceHomEquiv_comp ((FiniteLocallyFreeSheaf.pullback (𝟙 u.base)).obj (E.pullback u))
          eX.hom (𝟙 X₀)
        rw [Category.comp_id] at hc
        rw [hc]
        have hid_pull : (Scheme.Modules.pullback (𝟙 X₀.left)).map
              (totalSpaceHomEquiv ((FiniteLocallyFreeSheaf.pullback (𝟙 u.base)).obj (E.pullback u)) X₀ (𝟙 X₀)) ≫
            (Scheme.Modules.pullbackComp (𝟙 X₀.left) X₀.hom).hom.app _ ≫
            (Scheme.Modules.pullbackCongr (Category.id_comp X₀.hom)).hom.app _ =
            (Scheme.Modules.pullbackObjUnitIso (𝟙 X₀.left)).hom ≫
              totalSpaceHomEquiv ((FiniteLocallyFreeSheaf.pullback (𝟙 u.base)).obj (E.pullback u)) X₀ (𝟙 X₀) := by
          have hnat := (Scheme.Modules.pullbackId X₀.left).hom.naturality
            (totalSpaceHomEquiv ((FiniteLocallyFreeSheaf.pullback (𝟙 u.base)).obj (E.pullback u)) X₀ (𝟙 X₀))
          have h2 : (Scheme.Modules.pullbackObjUnitIso (𝟙 X₀.left)).hom =
              (Scheme.Modules.pullbackId X₀.left).hom.app (𝟙_ X₀.left.Modules) :=
            Scheme.Modules.pullbackObjUnitIso_id X₀.left
          have h3 : (Scheme.Modules.pullbackComp (𝟙 X₀.left) X₀.hom).hom.app
                ((FiniteLocallyFreeSheaf.pullback (𝟙 u.base)).obj (E.pullback u)).obj ≫
              (Scheme.Modules.pullbackCongr (Category.id_comp X₀.hom)).hom.app _ =
              (Scheme.Modules.pullbackId X₀.left).hom.app
                ((Scheme.Modules.pullback X₀.hom).obj
                  ((FiniteLocallyFreeSheaf.pullback (𝟙 u.base)).obj (E.pullback u)).obj) :=
            Stacks.Modules.pullbackComp_id_left_hom_app X₀.hom
              ((FiniteLocallyFreeSheaf.pullback (𝟙 u.base)).obj (E.pullback u)).obj
          rw [h3, h2]
          exact hnat
        have hcomp_congr : (Scheme.Modules.pullbackComp (𝟙 X₀.left) X₀.hom).hom.app M₀ ≫
            (Scheme.Modules.pullbackCongr (by simp : 𝟙 X₀.left ≫ X₀.hom = X₀.hom ≫ 𝟙 u.base)).hom.app M₀ =
            ((Scheme.Modules.pullbackComp (𝟙 X₀.left) X₀.hom).hom.app M₀ ≫
              (Scheme.Modules.pullbackCongr (Category.id_comp X₀.hom)).hom.app M₀) ≫
            (Scheme.Modules.pullbackCongr (Category.comp_id X₀.hom)).inv.app M₀ :=
          (congrArg ((Scheme.Modules.pullbackComp (𝟙 X₀.left) X₀.hom).hom.app M₀ ≫ ·)
            (Stacks.Pushout.pullbackCongr_trans_app (Category.id_comp X₀.hom)
              (Category.comp_id X₀.hom).symm M₀).symm).trans (Category.assoc _ _ _).symm
        change (Scheme.Modules.pullbackObjUnitIso (𝟙 X₀.left)).inv ≫
            (Scheme.Modules.pullback (𝟙 X₀.left)).map
              (totalSpaceHomEquiv ((FiniteLocallyFreeSheaf.pullback (𝟙 u.base)).obj (E.pullback u)) X₀ (𝟙 X₀)) ≫
            (Scheme.Modules.pullbackComp (𝟙 X₀.left) X₀.hom).hom.app M₀ ≫
            (Scheme.Modules.pullbackCongr (by simp : 𝟙 X₀.left ≫ X₀.hom = X₀.hom ≫ 𝟙 u.base)).hom.app M₀ = _
        refine (congrArg ((Scheme.Modules.pullbackObjUnitIso (𝟙 X₀.left)).inv ≫ ·)
          ((congrArg (_ ≫ ·) hcomp_congr).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hid_pull)))).trans ?_
        exact (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) (Scheme.Modules.pullbackObjUnitIso (𝟙 X₀.left)).inv_hom_id).trans
              (Category.id_comp _))))
      have hRHS_simp : (Scheme.Modules.pullback (X₀.hom ≫ 𝟙 u.base)).map
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 u.base) (E.pullback u)) ≫
              (Scheme.Modules.pullbackId u.base).hom.app (E.pullback u).obj) =
          (Scheme.Modules.pullbackCongr (Category.comp_id X₀.hom)).hom.app _ ≫
            (Scheme.Modules.pullback X₀.hom).map
              (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 u.base) (E.pullback u)) ≫
                (Scheme.Modules.pullbackId u.base).hom.app (E.pullback u).obj) ≫
            (Scheme.Modules.pullbackCongr (Category.comp_id X₀.hom)).inv.app _ := by
        have hn := (Scheme.Modules.pullbackCongr (Category.comp_id X₀.hom)).hom.naturality
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 u.base) (E.pullback u)) ≫
            (Scheme.Modules.pullbackId u.base).hom.app (E.pullback u).obj)
        exact (Category.comp_id _).symm.trans
          ((congrArg (_ ≫ ·)
            ((Scheme.Modules.pullbackCongr (Category.comp_id X₀.hom)).hom_inv_id_app (E.pullback u).obj).symm).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) hn).trans (Category.assoc _ _ _))))
      have hL_congr : (Scheme.Modules.pullback X₀.hom).map
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 u.base) (E.pullback u))) ≫
          (Scheme.Modules.pullbackComp X₀.hom (𝟙 u.base)).hom.app (E.pullback u).obj =
          (Scheme.Modules.pullback X₀.hom).map
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 u.base) (E.pullback u)) ≫
              (Scheme.Modules.pullbackId u.base).hom.app (E.pullback u).obj) ≫
          (Scheme.Modules.pullbackCongr (Category.comp_id X₀.hom)).inv.app (E.pullback u).obj := by
        have hstep : (Scheme.Modules.pullbackComp X₀.hom (𝟙 u.base)).hom.app (E.pullback u).obj =
            (Scheme.Modules.pullback X₀.hom).map ((Scheme.Modules.pullbackId u.base).hom.app (E.pullback u).obj) ≫
              (Scheme.Modules.pullbackCongr (Category.comp_id X₀.hom)).inv.app (E.pullback u).obj :=
          (Category.comp_id _).symm.trans
            ((congrArg (_ ≫ ·)
              ((Scheme.Modules.pullbackCongr (Category.comp_id X₀.hom)).hom_inv_id_app (E.pullback u).obj).symm).trans
              ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hcomp_id)))
        exact (congrArg ((Scheme.Modules.pullback X₀.hom).map
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 u.base) (E.pullback u))) ≫ ·) hstep).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) ((Scheme.Modules.pullback X₀.hom).map_comp _ _).symm))
      rw [heX]
      change _ =
        (totalSpaceHomEquiv ((FiniteLocallyFreeSheaf.pullback (𝟙 u.base)).obj (E.pullback u)) X₀ (𝟙 X₀) ≫
          (Scheme.Modules.pullbackCongr (Category.comp_id X₀.hom)).inv.app _) ≫
        (Scheme.Modules.pullback (X₀.hom ≫ 𝟙 u.base)).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 u.base) (E.pullback u)) ≫
            (Scheme.Modules.pullbackId u.base).hom.app (E.pullback u).obj)
      rw [hRHS_simp]
      simp only [Category.assoc]
      refine congrArg (totalSpaceHomEquiv ((FiniteLocallyFreeSheaf.pullback (𝟙 u.base)).obj (E.pullback u)) X₀ (𝟙 X₀) ≫ ·) ?_
      have hcanc : (Scheme.Modules.pullbackCongr (Category.comp_id X₀.hom)).inv.app M₀ ≫
          (Scheme.Modules.pullbackCongr (Category.comp_id X₀.hom)).hom.app M₀ = 𝟙 _ :=
        (Scheme.Modules.pullbackCongr (Category.comp_id X₀.hom)).inv_hom_id_app M₀
      rw [← Category.assoc ((Scheme.Modules.pullbackCongr (Category.comp_id X₀.hom)).inv.app _),
        hcanc, Category.id_comp]
      exact (congrArg (· ≫ _) (eqToHom_map (Scheme.Modules.pullback X₀.hom) _).symm).trans hL_congr
    have hL := congrArg CommaMorphism.left hOver
    simp only [Over.comp_left, Over.isoMk_hom_left, Iso.refl_hom, eX] at hL
    exact hL.trans (Category.id_comp _)
  have htrans := hfst δ.hom.base hδ
  rw [bundleChartTransition_eq]
  simp only [Over.comp_left, Over.map_map_left]
  congr 1
  have hα : α.hom = (stackFiniteLocallyFree_trans E δ.hom).inv ≫ e_cong.hom ≫
      (FiniteLocallyFreeSheaf.pullbackId u.base).hom.app (E.pullback u) := rfl
  rw [hα, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  simp only [Over.comp_left]
  congr 1
  have h1 : ((MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map e_cong.hom)).left ≫
      ((MorphismProperty.Over.forget _ _ u.base).map
        ((totalSpaceScheme u.base).map ((FiniteLocallyFreeSheaf.pullbackId u.base).hom.app (E.pullback u)))).left =
      (totalSpacePullbackFst δ.hom.base (E.pullback u)).left := by
    rw [← htrans]
    simp only [Over.comp_left, Over.map_map_left, ← Category.assoc]
    have hinv : ((MorphismProperty.Over.forget _ _ u.base).map
          ((totalSpaceScheme u.base).map e_cong.hom)).left ≫
        ((MorphismProperty.Over.forget _ _ u.base).map
          ((totalSpaceScheme u.base).map e_cong.inv)).left = 𝟙 _ := by
      have hc : (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map e_cong.hom) ≫
          (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map e_cong.inv) = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, e_cong.hom_inv_id,
          CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      exact congrArg CommaMorphism.left hc
    rw [hinv, Category.id_comp]
  exact h1.symm

/-- Postcomposing a normal-cone chart arrow `a : (map V.proj).obj y ⟶ u` with a vertical
automorphism `δ : u ≅ u` preserves the property that `bundleChartMorphism V a` equals
`normalConeToTotalSpace i (E.pullback u) q.hom` for an isomorphism `q`. -/
theorem bundleChartMorphism_comp_verticalAut {Z : StackInGroupoids.{u}} {hZ : IsDeligneMumford Z}
    {d : ℕ} {E : StackFiniteLocallyFreeModule Z}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection Z hZ d E)
    {P : Scheme.{u}} {u : Z.toSchPseudofunctor.CoGrothendieck}
    (i : u.base ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    {yf : V.total.toSchPseudofunctor.obj ⟨op (Over.mk i.normalConeToBase).left⟩}
    (a : (map V.proj).obj (⟨(Over.mk i.normalConeToBase).left, yf⟩ :
      V.total.toSchPseudofunctor.CoGrothendieck) ⟶ u)
    (ha : a.base = i.normalConeToBase)
    (q : (E.pullback u).dual.obj ≅ i.conormal.obj)
    (hmap : (Over.isoMk (Iso.refl (Over.mk i.normalConeToBase).left)
        ((Category.id_comp a.base).trans ha) :
        Over.mk i.normalConeToBase ≅ Over.mk a.base).hom ≫
        bundleChartMorphism V a =
      normalConeToTotalSpace i (E.pullback u) q.hom)
    (δ : u ≅ u) (hδ : δ.hom.base = 𝟙 u.base) :
    ∃ q' : (E.pullback u).dual.obj ≅ i.conormal.obj,
      (Over.isoMk (Iso.refl (Over.mk i.normalConeToBase).left)
          ((Category.id_comp (a ≫ δ.hom).base).trans
            ((congrArg (a.base ≫ ·) hδ).trans ((Category.comp_id a.base).trans ha))) :
        Over.mk i.normalConeToBase ≅ Over.mk (a ≫ δ.hom).base).hom ≫
        bundleChartMorphism V (a ≫ δ.hom) =
      normalConeToTotalSpace i (E.pullback u) q'.hom := by
  let y : V.total.toSchPseudofunctor.CoGrothendieck := ⟨(Over.mk i.normalConeToBase).left, yf⟩
  obtain ⟨α, hα⟩ := exists_bundleAut_of_verticalAut E δ hδ
  let q' : (E.pullback u).dual.obj ≅ i.conormal.obj :=
    ((Scheme.Modules.isFiniteLocallyFree u.base).ι.mapIso
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso α.op)) ≪≫ q
  refine ⟨q', ?_⟩
  have hsec : V.universal.1 (op y) = bundleChartSection E a (bundleChartMorphism V a) :=
    (bundleChartMorphism_eq_iff V a (bundleChartMorphism V a)).1 rfl
  have hsec' : V.universal.1 (op y) =
      bundleChartSection E (a ≫ δ.hom)
        ((Over.map δ.hom.base).map (bundleChartMorphism V a) ≫ bundleChartTransition E δ.hom) :=
    hsec.trans (bundleChartSection_transition E a δ.hom (bundleChartMorphism V a)).symm
  have hmor : bundleChartMorphism V (a ≫ δ.hom) =
      (Over.map δ.hom.base).map (bundleChartMorphism V a) ≫ bundleChartTransition E δ.hom :=
    (bundleChartMorphism_eq_iff V (a ≫ δ.hom) _).2 hsec'
  rw [hmor]
  apply Over.OverMorphism.ext
  have hL : ((Over.map δ.hom.base).map (bundleChartMorphism V a)).left ≫
        (bundleChartTransition E δ.hom).left =
      (bundleChartMorphism V a).left ≫
        ((MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map α.hom)).left :=
    hα (bundleChartMorphism V a)
  have hmapL := congrArg CommaMorphism.left hmap
  have hncL := congrArg CommaMorphism.left
    (normalConeToTotalSpace_comp_totalSpaceScheme_map i q.hom α.hom)
  let iso1 : Over.mk i.normalConeToBase ≅ Over.mk (a ≫ δ.hom).base :=
    Over.isoMk (Iso.refl (Over.mk i.normalConeToBase).left)
      ((Category.id_comp (a ≫ δ.hom).base).trans
        ((congrArg (a.base ≫ ·) hδ).trans ((Category.comp_id a.base).trans ha)))
  change iso1.hom.left ≫ (((Over.map δ.hom.base).map (bundleChartMorphism V a)).left ≫
      (bundleChartTransition E δ.hom).left) = _
  rw [hL, ← Category.assoc]
  exact (congrArg (· ≫ ((MorphismProperty.Over.forget _ _ u.base).map
    ((totalSpaceScheme u.base).map α.hom)).left) hmapL).trans hncL

/-- On any affine closed base-change chart `B` of a closed immersion `w : W ⟶ Z` with `W`
separated Deligne–Mumford, chart data from `IsConormalChartCompatible` (whose bundle chart morphism
matches `normalConeToTotalSpace` via an isomorphism `q`) upgrades to a canonical arrow `m_canon`
commuting with `B.arrow`, `χ`, `hcomm`, and the deformation/cone chart arrows `δ` and `cTerm`,
whose bundle chart morphism still matches `normalConeToTotalSpace` via an isomorphism `q_canon`. -/
theorem exists_canonicalNormalConeArrow_of_affine {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))} {w : StackOver.Hom W Z}
    (hW : IsSeparatedDMFiniteType W)
    {d : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 d E)
    (D : StackDeformationSpace w)
    (emb : StackOver.Hom (D.zero.toStackOver D.total) (bundleTotalSpace hW.1 V))
    (χ : @Iso ((D.zero.toStackOver D.total).X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show _ ⟶ _ from emb.left.vcomp V.proj)
      (show _ ⟶ _ from D.zeroProjection.left))
    (hcomm : @Iso ((D.zero.toStackOver D.total).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show _ ⟶ _ from D.zeroProjection.left.vcomp w.left)
      (show _ ⟶ _ from (D.zero.inclusionOver D.total).left.vcomp D.projection.left))
    (B : ClosedBaseChangeChart w.left) [IsAffine B.T]
    (s : (Over.mk B.immersion.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)
    (hs : IsCanonicalDeformationSpecialFibre B.immersion s)
    (dB : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left) D.total.X)
    (hdB_cart : IsTwoCartesian dB
      (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
        (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)))
      D.projection.left B.t)
    (cB : StackInGroupoids.Hom (schemeStack (Over.mk B.immersion.normalConeToBase).left)
      (D.zero.toStackOver D.total).X)
    (hcB_inc : Nonempty (@Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶
        D.total.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (show _ ⟶ _ from cB.vcomp (D.zero.inclusionOver D.total).left)
      (show _ ⟶ _ from (schemeStackMap s).vcomp dB)))
    (a_m : (map V.proj).obj
      (⟨(Over.mk B.immersion.normalConeToBase).left,
        ((cB.vcomp emb.left).app ⟨op (Over.mk B.immersion.normalConeToBase).left⟩).toFunctor.obj
          ⟨⟨𝟙 (Over.mk B.immersion.normalConeToBase).left⟩⟩⟩ :
        V.total.toSchPseudofunctor.CoGrothendieck) ⟶ B.u)
    (ha_m : a_m.base = (Over.mk B.immersion.normalConeToBase).hom)
    (q : (E.pullback B.u).dual.obj ≅ B.immersion.conormal.obj)
    (hmap : (Over.isoMk (Iso.refl (Over.mk B.immersion.normalConeToBase).left)
        ((Category.id_comp a_m.base).trans ha_m) :
        Over.mk B.immersion.normalConeToBase ≅ Over.mk a_m.base).hom ≫
        bundleChartMorphism V a_m =
      normalConeToTotalSpace B.immersion (E.pullback B.u) q.hom) :
    let g0 : (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left ⟶ B.T :=
      (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
        (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)
    ∃ (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶
          Z.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
        (show _ ⟶ _ from dB.vcomp D.projection.left)
        (show _ ⟶ _ from (schemeStackMap g0).vcomp B.t))
      (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶
          D.total.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
        (show _ ⟶ _ from cB.vcomp (D.zero.inclusionOver D.total).left)
        (show _ ⟶ _ from (schemeStackMap s).vcomp dB))
      (δ : (map (D.zero.inclusionOver D.total).left).obj (schemePointObject cB) ⟶ schemePointObject dB)
      (cTerm : (map D.projection.left).obj (schemePointObject dB) ⟶ schemePointObject B.t)
      (m_canon : (map V.proj).obj
        (⟨(Over.mk B.immersion.normalConeToBase).left,
          ((cB.vcomp emb.left).app ⟨op (Over.mk B.immersion.normalConeToBase).left⟩).toFunctor.obj
            ⟨⟨𝟙 (Over.mk B.immersion.normalConeToBase).left⟩⟩⟩ :
          V.total.toSchPseudofunctor.CoGrothendieck) ⟶ B.u)
      (hm_canon : m_canon.base = (Over.mk B.immersion.normalConeToBase).hom)
      (q_canon : (E.pullback B.u).dual.obj ≅ B.immersion.conormal.obj),
      δ = (coGrothendieckMapIso θ).hom.app
            (⟨(Over.mk B.immersion.normalConeToBase).left,
              show ULift.{u + 1} (Discrete ((Over.mk B.immersion.normalConeToBase).left ⟶
                (Over.mk B.immersion.normalConeToBase).left)) from
                ⟨⟨𝟙 (Over.mk B.immersion.normalConeToBase).left⟩⟩⟩ :
              (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor.CoGrothendieck) ≫
          evalArrow dB s ∧
      cTerm = (coGrothendieckMapIso σ).hom.app
            (⟨(Scheme.IdealSheafData.deformationSpace B.immersion.ker).left,
              show ULift.{u + 1} (Discrete ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).left ⟶
                (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)) from
                ⟨⟨𝟙 (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left⟩⟩⟩ :
              (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor.CoGrothendieck) ≫
          evalArrow B.t g0 ∧
      (map w.left).map m_canon ≫ B.arrow =
        (map w.left).map ((coGrothendieckMapIso χ).hom.app (schemePointObject cB)) ≫
        (coGrothendieckMapIso hcomm).hom.app (schemePointObject cB) ≫
        (map D.projection.left).map δ ≫ cTerm ∧
      (Over.isoMk (Iso.refl (Over.mk B.immersion.normalConeToBase).left)
          ((Category.id_comp m_canon.base).trans hm_canon) :
        Over.mk B.immersion.normalConeToBase ≅ Over.mk m_canon.base).hom ≫
        bundleChartMorphism V m_canon =
      normalConeToTotalSpace B.immersion (E.pullback B.u) q_canon.hom := by
  intro g0
  have hsg : s ≫ g0 = (Over.mk B.immersion.normalConeToBase).hom ≫ B.immersion :=
    isCanonicalDeformationSpecialFibre_hsg B.immersion s hs
  obtain ⟨σ⟩ := hdB_cart.twoCell
  obtain ⟨θ⟩ := hcB_inc
  let pt_cB : (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor.CoGrothendieck :=
    ⟨(Over.mk B.immersion.normalConeToBase).left,
      show ULift.{u + 1} (Discrete ((Over.mk B.immersion.normalConeToBase).left ⟶
        (Over.mk B.immersion.normalConeToBase).left)) from
        ⟨⟨𝟙 (Over.mk B.immersion.normalConeToBase).left⟩⟩⟩
  let pt_dB : (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor.CoGrothendieck :=
    ⟨(Scheme.IdealSheafData.deformationSpace B.immersion.ker).left,
      show ULift.{u + 1} (Discrete ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).left ⟶
        (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)) from
        ⟨⟨𝟙 (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left⟩⟩⟩
  obtain ⟨δ, hδ_def⟩ : ∃ δ : (map (D.zero.inclusionOver D.total).left).obj (schemePointObject cB) ⟶
        schemePointObject dB,
      δ = (coGrothendieckMapIso θ).hom.app pt_cB ≫ evalArrow dB s :=
    ⟨(coGrothendieckMapIso θ).hom.app pt_cB ≫ evalArrow dB s, rfl⟩
  obtain ⟨cTerm, hcTerm_def⟩ : ∃ cTerm : (map D.projection.left).obj (schemePointObject dB) ⟶
        schemePointObject B.t,
      cTerm = (coGrothendieckMapIso σ).hom.app pt_dB ≫ evalArrow B.t g0 :=
    ⟨(coGrothendieckMapIso σ).hom.app pt_dB ≫ evalArrow B.t g0, rfl⟩
  let yf : V.total.toSchPseudofunctor.obj ⟨op (Over.mk B.immersion.normalConeToBase).left⟩ :=
    ((cB.vcomp emb.left).app ⟨op (Over.mk B.immersion.normalConeToBase).left⟩).toFunctor.obj
      ⟨⟨𝟙 (Over.mk B.immersion.normalConeToBase).left⟩⟩
  let y : V.total.toSchPseudofunctor.CoGrothendieck :=
    ⟨(Over.mk B.immersion.normalConeToBase).left, yf⟩
  let target : (map w.left).obj ((map V.proj).obj y) ⟶ schemePointObject B.t :=
    (map w.left).map ((coGrothendieckMapIso χ).hom.app (schemePointObject cB)) ≫
      (coGrothendieckMapIso hcomm).hom.app (schemePointObject cB) ≫
      (map D.projection.left).map δ ≫ cTerm
  obtain ⟨hterm⟩ := B.cartesian
  obtain ⟨m_canon, hm_canon_eq⟩ : ∃ m_canon : (map V.proj).obj y ⟶ B.u,
      (map w.left).map m_canon ≫ B.arrow = target :=
    ⟨(hterm.from (CostructuredArrow.mk target)).left, CostructuredArrow.w _⟩
  have hθ_base : ((coGrothendieckMapIso θ).hom.app pt_cB).base = 𝟙 _ :=
    (congrArg (fun k => k.base) (coGrothendieckMapIso_hom_app θ pt_cB)).trans (ι_map_base _ _ _)
  have hσ_base : ((coGrothendieckMapIso σ).hom.app pt_dB).base = 𝟙 _ :=
    (congrArg (fun k => k.base) (coGrothendieckMapIso_hom_app σ pt_dB)).trans (ι_map_base _ _ _)
  have hδ_base : δ.base = s :=
    (congrArg (fun k => k.base) hδ_def).trans
      ((congrArg₂ (· ≫ ·) hθ_base (evalArrow_base dB s)).trans (Category.id_comp s))
  have hcTerm_base : cTerm.base = g0 :=
    (congrArg (fun k => k.base) hcTerm_def).trans
      ((congrArg₂ (· ≫ ·) hσ_base (evalArrow_base B.t g0)).trans (Category.id_comp g0))
  have hm_canon : m_canon.base = (Over.mk B.immersion.normalConeToBase).hom := by
    have hbase : m_canon.base ≫ B.immersion =
        ((coGrothendieckMapIso χ).hom.app (schemePointObject cB)).base ≫
          ((coGrothendieckMapIso hcomm).hom.app (schemePointObject cB)).base ≫
          δ.base ≫ cTerm.base :=
      congrArg (fun k => k.base) hm_canon_eq
    have hχ_base : ((coGrothendieckMapIso χ).hom.app (schemePointObject cB)).base = 𝟙 _ :=
      (congrArg (fun k => k.base) (coGrothendieckMapIso_hom_app χ (schemePointObject cB))).trans
        (ι_map_base _ _ _)
    have hhcomm_base : ((coGrothendieckMapIso hcomm).hom.app (schemePointObject cB)).base = 𝟙 _ :=
      (congrArg (fun k => k.base) (coGrothendieckMapIso_hom_app hcomm (schemePointObject cB))).trans
        (ι_map_base _ _ _)
    have hbase' : m_canon.base ≫ B.immersion =
        (Over.mk B.immersion.normalConeToBase).hom ≫ B.immersion :=
      hbase.trans
        ((congrArg₂ (· ≫ ·) hχ_base
          ((congrArg₂ (· ≫ ·) hhcomm_base (congrArg₂ (· ≫ ·) hδ_base hcTerm_base)).trans
            (Category.id_comp _))).trans
          ((Category.id_comp _).trans hsg))
    exact (cancel_mono B.immersion).1 hbase'
  have hm_canon_base' : m_canon.base =
      eqToHom (rfl : ((map V.proj).obj y).base = B.immersion.normalCone) ≫
        B.immersion.normalConeToBase ≫ eqToHom (rfl : B.u.base = B.u.base).symm :=
    hm_canon.trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  have ha_m_base' : a_m.base =
      eqToHom (rfl : ((map V.proj).obj y).base = B.immersion.normalCone) ≫
        B.immersion.normalConeToBase ≫ eqToHom (rfl : B.u.base = B.u.base).symm :=
    ha_m.trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  have hstep7 := exists_aut_of_normalCone_arrows W hW.1 hW.2.1 B.immersion B.u rfl
    ((map V.proj).obj y) rfl m_canon a_m hm_canon_base' ha_m_base'
  rcases hstep7 with ⟨δ_aut, hδ_aut, hmeq⟩
  have hstep8 := bundleChartMorphism_comp_verticalAut V B.immersion a_m ha_m q hmap δ_aut hδ_aut
  rcases hstep8 with ⟨q_canon, hq_canon⟩
  refine ⟨σ, θ, δ, cTerm, m_canon, hm_canon, q_canon, hδ_def, hcTerm_def, hm_canon_eq, ?_⟩
  have htr : ∀ (k₁ k₂ : (map V.proj).obj y ⟶ B.u) (hk : k₁ = k₂)
      (hk₁ : k₁.base = B.immersion.normalConeToBase) (hk₂ : k₂.base = B.immersion.normalConeToBase),
      (Over.isoMk (Iso.refl _) ((Category.id_comp k₁.base).trans hk₁) :
        Over.mk B.immersion.normalConeToBase ≅ Over.mk k₁.base).hom ≫
        bundleChartMorphism V k₁ =
      (Over.isoMk (Iso.refl _) ((Category.id_comp k₂.base).trans hk₂) :
        Over.mk B.immersion.normalConeToBase ≅ Over.mk k₂.base).hom ≫
        bundleChartMorphism V k₂ := by
    intro k₁ k₂ hk hk₁ hk₂; subst hk; rfl
  have hk₂ : (a_m ≫ δ_aut.hom).base = B.immersion.normalConeToBase :=
    (congrArg (a_m.base ≫ ·) hδ_aut).trans ((Category.comp_id a_m.base).trans ha_m)
  exact (htr m_canon (a_m ≫ δ_aut.hom) hmeq hm_canon hk₂).trans hq_canon

/-- **Unique local bundle isomorphism intertwining normal-cone embeddings.**
Given two vector bundles `V` (module `E`) on `Z` and `V'` (module `E'`) on `Z'`, a stack morphism
`e : Z ⟶ Z'`, a closed immersion `i : u.base ⟶ P`, arrows `a : proj(y) ⟶ u` and
`b : proj'(y') ⟶ e(u)` over `i.normalConeToBase`, and a vertical arrow `θ : e(proj(y)) ⟶ proj'(y')`
with `θ ≫ b = e(a)`, if both `bundleChartMorphism V a` and `bundleChartMorphism V' b` equal
`normalConeToTotalSpace` for isomorphisms `q` and `q'`, then there is a unique morphism
`ψ : E|_u ⟶ E'|_{e(u)}` intertwining `V.universal` at `y` with `V'.universal` at `y'` via `θ`,
and this unique morphism is an isomorphism. -/
theorem exists_unique_chartIso_of_normalCone {Z Z' : StackInGroupoids.{u}}
    {hZ : IsDeligneMumford Z} {hZ' : IsDeligneMumford Z'} {d : ℕ}
    (e : StackInGroupoids.Hom Z Z')
    {E : StackFiniteLocallyFreeModule Z} {E' : StackFiniteLocallyFreeModule Z'}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection Z hZ d E)
    (V' : AlgebraicVectorBundleTotalSpaceZeroSection Z' hZ' d E')
    {P : Scheme.{u}} {u : Z.toSchPseudofunctor.CoGrothendieck}
    (i : u.base ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    {yf : V.total.toSchPseudofunctor.obj ⟨op (Over.mk i.normalConeToBase).left⟩}
    {y'f : V'.total.toSchPseudofunctor.obj ⟨op (Over.mk i.normalConeToBase).left⟩}
    (a : (map V.proj).obj (⟨(Over.mk i.normalConeToBase).left, yf⟩ :
      V.total.toSchPseudofunctor.CoGrothendieck) ⟶ u)
    (ha : a.base = i.normalConeToBase)
    (b : (map V'.proj).obj (⟨(Over.mk i.normalConeToBase).left, y'f⟩ :
      V'.total.toSchPseudofunctor.CoGrothendieck) ⟶ (map e).obj u)
    (hb : b.base = i.normalConeToBase)
    (θ : (map e).obj ((map V.proj).obj (⟨(Over.mk i.normalConeToBase).left, yf⟩ :
      V.total.toSchPseudofunctor.CoGrothendieck)) ⟶
      (map V'.proj).obj (⟨(Over.mk i.normalConeToBase).left, y'f⟩ :
        V'.total.toSchPseudofunctor.CoGrothendieck))
    (hθ_base : θ.base = 𝟙 (Over.mk i.normalConeToBase).left)
    (hθ_comp : θ ≫ b = (map e).map a)
    (q : (E.pullback u).dual.obj ≅ i.conormal.obj)
    (q' : (E'.pullback ((map e).obj u)).dual.obj ≅ i.conormal.obj)
    (hmap : (Over.isoMk (Iso.refl (Over.mk i.normalConeToBase).left)
        ((Category.id_comp a.base).trans ha) :
        Over.mk i.normalConeToBase ≅ Over.mk a.base).hom ≫
        bundleChartMorphism V a =
      normalConeToTotalSpace i (E.pullback u) q.hom)
    (hmap' : (Over.isoMk (Iso.refl (Over.mk i.normalConeToBase).left)
        ((Category.id_comp b.base).trans hb) :
        Over.mk i.normalConeToBase ≅ Over.mk b.base).hom ≫
        bundleChartMorphism V' b =
      normalConeToTotalSpace i (E'.pullback ((map e).obj u)) q'.hom) :
    let y : V.total.toSchPseudofunctor.CoGrothendieck := ⟨(Over.mk i.normalConeToBase).left, yf⟩
    let y' : V'.total.toSchPseudofunctor.CoGrothendieck := ⟨(Over.mk i.normalConeToBase).left, y'f⟩
    ∃ ψ : E.pullback u ≅ E'.pullback ((map e).obj u),
      chartSectionTransfer e E E' a ψ.hom (V.universal.1 (op y)) =
        (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map θ.op
          (V'.universal.1 (op y')) ∧
      ∀ ψ' : E.pullback u ⟶ E'.pullback ((map e).obj u),
        chartSectionTransfer e E E' a ψ' (V.universal.1 (op y)) =
          (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map θ.op
            (V'.universal.1 (op y')) →
        ψ' = ψ.hom := by
  intro y y'
  obtain ⟨ψ, hψ, hψ_uniq⟩ := exists_unique_bundleIso_intertwining_normalConeToTotalSpace i
    (E.pullback u) (E'.pullback ((map e).obj u)) q q'
  let iso_a : Over.mk i.normalConeToBase ≅ Over.mk a.base :=
    Over.isoMk (Iso.refl _) ((Category.id_comp a.base).trans ha)
  let iso_b : Over.mk i.normalConeToBase ≅ Over.mk b.base :=
    Over.isoMk (Iso.refl _) ((Category.id_comp b.base).trans hb)
  have hV_sec : V.universal.1 (op y) =
      bundleChartSection E a (iso_a.inv ≫ normalConeToTotalSpace i (E.pullback u) q.hom) :=
    (bundleChartMorphism_eq_iff V a _).1 ((Iso.eq_inv_comp iso_a).2 hmap)
  have hV'_sec : V'.universal.1 (op y') =
      bundleChartSection E' b
        (iso_b.inv ≫ normalConeToTotalSpace i (E'.pullback ((map e).obj u)) q'.hom) :=
    (bundleChartMorphism_eq_iff V' b _).1 ((Iso.eq_inv_comp iso_b).2 hmap')
  have hRHS : (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map θ.op
        (V'.universal.1 (op y')) =
      bundleChartSection E' ((map e).map a)
        (iso_a.inv ≫ normalConeToTotalSpace i (E'.pullback ((map e).obj u)) q'.hom) := by
    refine (congrArg ((E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map θ.op)
      hV'_sec).trans ?_
    refine (map_bundleChartSection E' θ b _).trans ?_
    let X' := (MorphismProperty.Over.forget _ _ ((map e).obj u).base).obj
      ((totalSpaceScheme ((map e).obj u).base).obj (E'.pullback ((map e).obj u)))
    have htr : ∀ (k₁ k₂ : (map e).obj ((map V.proj).obj y) ⟶ (map e).obj u) (hk : k₁ = k₂)
        (t₁ : Over.mk k₁.base ⟶ X') (t₂ : Over.mk k₂.base ⟶ X'),
        t₁.left = t₂.left → bundleChartSection E' k₁ t₁ = bundleChartSection E' k₂ t₂ := by
      intro k₁ k₂ hk t₁ t₂ ht; subst hk; congr 1; exact Over.OverMorphism.ext ht
    refine htr (θ ≫ b) ((map e).map a) hθ_comp _ _ ?_
    exact (congrArg₂ (· ≫ ·) hθ_base (Category.id_comp _)).trans
      ((Category.id_comp _).trans (Category.id_comp _).symm)
  have hLHS : ∀ ψ' : E.pullback u ⟶ E'.pullback ((map e).obj u),
      chartSectionTransfer e E E' a ψ' (V.universal.1 (op y)) =
        bundleChartSection E' ((map e).map a)
          ((iso_a.inv ≫ normalConeToTotalSpace i (E.pullback u) q.hom) ≫
            (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map ψ')) := fun ψ' =>
    (congrArg (chartSectionTransfer e E E' a ψ') hV_sec).trans
      (chartSectionTransfer_bundleChartSection e E E' a ψ'
        (iso_a.inv ≫ normalConeToTotalSpace i (E.pullback u) q.hom))
  refine ⟨ψ, ?_, fun ψ' hψ' => ?_⟩
  · exact (hLHS ψ.hom).trans
      ((congrArg (bundleChartSection E' ((map e).map a))
        ((Category.assoc _ _ _).trans (congrArg (iso_a.inv ≫ ·) hψ))).trans hRHS.symm)
  · have hinj : ∀ (t₁ t₂ : Over.mk ((map e).map a).base ⟶
          (MorphismProperty.Over.forget _ _ ((map e).obj u).base).obj
            ((totalSpaceScheme ((map e).obj u).base).obj (E'.pullback ((map e).obj u)))),
        bundleChartSection E' ((map e).map a) t₁ = bundleChartSection E' ((map e).map a) t₂ →
        t₁ = t₂ := fun t₁ t₂ h =>
      ((bundleChartSection_eq_iff E' ((map e).map a) t₁ _).1 h).symm.trans
        ((bundleChartSection_eq_iff E' ((map e).map a) t₂ _).1 rfl)
    have hOver : (iso_a.inv ≫ normalConeToTotalSpace i (E.pullback u) q.hom) ≫
          (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map ψ') =
        iso_a.inv ≫ normalConeToTotalSpace i (E'.pullback ((map e).obj u)) q'.hom :=
      hinj _ _ ((hLHS ψ').symm.trans (hψ'.trans hRHS))
    have hOver' : iso_a.inv ≫ normalConeToTotalSpace i (E.pullback u) q.hom ≫
          (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map ψ') =
        iso_a.inv ≫ normalConeToTotalSpace i (E'.pullback ((map e).obj u)) q'.hom :=
      (Category.assoc _ _ _).symm.trans hOver
    have hnc : normalConeToTotalSpace i (E.pullback u) q.hom ≫
        (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map ψ') =
      normalConeToTotalSpace i (E'.pullback ((map e).obj u)) q'.hom :=
      (Category.id_comp _).symm.trans
        ((congrArg (· ≫ _) iso_a.hom_inv_id.symm).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (iso_a.hom ≫ ·) hOver').trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _) iso_a.hom_inv_id).trans (Category.id_comp _))))))
    exact hψ_uniq ψ' hnc

end HodgeAtoms.Stack
