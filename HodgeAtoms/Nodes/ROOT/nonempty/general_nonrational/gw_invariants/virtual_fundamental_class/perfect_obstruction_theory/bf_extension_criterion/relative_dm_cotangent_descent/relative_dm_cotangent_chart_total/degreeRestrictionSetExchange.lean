module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionSectionPair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuous

import StacksFrontier.CategoryTheory.Sites.Cohomology.LocallyQuasiCompact.QcComparisonNaturality

public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- Degreewise direct-image comparison. -/
def degreeRestriction_setDirectIso
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ) :
  letI : (SimplicialSpaceEtaleSite.degreeInclusion X n).IsContinuous
      (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology X) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf X n H)⟩
  letI : (SimplicialSpaceEtaleSite.degreeInclusion Y n).IsContinuous
      (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology Y) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf Y n H)⟩
  let F := SimplicialSpaceEtaleSite.degreeInclusion X n
  let FY := SimplicialSpaceEtaleSite.degreeInclusion Y n
  let J := SimplicialSpaceEtaleSite.topology X
  let JY := SimplicialSpaceEtaleSite.topology Y
  let K := etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor
  let KY := etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor
  let g := (Ringed a).geometric
  let gn := (inducedEtaleRingedToposMorphism (SpaceMap (a.app n))
    (algebraicSpace_isDeligneMumford (Y.obj n))
    (algebraicSpace_isDeligneMumford (X.obj n))).geometric
  let resX := F.sheafPushforwardContinuous (Type (u + 1)) K J
  let resY := FY.sheafPushforwardContinuous (Type (u + 1)) KY JY
  g.R ⋙ resY ≅ resX ⋙ gn.R := by
  letI : (SimplicialSpaceEtaleSite.degreeInclusion X n).IsContinuous
      (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology X) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf X n H)⟩
  letI : (SimplicialSpaceEtaleSite.degreeInclusion Y n).IsContinuous
      (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology Y) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf Y n H)⟩
  let F := SimplicialSpaceEtaleSite.degreeInclusion X n
  let FY := SimplicialSpaceEtaleSite.degreeInclusion Y n
  let J := SimplicialSpaceEtaleSite.topology X
  let JY := SimplicialSpaceEtaleSite.topology Y
  let K := etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor
  let KY := etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor
  let g := (Ringed a).geometric
  let gn := (inducedEtaleRingedToposMorphism (SpaceMap (a.app n))
    (algebraicSpace_isDeligneMumford (Y.obj n))
    (algebraicSpace_isDeligneMumford (X.obj n))).geometric
  let resX := F.sheafPushforwardContinuous (Type (u + 1)) K J
  let resY := FY.sheafPushforwardContinuous (Type (u + 1)) KY JY
  letI : F.IsCocontinuous K J := degreeInclusion_isCocontinuous X n
  letI : FY.IsCocontinuous KY JY := degreeInclusion_isCocontinuous Y n
  let p := SimplicialSpaceEtaleSite.pullbackFunctor a
  let pn := SimplicialSpaceEtaleSite.degreePullbackFunctor a n
  let esq := degreePullbackSquareIso a n
  refine NatIso.ofComponents (fun H => ObjectProperty.isoMk _ ?_) ?_
  · exact (Functor.isoWhiskerRight (NatIso.op esq.symm) H.obj) ≪≫
      (inducedEtaleR_iso_degreePullback_app a n (resX.obj H)).symm
  · intro H₁ H₂ f
    apply Sheaf.hom_ext
    ext Vop x
    cases Vop with | op V =>
      change (inducedEtaleR_iso_degreePullback_app a n (resX.obj H₂)).inv.app (op V)
          (H₂.obj.map (esq.inv.app V).op (f.hom.app _ x)) =
        (inducedEtaleR_iso_degreePullback_app a n (resX.obj H₁)).inv.app (op V)
          (H₁.obj.map (esq.inv.app V).op x) ≫ resX.map f
      let z₁ : (resX.obj H₁).obj.obj (op (pn.obj V)) :=
        H₁.obj.map (esq.inv.app V).op x
      let z₂ : (resX.obj H₂).obj.obj (op (pn.obj V)) :=
        H₂.obj.map (esq.inv.app V).op (f.hom.app _ x)
      have hz : (resX.map f).hom.app (op (pn.obj V)) z₁ = z₂ :=
        NatTrans.naturality_apply f.hom (esq.inv.app V).op x
      have h₁ := inducedEtaleR_iso_degreePullback_inv_apply a n (resX.obj H₂) V z₂
      have h₂ := congrArg (fun z => (inducedEtaleR_equiv_degreePullback a n (resX.obj H₂) V).symm z) hz.symm
      have h₃ := (inducedEtaleR_equiv_degreePullback_symm_natural a n (resX.map f) V z₁).symm
      have h₄ := congrArg (fun m => m ≫ resX.map f)
        (inducedEtaleR_iso_degreePullback_inv_apply a n (resX.obj H₁) V z₁).symm
      exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- The degreewise inverse-image comparison is an isomorphism. -/
theorem degreeRestriction_setInverseMap_isIso
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ) :
  letI : (SimplicialSpaceEtaleSite.degreeInclusion X n).IsContinuous
      (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology X) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf X n H)⟩
  letI : (SimplicialSpaceEtaleSite.degreeInclusion Y n).IsContinuous
      (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology Y) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf Y n H)⟩
  let F := SimplicialSpaceEtaleSite.degreeInclusion X n
  let FY := SimplicialSpaceEtaleSite.degreeInclusion Y n
  let J := SimplicialSpaceEtaleSite.topology X
  let JY := SimplicialSpaceEtaleSite.topology Y
  let K := etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor
  let KY := etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor
  let g := (Ringed a).geometric
  let gn := (inducedEtaleRingedToposMorphism (SpaceMap (a.app n))
    (algebraicSpace_isDeligneMumford (Y.obj n))
    (algebraicSpace_isDeligneMumford (X.obj n))).geometric
  let resX := F.sheafPushforwardContinuous (Type (u + 1)) K J
  let resY := FY.sheafPushforwardContinuous (Type (u + 1)) KY JY
  IsIso ((mateEquiv g.adj gn.adj).symm (degreeRestriction_setDirectIso a n).hom) := by
  letI : (SimplicialSpaceEtaleSite.degreeInclusion X n).IsContinuous
      (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology X) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf X n H)⟩
  letI : (SimplicialSpaceEtaleSite.degreeInclusion Y n).IsContinuous
      (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology Y) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf Y n H)⟩
  let F := SimplicialSpaceEtaleSite.degreeInclusion X n
  let FY := SimplicialSpaceEtaleSite.degreeInclusion Y n
  let J := SimplicialSpaceEtaleSite.topology X
  let JY := SimplicialSpaceEtaleSite.topology Y
  let K := etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor
  let KY := etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor
  let g := (Ringed a).geometric
  let gn := (inducedEtaleRingedToposMorphism (SpaceMap (a.app n))
    (algebraicSpace_isDeligneMumford (Y.obj n))
    (algebraicSpace_isDeligneMumford (X.obj n))).geometric
  let resX := F.sheafPushforwardContinuous (Type (u + 1)) K J
  let resY := FY.sheafPushforwardContinuous (Type (u + 1)) KY JY
  letI : F.IsCocontinuous K J := degreeInclusion_isCocontinuous X n
  letI : FY.IsCocontinuous KY JY := degreeInclusion_isCocontinuous Y n
  let p := SimplicialSpaceEtaleSite.pullbackFunctor a
  let pn := SimplicialSpaceEtaleSite.degreePullbackFunctor a n
  let esq := degreePullbackSquareIso a n
  let eStar := degreeRestriction_setDirectIso a n
  let α_nat := (mateEquiv g.adj gn.adj).symm eStar.hom
  change IsIso α_nat
  let adjX : resX ⊣ F.sheafPushforwardCocontinuous (Type (u + 1)) K J :=
    F.sheafAdjunctionCocontinuous (Type (u + 1)) K J
  let adjY : resY ⊣ FY.sheafPushforwardCocontinuous (Type (u + 1)) KY JY :=
    FY.sheafAdjunctionCocontinuous (Type (u + 1)) KY JY
  let adj1 : resY ⋙ gn.L ⊣ gn.R ⋙ FY.sheafPushforwardCocontinuous (Type (u + 1)) KY JY :=
    adjY.comp gn.adj
  let adj2 : g.L ⋙ resX ⊣ F.sheafPushforwardCocontinuous (Type (u + 1)) K J ⋙ g.R :=
    g.adj.comp adjX
  let μ_nat := conjugateEquiv adj2 adj1 α_nat
  have hμ_iso : IsIso μ_nat := by
    let resX_R := F.sheafPushforwardCocontinuous (Type (u + 1)) K J
    let resY_R := FY.sheafPushforwardCocontinuous (Type (u + 1)) KY JY
    -- Collapse the conjugate of α_nat to the 3-term unit/eStar/counit formula
    have hμ_eq : ∀ H : Sheaf K (Type (u + 1)),
        μ_nat.app H =
          adjY.unit.app (g.R.obj (resX_R.obj H)) ≫
          resY_R.map (eStar.hom.app (resX_R.obj H)) ≫
          resY_R.map (gn.R.map (adjX.counit.app H)) := by
      intro H
      dsimp only [μ_nat, adj1, adj2]
      rw [conjugateEquiv_apply_app]
      dsimp only [α_nat]
      rw [Stacks.CategoryTheory.mateEquiv_symm_app]
      dsimp only [Adjunction.comp_unit_app, Adjunction.comp_counit_app,
        Functor.comp_obj, Functor.comp_map]
      have h1 : resY_R.map (gn.adj.unit.app (resY.obj (g.R.obj (resX_R.obj H)))) ≫
          resY_R.map (gn.R.map (gn.L.map (resY.map (g.adj.unit.app (g.R.obj (resX_R.obj H)))))) ≫
          resY_R.map (gn.R.map (gn.L.map (eStar.hom.app (g.L.obj (g.R.obj (resX_R.obj H)))))) ≫
          resY_R.map (gn.R.map (gn.adj.counit.app (resX.obj (g.L.obj (g.R.obj (resX_R.obj H)))))) =
          resY_R.map (resY.map (g.adj.unit.app (g.R.obj (resX_R.obj H)))) ≫
          resY_R.map (eStar.hom.app (g.L.obj (g.R.obj (resX_R.obj H)))) := by
        rw [← resY_R.map_comp, ← resY_R.map_comp, ← resY_R.map_comp, ← resY_R.map_comp]
        congr 1
        have hn1 : resY.map (g.adj.unit.app (g.R.obj (resX_R.obj H))) ≫
              gn.adj.unit.app (resY.obj (g.R.obj (g.L.obj (g.R.obj (resX_R.obj H))))) =
            gn.adj.unit.app (resY.obj (g.R.obj (resX_R.obj H))) ≫
              gn.R.map (gn.L.map (resY.map (g.adj.unit.app (g.R.obj (resX_R.obj H))))) :=
          gn.adj.unit.naturality (resY.map (g.adj.unit.app (g.R.obj (resX_R.obj H))))
        have hn2 : eStar.hom.app (g.L.obj (g.R.obj (resX_R.obj H))) ≫
              gn.adj.unit.app (gn.R.obj (resX.obj (g.L.obj (g.R.obj (resX_R.obj H))))) =
            gn.adj.unit.app (resY.obj (g.R.obj (g.L.obj (g.R.obj (resX_R.obj H))))) ≫
              gn.R.map (gn.L.map (eStar.hom.app (g.L.obj (g.R.obj (resX_R.obj H))))) :=
          gn.adj.unit.naturality (eStar.hom.app (g.L.obj (g.R.obj (resX_R.obj H))))
        have htri_gn : gn.adj.unit.app (gn.R.obj (resX.obj (g.L.obj (g.R.obj (resX_R.obj H))))) ≫
              gn.R.map (gn.adj.counit.app (resX.obj (g.L.obj (g.R.obj (resX_R.obj H))))) = 𝟙 _ :=
          gn.adj.right_triangle_components (resX.obj (g.L.obj (g.R.obj (resX_R.obj H))))
        rw [← Category.assoc, ← hn1, Category.assoc, ← Category.assoc (gn.adj.unit.app _),
          ← hn2, Category.assoc, htri_gn]
        exact congrArg (resY.map (g.adj.unit.app (g.R.obj (resX_R.obj H))) ≫ ·)
          (Category.comp_id _)
      have h2 : resY_R.map (resY.map (g.adj.unit.app (g.R.obj (resX_R.obj H)))) ≫
          resY_R.map (eStar.hom.app (g.L.obj (g.R.obj (resX_R.obj H)))) ≫
          resY_R.map (gn.R.map (resX.map (g.adj.counit.app (resX_R.obj H)))) =
          resY_R.map (eStar.hom.app (resX_R.obj H)) := by
        rw [← resY_R.map_comp, ← resY_R.map_comp]
        congr 1
        have hn : resY.map (g.R.map (g.adj.counit.app (resX_R.obj H))) ≫
              eStar.hom.app (resX_R.obj H) =
            eStar.hom.app (g.L.obj (g.R.obj (resX_R.obj H))) ≫
              gn.R.map (resX.map (g.adj.counit.app (resX_R.obj H))) :=
          eStar.hom.naturality (g.adj.counit.app (resX_R.obj H))
        have htri_g : g.adj.unit.app (g.R.obj (resX_R.obj H)) ≫
              g.R.map (g.adj.counit.app (resX_R.obj H)) = 𝟙 _ :=
          g.adj.right_triangle_components (resX_R.obj H)
        rw [← hn, ← Category.assoc, ← resY.map_comp, htri_g, resY.map_id, Category.id_comp]
      calc adjY.unit.app (g.R.obj (resX_R.obj H)) ≫
            resY_R.map (gn.adj.unit.app (resY.obj (g.R.obj (resX_R.obj H)))) ≫
            resY_R.map (gn.R.map (
              gn.L.map (resY.map (g.adj.unit.app (g.R.obj (resX_R.obj H)))) ≫
              gn.L.map (eStar.hom.app (g.L.obj (g.R.obj (resX_R.obj H)))) ≫
              gn.adj.counit.app (resX.obj (g.L.obj (g.R.obj (resX_R.obj H)))))) ≫
            resY_R.map (gn.R.map (resX.map (g.adj.counit.app (resX_R.obj H)) ≫ adjX.counit.app H))
          = adjY.unit.app (g.R.obj (resX_R.obj H)) ≫
            (resY_R.map (gn.adj.unit.app (resY.obj (g.R.obj (resX_R.obj H)))) ≫
              resY_R.map (gn.R.map (gn.L.map (resY.map (g.adj.unit.app (g.R.obj (resX_R.obj H)))))) ≫
              resY_R.map (gn.R.map (gn.L.map (eStar.hom.app (g.L.obj (g.R.obj (resX_R.obj H)))))) ≫
              resY_R.map (gn.R.map (gn.adj.counit.app (resX.obj (g.L.obj (g.R.obj (resX_R.obj H))))))) ≫
            (resY_R.map (gn.R.map (resX.map (g.adj.counit.app (resX_R.obj H)))) ≫
              resY_R.map (gn.R.map (adjX.counit.app H))) := by
            simp only [Functor.map_comp, Category.assoc]
        _ = adjY.unit.app (g.R.obj (resX_R.obj H)) ≫
            (resY_R.map (resY.map (g.adj.unit.app (g.R.obj (resX_R.obj H)))) ≫
              resY_R.map (eStar.hom.app (g.L.obj (g.R.obj (resX_R.obj H)))) ≫
              resY_R.map (gn.R.map (resX.map (g.adj.counit.app (resX_R.obj H))))) ≫
            resY_R.map (gn.R.map (adjX.counit.app H)) := by
            rw [h1]; simp only [Category.assoc]
        _ = adjY.unit.app (g.R.obj (resX_R.obj H)) ≫
            resY_R.map (eStar.hom.app (resX_R.obj H)) ≫
            resY_R.map (gn.R.map (adjX.counit.app H)) := by
            rw [h2]
    have : ∀ H : Sheaf K (Type (u + 1)), IsIso (μ_nat.app H) := fun H => by
      have : ∀ U : SimplicialSpaceEtaleSite Y, IsIso ((μ_nat.app H).hom.app (op U)) := by
        intro U
        rw [ConcreteCategory.isIso_iff_bijective]
        let eDom := degreeInclusion_ran_equiv n H.obj (p.obj U)
        let eCod := (degreeInclusion_ran_equiv n (gn.R.obj H).obj U).trans
          (Equiv.piCongrRight (fun α => inducedEtaleR_equiv_degreePullback a n H (fiberPullback n U α)))
        have hcomp_eq : ∀ s : (resX_R.obj H).obj.obj (op (p.obj U)),
            eCod ((μ_nat.app H).hom.app (op U) s) =
            fun α => H.obj.map (fiberPullback_paste_iso a n U α).choose.hom.op (eDom s α) := by
          intro s
          funext α
          let V₀ := fiberPullback n U α
          let W₀ := fiberPullback n (p.obj U) α
          let ePaste := (fiberPullback_paste_iso a n U α).choose
          have hfac := (fiberPullback_paste_iso a n U α).choose_spec
          let m := eStar.hom.app (resX_R.obj H) ≫ gn.R.map (adjX.counit.app H)
          -- Cancel adjY.unit with FY.op.ranCounit and pull out m
          have hstep1 :
              ((FY.op.ranCounit.app (gn.R.obj H).obj).app (op V₀))
                ((FY.op.ran.obj (gn.R.obj H).obj).map (fiberPullbackMap n U α).op
                  (((adjY.unit.app (g.R.obj (resX_R.obj H)) ≫ resY_R.map m).hom.app (op U)) s)) =
              (m.hom.app (op V₀))
                ((resX_R.obj H).obj.map (p.map (fiberPullbackMap n U α)).op s) := by
            have hnat1 : ((FY.op.ran.obj (gn.R.obj H).obj).map (fiberPullbackMap n U α).op)
                  (((resY_R.map m).hom.app (op U))
                    (((adjY.unit.app (g.R.obj (resX_R.obj H))).hom.app (op U)) s)) =
                ((resY_R.map m).hom.app (op (FY.obj V₀)))
                  (((FY.op.ran.obj (resY.obj (g.R.obj (resX_R.obj H))).obj).map
                      (fiberPullbackMap n U α).op)
                    (((adjY.unit.app (g.R.obj (resX_R.obj H))).hom.app (op U)) s)) :=
              (NatTrans.naturality_apply (resY_R.map m).hom (fiberPullbackMap n U α).op _).symm
            rw [show (((adjY.unit.app (g.R.obj (resX_R.obj H)) ≫ resY_R.map m).hom.app (op U)) s) =
              ((resY_R.map m).hom.app (op U))
                (((adjY.unit.app (g.R.obj (resX_R.obj H))).hom.app (op U)) s) from rfl, hnat1]
            have hnat_c : ((FY.op.ranCounit.app (gn.R.obj H).obj).app (op V₀))
                  (((resY_R.map m).hom.app (op (FY.obj V₀)))
                    (((FY.op.ran.obj (resY.obj (g.R.obj (resX_R.obj H))).obj).map
                        (fiberPullbackMap n U α).op)
                      (((adjY.unit.app (g.R.obj (resX_R.obj H))).hom.app (op U)) s))) =
                (m.hom.app (op V₀))
                  (((FY.op.ranCounit.app (resY.obj (g.R.obj (resX_R.obj H))).obj).app (op V₀))
                    (((FY.op.ran.obj (resY.obj (g.R.obj (resX_R.obj H))).obj).map
                        (fiberPullbackMap n U α).op)
                      (((adjY.unit.app (g.R.obj (resX_R.obj H))).hom.app (op U)) s))) := by
              exact ConcreteCategory.congr_hom
                (NatTrans.congr_app (FY.op.ranCounit.naturality m.hom) (op V₀)) _
            rw [hnat_c]
            congr 1
            have hu_nat :
                ((FY.op.ran.obj (resY.obj (g.R.obj (resX_R.obj H))).obj).map
                    (fiberPullbackMap n U α).op)
                  (((adjY.unit.app (g.R.obj (resX_R.obj H))).hom.app (op U)) s) =
                ((adjY.unit.app (g.R.obj (resX_R.obj H))).hom.app (op (FY.obj V₀)))
                  ((resX_R.obj H).obj.map (p.map (fiberPullbackMap n U α)).op s) :=
              (NatTrans.naturality_apply (adjY.unit.app (g.R.obj (resX_R.obj H))).hom
                (fiberPullbackMap n U α).op s).symm
            rw [hu_nat]
            have hu_eq : (adjY.unit.app (g.R.obj (resX_R.obj H))).hom =
                (FY.op.ranAdjunction (Type (u + 1))).unit.app (g.R.obj (resX_R.obj H)).obj :=
              Functor.sheafAdjunctionCocontinuous_unit_app_hom FY (Type (u + 1)) KY JY _
            rw [hu_eq]
            exact ConcreteCategory.congr_hom
              (Functor.ranCounit_app_app_ranAdjunction_unit_app_app FY.op
                (g.R.obj (resX_R.obj H)).obj (op V₀))
              ((resX_R.obj H).obj.map (p.map (fiberPullbackMap n U α)).op s)
          -- Apply inducedEtaleR_equiv_degreePullback to m = eStar ≫ gn.R adjX.counit
          have hstep2 :
              (inducedEtaleR_equiv_degreePullback a n H V₀)
                ((m.hom.app (op V₀))
                  ((resX_R.obj H).obj.map (p.map (fiberPullbackMap n U α)).op s)) =
              ((F.op.ranCounit.app H.obj).app (op (pn.obj V₀)))
                ((F.op.ran.obj H.obj).map (esq.inv.app V₀ ≫ p.map (fiberPullbackMap n U α)).op s) := by
            have hnat_ev : ∀ y : (gn.R.obj (resX.obj (resX_R.obj H))).obj.obj (op V₀),
                (inducedEtaleR_equiv_degreePullback a n H V₀)
                  ((gn.R.map (adjX.counit.app H)).hom.app (op V₀) y) =
                (adjX.counit.app H).hom.app (op (pn.obj V₀))
                  ((inducedEtaleR_equiv_degreePullback a n (resX.obj (resX_R.obj H)) V₀) y) := by
              intro y
              exact inducedEtaleR_equiv_degreePullback_natural a n (adjX.counit.app H) V₀ y
            have heS :
                (inducedEtaleR_equiv_degreePullback a n (resX.obj (resX_R.obj H)) V₀)
                  ((eStar.hom.app (resX_R.obj H)).hom.app (op V₀)
                    ((resX_R.obj H).obj.map (p.map (fiberPullbackMap n U α)).op s)) =
                (F.op.ran.obj H.obj).map (esq.inv.app V₀ ≫ p.map (fiberPullbackMap n U α)).op s := by
              have hinv :
                  (inducedEtaleR_equiv_degreePullback a n (resX.obj (resX_R.obj H)) V₀)
                    ((eStar.hom.app (resX_R.obj H)).hom.app (op V₀)
                      ((resX_R.obj H).obj.map (p.map (fiberPullbackMap n U α)).op s)) =
                  (resX_R.obj H).obj.map (esq.inv.app V₀).op
                    ((resX_R.obj H).obj.map (p.map (fiberPullbackMap n U α)).op s) :=
                by
                  let z : (resX.obj (resX_R.obj H)).obj.obj (op (pn.obj V₀)) :=
                    (resX_R.obj H).obj.map (esq.inv.app V₀).op
                      ((resX_R.obj H).obj.map (p.map (fiberPullbackMap n U α)).op s)
                  change (inducedEtaleR_equiv_degreePullback a n (resX.obj (resX_R.obj H)) V₀)
                    ((inducedEtaleR_iso_degreePullback_app a n (resX.obj (resX_R.obj H))).inv.app (op V₀) z) = z
                  exact (congrArg (inducedEtaleR_equiv_degreePullback a n (resX.obj (resX_R.obj H)) V₀)
                    (inducedEtaleR_iso_degreePullback_inv_apply a n (resX.obj (resX_R.obj H)) V₀ z)).trans
                      ((inducedEtaleR_equiv_degreePullback a n (resX.obj (resX_R.obj H)) V₀).apply_symm_apply z)
              exact hinv.trans (Functor.map_comp_apply (F.op.ran.obj H.obj)
                (p.map (fiberPullbackMap n U α)).op (esq.inv.app V₀).op s).symm
            have h2 : (adjX.counit.app H).hom = F.op.ranCounit.app H.obj :=
              Functor.sheafAdjunctionCocontinuous_counit_app_hom F (Type (u + 1)) K J H
            exact (hnat_ev _).trans ((congrArg ((adjX.counit.app H).hom.app (op (pn.obj V₀))) heS).trans
              (by rw [h2]; rfl))
          have hstep3 :
              ((F.op.ranCounit.app H.obj).app (op (pn.obj V₀)))
                ((F.op.ran.obj H.obj).map (esq.inv.app V₀ ≫ p.map (fiberPullbackMap n U α)).op s) =
              H.obj.map ePaste.hom.op (eDom s α) := by
            rw [← hfac, op_comp]
            have hDom : eDom s α =
                (F.op.ranCounit.app H.obj).app (op (fiberPullback n (p.obj U) α))
                  ((F.op.ran.obj H.obj).map (fiberPullbackMap n (p.obj U) α).op s) :=
              degreeInclusion_ran_equiv_apply n H.obj (p.obj U) s α
            exact (congrArg ((F.op.ranCounit.app H.obj).app (op (pn.obj V₀)))
              (Functor.map_comp_apply (F.op.ran.obj H.obj)
                (fiberPullbackMap n (p.obj U) α).op (F.map ePaste.hom).op s)).trans
              ((degreeInclusion_ranCounit_naturality (D := X) n H.obj ePaste.hom
                ((F.op.ran.obj H.obj).map (fiberPullbackMap n (p.obj U) α).op s)).trans
                  (congrArg (H.obj.map ePaste.hom.op) hDom.symm))
          have hstep_mu : (μ_nat.app H).hom.app (op U) s =
              ((adjY.unit.app (g.R.obj (resX_R.obj H)) ≫ resY_R.map m).hom.app (op U)) s := by
            have hμH := hμ_eq H
            have hμH' : μ_nat.app H =
                adjY.unit.app (g.R.obj (resX_R.obj H)) ≫ resY_R.map m := by
              simpa only [m, Category.assoc, resY_R.map_comp] using hμH
            exact congrArg (fun (k : g.R.obj (resX_R.obj H) ⟶ resY_R.obj (gn.R.obj H)) =>
              k.hom.app (op U) s) hμH'
          rw [hstep_mu]
          change (inducedEtaleR_equiv_degreePullback a n H V₀)
            (degreeInclusion_ran_equiv n (gn.R.obj H).obj U _ α) = _
          exact (congrArg (inducedEtaleR_equiv_degreePullback a n H V₀)
            (degreeInclusion_ran_equiv_apply (D := Y) n (gn.R.obj H).obj U _ α)).trans
              ((congrArg (inducedEtaleR_equiv_degreePullback a n H V₀) hstep1).trans
                (hstep2.trans hstep3))
        have hbij_rhs : Function.Bijective (fun (t : ∀ α : n ⟶ U.obj.right,
            H.obj.obj (op (fiberPullback n (p.obj U) α))) α =>
            H.obj.map (fiberPullback_paste_iso a n U α).choose.hom.op (t α)) := by
          refine ⟨fun t₁ t₂ h => funext fun α => ?_, fun u => ⟨fun α =>
            H.obj.map (fiberPullback_paste_iso a n U α).choose.inv.op (u α), funext fun α => ?_⟩⟩
          · have hα := congrFun h α
            have hi := congrArg (H.obj.map (fiberPullback_paste_iso a n U α).choose.inv.op) hα
            simpa only [← Functor.map_comp_apply, ← op_comp, Iso.inv_hom_id, op_id,
              H.obj.map_id, types_id_apply] using hi
          · simp only [← Functor.map_comp_apply, ← op_comp, Iso.hom_inv_id, op_id,
              H.obj.map_id, types_id_apply]
        have hfac_fn : (eCod ∘ fun s => (μ_nat.app H).hom.app (op U) s) =
            (fun t α => H.obj.map (fiberPullback_paste_iso a n U α).choose.hom.op (t α)) ∘ eDom :=
          funext hcomp_eq
        have hbij_comp : Function.Bijective (eCod ∘ fun s => (μ_nat.app H).hom.app (op U) s) := by
          rw [hfac_fn]
          exact hbij_rhs.comp eDom.bijective
        exact (Function.Bijective.of_comp_iff' eCod.bijective _).1 hbij_comp
      have : IsIso ((sheafToPresheaf JY (Type (u + 1))).map (μ_nat.app H)) :=
        NatIso.isIso_of_isIso_app (μ_nat.app H).hom
      exact isIso_of_fully_faithful (sheafToPresheaf JY (Type (u + 1))) (μ_nat.app H)
    exact NatIso.isIso_of_isIso_app μ_nat
  have := hμ_iso
  let iL := (conjugateIsoEquiv adj2 adj1).symm (asIso μ_nat)
  have hiL : iL.hom = α_nat := by
    rw [conjugateIsoEquiv_symm_apply_hom]
    exact (conjugateEquiv adj2 adj1).symm_apply_apply α_nat
  rw [← hiL]
  infer_instance


end HodgeAtoms.Stack
