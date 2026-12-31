module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category.api
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Sites.Point.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)

/-- The germs of functions evaluated at lifts assemble to a map from the source colimit. -/
@[blueprint "chart_lift_source_germ_cocone"]
theorem chartLiftSourceGermCocone (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))))
    (j : ∀ k : ChartLift hS f hf a p, CommRingCat.of (globalFunctions k.V.V.obj) =
        (chartLiftSourceDiagram hS f hf a p).obj k) :
    let ε := relativeCotangentAugmentation hS f hf a hX
    let O := structureSheafCommRing X.toSchPseudofunctor
    let W := (Sheaf.ringedInverseImage ε.geometric).obj O
    let γ := fun k : ChartLift hS f hf a p =>
      (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app (op k.V) ≫
      CommRingCat.ofHom (cotangentPulledBackRingSections ε.geometric (A := O) (𝟙 W)
        ((relativeCechLiftIdentification hS f hf a hX k.V).inv.app (op k.U) k.lift)) ≫
      p.toPresheafFiber k.U k.x W.obj
    ∃ b : colimit (chartLiftSourceDiagram hS f hf a p) ⟶ p.sheafFiber.obj W,
      ∀ k, eqToHom (j k) ≫ colimit.ι (chartLiftSourceDiagram hS f hf a p) k ≫ b = γ k := by
  classical
  refine ⟨colimit.desc (chartLiftSourceDiagram hS f hf a p) (Cocone.mk
    (p.sheafFiber.obj
      ((Sheaf.ringedInverseImage (relativeCotangentAugmentation hS f hf a hX).geometric).obj
        (structureSheafCommRing X.toSchPseudofunctor)))
    (NatTrans.mk (fun k => eqToHom (j k).symm ≫
      ((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op k.V) ≫
        CommRingCat.ofHom (cotangentPulledBackRingSections
          (relativeCotangentAugmentation hS f hf a hX).geometric
          (A := structureSheafCommRing X.toSchPseudofunctor)
          (𝟙 ((Sheaf.ringedInverseImage
            (relativeCotangentAugmentation hS f hf a hX).geometric).obj
            (structureSheafCommRing X.toSchPseudofunctor)))
          ((relativeCechLiftIdentification hS f hf a hX k.V).inv.app (op k.U) k.lift)) ≫
        p.toPresheafFiber k.U k.x
          ((Sheaf.ringedInverseImage (relativeCotangentAugmentation hS f hf a hX).geometric).obj
            (structureSheafCommRing X.toSchPseudofunctor)).obj)) ?_)), ?_⟩
  · intro k l g
    set W := (Sheaf.ringedInverseImage (relativeCotangentAugmentation hS f hf a hX).geometric).obj
      (structureSheafCommRing X.toSchPseudofunctor) with hW
    set e := relativeCechLiftIdentification hS f hf a hX with he
    simp only [Functor.const_obj_map]
    rw [← CategoryTheory.cancel_epi (eqToHom (j k))]
    simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    -- The two lifts of `k.V` over `l.U` agree: restriction of `k.lift` along `g.g`
    -- is postcomposition of `l.lift` along `g.etale`.
    have hlift : (relativeCechEtalePullbackRepresentable hS f hf a k.V).map g.g.op k.lift =
        relativeCechEtaleLiftPostcompose hS f hf a hX g.etale l.lift := by
      have hmapP : (relativeCechEtalePullbackRepresentable hS f hf a k.V).map g.g.op k.lift =
          relativeCechEtaleLift.restrict hS f hf a g.g
            (relativeCechEtaleAugmentationNaturality hS f hf a g.g) k.lift := rfl
      rw [hmapP]
      have hpost_app : ∀ (q : relativeCechEtaleLift hS f hf a l.U l.V)
          (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
          (x : l.U.obj.left.obj.obj T.as),
          (((relativeCechEtaleLiftPostcompose hS f hf a hX g.etale q).comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) =
            (q.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
              (g.etale.α T.as (q.liftedMap.hom.app T.as x)).hom := by
        intro q T x
        rfl
      have hres_app : ∀ {V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
          (q : relativeCechEtaleLift hS f hf a k.U V')
          (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
          (x : l.U.obj.left.obj.obj T.as),
          (((relativeCechEtaleLift.restrict hS f hf a g.g
            (relativeCechEtaleAugmentationNaturality hS f hf a g.g) q).comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) =
            ((relativeCechEtaleAugmentationNaturality hS f hf a g.g).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
              (q.comparison.hom.as.app T).toNatTrans.app ⟨⟨g.g.hom.left.hom.app T.as x⟩⟩ := by
        intro V' q T x
        dsimp only [relativeCechEtaleLift.restrict, relativeCechEtaleLiftRestrict, Iso.trans_hom,
          Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app]
        erw [Iso.trans_hom, Cat.Hom₂.comp_app, Bicategory.whiskerRightIso_hom, Cat.whiskerRight_app,
          Cat.associator_inv_app]
        erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
        rfl
      generalize hR : relativeCechEtaleLift.restrict hS f hf a g.g
          (relativeCechEtaleAugmentationNaturality hS f hf a g.g) k.lift = R
      generalize hP : relativeCechEtaleLiftPostcompose hS f hf a hX g.etale l.lift = P2
      have hsq : R.liftedMap = P2.liftedMap := by
        rw [← hR, ← hP]
        exact g.hSquare
      obtain ⟨lm1, cp1⟩ := R
      obtain ⟨lm2, cp2⟩ := P2
      cases hsq
      congr 1
      apply Iso.ext
      apply Pseudofunctor.StrongTrans.homCategory.ext
      intro T
      apply Cat.Hom₂.ext
      ext x
      cases x with | up x =>
      cases x with | mk x =>
      have happ1 : HEq ((cp1.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
          (((relativeCechEtaleLift.restrict hS f hf a g.g
            (relativeCechEtaleAugmentationNaturality hS f hf a g.g) k.lift).comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) := by
        rw [hR]
      have happ2 : HEq ((cp2.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
          (((relativeCechEtaleLiftPostcompose hS f hf a hX g.etale l.lift).comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) := by
        rw [hP]
      have hw : l.lift.liftedMap.hom ≫ g.etale.φ.hom =
          ((SimplicialSpaceEtaleSite.source).map g.g).hom ≫ k.lift.liftedMap.hom :=
        congrArg (fun φ : (SimplicialSpaceEtaleSite.source).obj l.U ⟶ k.V.V => φ.hom)
          g.hSquare.symm
      have hpushLgen : ∀ {A B : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
          {V1 V2 : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
          (gg : A ⟶ B) (lmA : A.obj.left ⟶ V1.V) (lmB : B.obj.left ⟶ V2.V) (e2 : V1 ⟶ V2)
          (hw' : lmA.hom ≫ e2.φ.hom = ((SimplicialSpaceEtaleSite.source).map gg).hom ≫ lmB.hom)
          (c : relativeCechEtaleObjectAugmentation hS f hf a A ≅
            HodgeAtoms.Stack.ofPresheafHom lmA.hom ≫
              (V1.v : (ofAlgSpace V1.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))
          (pt : (ofAlgSpace A.obj.left).toSchPseudofunctor.obj T),
          ((c ≪≫ Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom lmA.hom) e2.iso ≪≫
              (Bicategory.associator _ _ _).symm ≪≫
            Bicategory.whiskerRightIso
              (show (HodgeAtoms.Stack.ofPresheafHom lmA.hom ≫
                    HodgeAtoms.Stack.ofPresheafHom e2.φ.hom) ≅
                  (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map gg).hom ≫
                    HodgeAtoms.Stack.ofPresheafHom lmB.hom) from
                CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw')
              (V2.v : (ofAlgSpace V2.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)).hom.as.app T).toNatTrans.app pt =
            (c.hom.as.app T).toNatTrans.app pt ≫
              ((EtaleSiteHom.iso e2).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom lmA.hom).app T).toFunctor.obj pt) ≫
              ((CategoryTheory.Iso.hom (Bicategory.whiskerRightIso
                  (show (HodgeAtoms.Stack.ofPresheafHom lmA.hom ≫
                        HodgeAtoms.Stack.ofPresheafHom e2.φ.hom) ≅
                      (HodgeAtoms.Stack.ofPresheafHom
                        ((SimplicialSpaceEtaleSite.source).map gg).hom ≫
                        HodgeAtoms.Stack.ofPresheafHom lmB.hom) from
                    CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw')
                  (V2.v : (ofAlgSpace V2.V).toSchPseudofunctor ⟶
                    X.toSchPseudofunctor))).as.app T).toNatTrans.app pt := by
        intro A B V1 V2 gg lmA lmB e2 hw' c pt
        dsimp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerRightIso_hom]
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
          Cat.whiskerRight_app, Cat.associator_inv_app]
        simp only [eqToHom_refl]
        erw [Category.id_comp]
        rfl
      have hpushRgen : ∀ {A B : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
          {V2 : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
          (gg : A ⟶ B) (lmB : B.obj.left ⟶ V2.V)
          (e : relativeCechEtaleObjectAugmentation hS f hf a A ≅
            HodgeAtoms.Stack.ofPresheafHom (InducedCategory.Hom.hom gg).left.hom ≫
              relativeCechEtaleObjectAugmentation hS f hf a B)
          (c : relativeCechEtaleObjectAugmentation hS f hf a B ≅
            HodgeAtoms.Stack.ofPresheafHom lmB.hom ≫
              (V2.v : (ofAlgSpace V2.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))
          (pt : (ofAlgSpace A.obj.left).toSchPseudofunctor.obj T),
          ((e ≪≫ Bicategory.whiskerLeftIso
              (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map gg).hom) c ≪≫
            (Bicategory.associator _ _ _).symm).hom.as.app T).toNatTrans.app pt =
            (e.hom.as.app T).toNatTrans.app pt ≫
              (c.hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom
                  ((SimplicialSpaceEtaleSite.source).map gg).hom).app T).toFunctor.obj pt) := by
        intro A B V2 gg lmB e c pt
        dsimp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom]
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.associator_inv_app]
        simp only [eqToHom_refl]
        erw [Category.comp_id]
        rfl
      have hαapp : ∀ {V1 V2 : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (e : V1 ⟶ V2)
          {W : AlgSpace.{u}} (ψ : W ⟶ V1.V) (y : W.obj.obj T.as),
          ((EtaleSiteHom.iso e).hom.as.app T).toNatTrans.app
              (((HodgeAtoms.Stack.ofPresheafHom ψ.hom).app T).toFunctor.obj ⟨⟨y⟩⟩) =
            (e.α T.as (ψ.hom.app T.as y)).hom := by
        intro V1 V2 e W ψ y
        exact (congrArg (fun m => m.toNatTrans.app
            (ULift.up (Discrete.mk (ψ.hom.app T.as y))))
          (Pseudofunctor.StrongTrans.isoApp_hom (EtaleSiteHom.iso e) ⟨T.as⟩)).symm
      have hres_arg : ∀ {V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
          (q : relativeCechEtaleLift hS f hf a k.U V') (y : l.U.obj.left.obj.obj T.as),
          (q.comparison.hom.as.app T).toNatTrans.app ⟨⟨g.g.hom.left.hom.app T.as y⟩⟩ =
            (q.comparison.hom.as.app T).toNatTrans.app
              (((HodgeAtoms.Stack.ofPresheafHom
                ((SimplicialSpaceEtaleSite.source).map g.g).hom).app T).toFunctor.obj ⟨⟨y⟩⟩) := by
        intro V' q y
        rfl
      have hmapEq : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (J : C ⥤ D)
          {X Y : C} (h : X = Y), J.map (eqToHom h) = eqToHom (congrArg J.obj h) := by
        intro C D _ _ J X Y h
        cases h
        simp
      have hwhiskId : ∀ {V1 V2 : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (e : V1 ⟶ V2)
          {A B : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
          (gg : A ⟶ B) (lmA : A.obj.left ⟶ V1.V) (lmB : B.obj.left ⟶ V2.V)
          (hw' : lmA.hom ≫ e.φ.hom = ((SimplicialSpaceEtaleSite.source).map gg).hom ≫ lmB.hom)
          (pt : (ofAlgSpace A.obj.left).toSchPseudofunctor.obj T),
          ((CategoryTheory.Iso.hom (Bicategory.whiskerRightIso
              (show (HodgeAtoms.Stack.ofPresheafHom lmA.hom ≫
                    HodgeAtoms.Stack.ofPresheafHom e.φ.hom) ≅
                  (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map gg).hom ≫
                    HodgeAtoms.Stack.ofPresheafHom lmB.hom) from
                CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw')
              (V2.v : (ofAlgSpace V2.V).toSchPseudofunctor ⟶
                X.toSchPseudofunctor))).as.app T).toNatTrans.app pt =
            eqToHom (congrArg ((V2.v : (ofAlgSpace V2.V).toSchPseudofunctor ⟶
                X.toSchPseudofunctor).app T).toFunctor.obj
              (congrArg (fun f => ((HodgeAtoms.Stack.ofPresheafHom f).app T).toFunctor.obj pt)
                hw')) := by
        intro V1 V2 e A B gg lmA lmB hw' pt
        dsimp only [Bicategory.whiskerRightIso_hom]
        erw [Cat.whiskerRight_app]
        have hobj : (((HodgeAtoms.Stack.ofPresheafHom lmA.hom ≫
              HodgeAtoms.Stack.ofPresheafHom e.φ.hom).app T).toFunctor.obj pt) =
            (((HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map gg).hom ≫
              HodgeAtoms.Stack.ofPresheafHom lmB.hom).app T).toFunctor.obj pt) :=
          congrArg (fun f => ((HodgeAtoms.Stack.ofPresheafHom f).app T).toFunctor.obj pt) hw'
        have hm : ((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw').hom.as.app T).toNatTrans.app pt =
            eqToHom hobj := Subsingleton.elim _ _
        rw [hm]
        exact hmapEq _ hobj
      have hcomp := congrArg (fun ι => (ι.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) g.hComparison
      rw [hpushLgen g.g l.lift.liftedMap k.lift.liftedMap g.etale hw l.lift.comparison ⟨⟨x⟩⟩,
        hpushRgen g.g k.lift.liftedMap
          (relativeCechEtaleAugmentationNaturality hS f hf a g.g) k.lift.comparison ⟨⟨x⟩⟩,
        hαapp g.etale l.lift.liftedMap x,
        hwhiskId g.etale g.g l.lift.liftedMap k.lift.liftedMap hw ⟨⟨x⟩⟩] at hcomp
      have hsq' : (relativeCechEtaleLift.restrict hS f hf a g.g
            (relativeCechEtaleAugmentationNaturality hS f hf a g.g) k.lift).liftedMap =
          (relativeCechEtaleLiftPostcompose hS f hf a hX g.etale l.lift).liftedMap :=
        g.hSquare
      have hobj2 : ((k.V.v.app T).toFunctor.obj
            (((HodgeAtoms.Stack.ofPresheafHom
              (relativeCechEtaleLiftPostcompose hS f hf a hX g.etale l.lift).liftedMap.hom).app
              T).toFunctor.obj ⟨⟨x⟩⟩)) =
          ((k.V.v.app T).toFunctor.obj
            (((HodgeAtoms.Stack.ofPresheafHom
              (relativeCechEtaleLift.restrict hS f hf a g.g
                (relativeCechEtaleAugmentationNaturality hS f hf a g.g)
                k.lift).liftedMap.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)) :=
        congrArg ((k.V.v.app T).toFunctor.obj)
          (congrArg (fun φ => ((HodgeAtoms.Stack.ofPresheafHom φ.hom).app T).toFunctor.obj ⟨⟨x⟩⟩)
            hsq'.symm)
      have h1 : (((relativeCechEtaleLift.restrict hS f hf a g.g
            (relativeCechEtaleAugmentationNaturality hS f hf a g.g) k.lift).comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) =
          (((relativeCechEtaleLiftPostcompose hS f hf a hX g.etale l.lift).comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) ≫
            eqToHom hobj2 := by
        rw [hres_app k.lift T x, hpost_app l.lift T x, hres_arg k.lift x]
        erw [CategoryTheory.Category.assoc
          ((l.lift.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
          ((g.etale.α T.as (l.lift.liftedMap.hom.app T.as x)).hom) (eqToHom hobj2)]
        exact hcomp.symm
      have hHEq2 : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y Z : C} (f : X ⟶ Y) (h : Y = Z),
          HEq (f ≫ eqToHom h) f := by
        intro C _ X Y Z f h
        cases h
        rw [eqToHom_refl, Category.comp_id]
      have hHEq : HEq (((relativeCechEtaleLift.restrict hS f hf a g.g
            (relativeCechEtaleAugmentationNaturality hS f hf a g.g) k.lift).comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
          (((relativeCechEtaleLiftPostcompose hS f hf a hX g.etale l.lift).comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) :=
        (heq_of_eq h1).trans (hHEq2 _ hobj2)
      apply eq_of_heq
      exact HEq.trans happ1 (HEq.trans hHEq happ2.symm)
    -- Point compatibility in the inverse image of the sheafified representable.
    have hpt : (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj ((presheafToSheaf (etaleTopology X.toSchPseudofunctor)
          (Type (u + 1))).obj (yoneda.obj k.V))).obj.map g.g.op)
        ((e k.V).inv.app (op k.U) k.lift) =
        (((relativeCotangentAugmentation hS f hf a hX).geometric.L.map ((presheafToSheaf (etaleTopology X.toSchPseudofunctor)
          (Type (u + 1))).map (yoneda.map g.etale))).hom.app (op l.U))
          ((e l.V).inv.app (op l.U) l.lift) := by
      have hpost : ((relativeCechLiftIdentification hS f hf a hX k.V).hom.app (op l.U))
          ((((relativeCotangentAugmentation hS f hf a hX).geometric.L.map
            ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
              (yoneda.map g.etale))).hom.app (op l.U))
            ((e l.V).inv.app (op l.U) l.lift)) =
          relativeCechEtaleLiftPostcompose hS f hf a hX g.etale l.lift :=
        (relativeCechLiftIdentification_spec hS f hf a hX).1 g.etale l.U l.lift
      have hhom_inv : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
          (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))
          (y : (relativeCechEtalePullbackRepresentable hS f hf a V).obj (op U)),
          ((e V).hom.app (op U)) (((e V).inv.app (op U)) y) = y := by
        intro V U y
        have h := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app (e V).inv_hom_id (op U)) y
        simpa using h
      have hinv_hom : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
          (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))
          (y : (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj
            ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj V))).obj.obj (op U))),
          ((e V).inv.app (op U)) (((e V).hom.app (op U)) y) = y := by
        intro V U y
        have h := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app (e V).hom_inv_id (op U)) y
        simpa using h
      have hinj : Function.Injective ((e k.V).hom.app (op l.U)) := by
        intro a b hab
        have h := congrArg ((e k.V).inv.app (op l.U)) hab
        rwa [hinv_hom k.V l.U a, hinv_hom k.V l.U b] at h
      apply hinj
      rw [NatTrans.naturality_apply, hhom_inv k.V k.U k.lift, hlift]
      exact hpost.symm
    -- Naturality of the evaluated ring sections at the identity.
    have hsect : ∀ x : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op k.V),
        (W.obj.map g.g.op).hom
            (cotangentPulledBackRingSections (relativeCotangentAugmentation hS f hf a hX).geometric (𝟙 W)
              ((e k.V).inv.app (op k.U) k.lift) x) =
          cotangentPulledBackRingSections (relativeCotangentAugmentation hS f hf a hX).geometric (𝟙 W)
            ((e l.V).inv.app (op l.U) l.lift) (((structureSheafCommRing X.toSchPseudofunctor).obj.map g.etale.op).hom x) := by
      intro x
      have hspec_k : cotangentPulledBackRingSections
            (relativeCotangentAugmentation hS f hf a hX).geometric (𝟙 W)
            ((e k.V).inv.app (op k.U) k.lift) x =
          evaluateDirectImageSection
            (F := (sheafCompose _ (forget CommRingCat.{u + 1})).obj W)
            (relativeCotangentAugmentation hS f hf a hX).geometric
            ((e k.V).inv.app (op k.U) k.lift)
            ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
              (relativeCotangentAugmentation hS f hf a hX).geometric).homEquiv _ _
              (𝟙 W)).hom.app (op k.V)) x) :=
        (cotangentPulledBackRingSections_exists
          (relativeCotangentAugmentation hS f hf a hX).geometric (𝟙 W)
          ((e k.V).inv.app (op k.U) k.lift)).choose_spec x
      have hspec_l : cotangentPulledBackRingSections
            (relativeCotangentAugmentation hS f hf a hX).geometric (𝟙 W)
            ((e l.V).inv.app (op l.U) l.lift)
            (((structureSheafCommRing X.toSchPseudofunctor).obj.map g.etale.op).hom x) =
          evaluateDirectImageSection
            (F := (sheafCompose _ (forget CommRingCat.{u + 1})).obj W)
            (relativeCotangentAugmentation hS f hf a hX).geometric
            ((e l.V).inv.app (op l.U) l.lift)
            ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
              (relativeCotangentAugmentation hS f hf a hX).geometric).homEquiv _ _
              (𝟙 W)).hom.app (op l.V))
              (((structureSheafCommRing X.toSchPseudofunctor).obj.map g.etale.op).hom x)) :=
        (cotangentPulledBackRingSections_exists
          (relativeCotangentAugmentation hS f hf a hX).geometric (𝟙 W)
          ((e l.V).inv.app (op l.U) l.lift)).choose_spec _
      have hevalU : evaluateDirectImageSection
            (F := (sheafCompose _ (forget CommRingCat.{u + 1})).obj W)
            (relativeCotangentAugmentation hS f hf a hX).geometric
            ((((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj
              ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
                (yoneda.obj k.V))).obj.map g.g.op) ((e k.V).inv.app (op k.U) k.lift))
            ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
              (relativeCotangentAugmentation hS f hf a hX).geometric).homEquiv _ _
              (𝟙 W)).hom.app (op k.V)) x) =
          (W.obj.map g.g.op).hom
            (evaluateDirectImageSection
              (F := (sheafCompose _ (forget CommRingCat.{u + 1})).obj W)
              (relativeCotangentAugmentation hS f hf a hX).geometric
              ((e k.V).inv.app (op k.U) k.lift)
              ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
                (relativeCotangentAugmentation hS f hf a hX).geometric).homEquiv _ _
                (𝟙 W)).hom.app (op k.V)) x)) := by
        simp only [evaluateDirectImageSection, NatTrans.naturality_apply]
        rfl
      have hevalV : ∀ (kk : l.V ⟶ k.V)
          (q' : (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj
            ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj l.V))).obj.obj (op l.U)))
          (y : (((relativeCotangentAugmentation hS f hf a hX).geometric.R.obj
            ((sheafCompose _ (forget CommRingCat.{u + 1})).obj W)).obj.obj (op k.V))),
          evaluateDirectImageSection
            (F := (sheafCompose _ (forget CommRingCat.{u + 1})).obj W)
            (relativeCotangentAugmentation hS f hf a hX).geometric
            ((((relativeCotangentAugmentation hS f hf a hX).geometric.L.map
              ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
                (yoneda.map kk))).hom.app (op l.U)) q') y =
          evaluateDirectImageSection
            (F := (sheafCompose _ (forget CommRingCat.{u + 1})).obj W)
            (relativeCotangentAugmentation hS f hf a hX).geometric q'
            ((((relativeCotangentAugmentation hS f hf a hX).geometric.R.obj
              ((sheafCompose _ (forget CommRingCat.{u + 1})).obj W)).obj.map kk.op) y) := by
        intro kk q' y
        have hlv : ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
              (Type (u + 1))).homEquiv _ _).symm
            (yonedaEquiv.symm
              ((((relativeCotangentAugmentation hS f hf a hX).geometric.R.obj
                ((sheafCompose _ (forget CommRingCat.{u + 1})).obj W)).obj.map kk.op) y)) =
            ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
              (yoneda.map kk)) ≫
              ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
                (Type (u + 1))).homEquiv _ _).symm (yonedaEquiv.symm y) := by
          rw [← yonedaEquiv_symm_naturality_left kk
            (((relativeCotangentAugmentation hS f hf a hX).geometric.R.obj
              ((sheafCompose _ (forget CommRingCat.{u + 1})).obj W)).obj) y]
          exact (sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
            (Type (u + 1))).homEquiv_naturality_left_symm (yoneda.map kk) (yonedaEquiv.symm y)
        have hmor : (relativeCotangentAugmentation hS f hf a hX).geometric.L.map
              ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
                (yoneda.map kk)) ≫
              ((relativeCotangentAugmentation hS f hf a hX).geometric.adj.homEquiv _ _).symm
                (((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
                  (Type (u + 1))).homEquiv _ _).symm (yonedaEquiv.symm y)) =
            ((relativeCotangentAugmentation hS f hf a hX).geometric.adj.homEquiv _ _).symm
              (((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
                (Type (u + 1))).homEquiv _ _).symm
                (yonedaEquiv.symm
                  ((((relativeCotangentAugmentation hS f hf a hX).geometric.R.obj
                    ((sheafCompose _ (forget CommRingCat.{u + 1})).obj W)).obj.map kk.op) y))) := by
          rw [hlv]
          exact ((relativeCotangentAugmentation hS f hf a hX).geometric.adj.homEquiv_naturality_left_symm _ _).symm
        have happ := congrArg (fun m => m.hom.app (op l.U) q') hmor
        exact happ
      have ht : ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
            (relativeCotangentAugmentation hS f hf a hX).geometric).homEquiv _ _
            (𝟙 W)).hom.app (op l.V))
            (((structureSheafCommRing X.toSchPseudofunctor).obj.map g.etale.op).hom x)) =
          ((((relativeCotangentAugmentation hS f hf a hX).geometric.R.obj
            ((sheafCompose _ (forget CommRingCat.{u + 1})).obj W)).obj.map g.etale.op)
            ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
              (relativeCotangentAugmentation hS f hf a hX).geometric).homEquiv _ _
              (𝟙 W)).hom.app (op k.V)) x)) :=
        NatTrans.naturality_apply _ g.etale.op x
      calc (W.obj.map g.g.op).hom
            (cotangentPulledBackRingSections
              (relativeCotangentAugmentation hS f hf a hX).geometric (𝟙 W)
              ((e k.V).inv.app (op k.U) k.lift) x)
          = evaluateDirectImageSection
              (F := (sheafCompose _ (forget CommRingCat.{u + 1})).obj W)
              (relativeCotangentAugmentation hS f hf a hX).geometric
              ((((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj
                ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
                  (yoneda.obj k.V))).obj.map g.g.op) ((e k.V).inv.app (op k.U) k.lift))
              ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
                (relativeCotangentAugmentation hS f hf a hX).geometric).homEquiv _ _
                (𝟙 W)).hom.app (op k.V)) x) := by
            rw [hspec_k]
            exact hevalU.symm
        _ = evaluateDirectImageSection
              (F := (sheafCompose _ (forget CommRingCat.{u + 1})).obj W)
              (relativeCotangentAugmentation hS f hf a hX).geometric
              ((((relativeCotangentAugmentation hS f hf a hX).geometric.L.map
                ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
                  (yoneda.map g.etale))).hom.app (op l.U)) ((e l.V).inv.app (op l.U) l.lift))
              ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
                (relativeCotangentAugmentation hS f hf a hX).geometric).homEquiv _ _
                (𝟙 W)).hom.app (op k.V)) x) := by
            rw [hpt]
        _ = evaluateDirectImageSection
              (F := (sheafCompose _ (forget CommRingCat.{u + 1})).obj W)
              (relativeCotangentAugmentation hS f hf a hX).geometric
              ((e l.V).inv.app (op l.U) l.lift)
              ((((relativeCotangentAugmentation hS f hf a hX).geometric.R.obj
                ((sheafCompose _ (forget CommRingCat.{u + 1})).obj W)).obj.map g.etale.op)
                ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
                  (relativeCotangentAugmentation hS f hf a hX).geometric).homEquiv _ _
                  (𝟙 W)).hom.app (op k.V)) x)) :=
            hevalV g.etale _ _
        _ = evaluateDirectImageSection
              (F := (sheafCompose _ (forget CommRingCat.{u + 1})).obj W)
              (relativeCotangentAugmentation hS f hf a hX).geometric
              ((e l.V).inv.app (op l.U) l.lift)
              ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
                (relativeCotangentAugmentation hS f hf a hX).geometric).homEquiv _ _
                (𝟙 W)).hom.app (op l.V))
                (((structureSheafCommRing X.toSchPseudofunctor).obj.map g.etale.op).hom x)) := by
            rw [← ht]
        _ = cotangentPulledBackRingSections
              (relativeCotangentAugmentation hS f hf a hX).geometric (𝟙 W)
              ((e l.V).inv.app (op l.U) l.lift)
              (((structureSheafCommRing X.toSchPseudofunctor).obj.map g.etale.op).hom x) :=
            hspec_l.symm
    -- Germs along `g.g` agree by compatibility of the point elements.
    have hgerm : ∀ y : W.obj.obj (op k.U),
        (p.toPresheafFiber l.U l.x W.obj).hom ((W.obj.map g.g.op).hom y) =
          (p.toPresheafFiber k.U k.x W.obj).hom y := by
      intro y
      have h := ConcreteCategory.congr_hom (p.toPresheafFiber_w g.g l.x W.obj) y
      rw [g.hPoint] at h
      exact h
    -- The diagram pullback is pullback of global functions along `g.etale`.
    have hmap : ∀ s : globalFunctions k.V.V.obj,
        (eqToHom (j l).symm).hom
          (((chartLiftSourceDiagram hS f hf a p).map g).hom ((eqToHom (j k)).hom s)) =
          globalFunctionsMap g.etale.φ.hom s := by
      intro s
      exact chartLiftSourceDiagram_map_hom hS f hf a j g s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    have hs : ∀ t : globalFunctions k.V.V.obj,
        (p.toPresheafFiber k.U k.x W.obj).hom
            (cotangentPulledBackRingSections (relativeCotangentAugmentation hS f hf a hX).geometric (𝟙 W)
              ((e k.V).inv.app (op k.U) k.lift)
              ((toSheafify (etaleTopology X.toSchPseudofunctor)
                (structurePresheaf X.toSchPseudofunctor)).app (op k.V) t)) =
          (p.toPresheafFiber l.U l.x W.obj).hom
            (cotangentPulledBackRingSections (relativeCotangentAugmentation hS f hf a hX).geometric (𝟙 W)
              ((e l.V).inv.app (op l.U) l.lift)
              ((toSheafify (etaleTopology X.toSchPseudofunctor)
                (structurePresheaf X.toSchPseudofunctor)).app (op l.V)
                (globalFunctionsMap g.etale.φ.hom t))) := by
      intro t
      have hsh : ((toSheafify (etaleTopology X.toSchPseudofunctor)
            (structurePresheaf X.toSchPseudofunctor)).app (op l.V))
          (globalFunctionsMap g.etale.φ.hom t) =
          (((structureSheafCommRing X.toSchPseudofunctor).obj.map g.etale.op).hom)
            ((toSheafify (etaleTopology X.toSchPseudofunctor)
              (structurePresheaf X.toSchPseudofunctor)).app (op k.V) t) := by
        have hn := (toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).naturality g.etale.op
        have h := ConcreteCategory.congr_hom hn t
        have h1 : ∀ u : globalFunctions k.V.V.obj,
            ((structurePresheaf X.toSchPseudofunctor).map g.etale.op).hom u =
              globalFunctionsMap g.etale.φ.hom u := fun u =>
          congrFun (congrArg DFunLike.coe (structurePresheaf_map_hom _ _ _)) u
        exact (congrArg (fun u => ((toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor)).app (op l.V)) u) (h1 t).symm).trans h
      calc (p.toPresheafFiber k.U k.x W.obj).hom
            (cotangentPulledBackRingSections
              (relativeCotangentAugmentation hS f hf a hX).geometric (𝟙 W)
              ((e k.V).inv.app (op k.U) k.lift)
              ((toSheafify (etaleTopology X.toSchPseudofunctor)
                (structurePresheaf X.toSchPseudofunctor)).app (op k.V) t))
          = (p.toPresheafFiber l.U l.x W.obj).hom
              ((W.obj.map g.g.op).hom
                (cotangentPulledBackRingSections
                  (relativeCotangentAugmentation hS f hf a hX).geometric (𝟙 W)
                  ((e k.V).inv.app (op k.U) k.lift)
                  ((toSheafify (etaleTopology X.toSchPseudofunctor)
                    (structurePresheaf X.toSchPseudofunctor)).app (op k.V) t))) :=
            (hgerm _).symm
        _ = (p.toPresheafFiber l.U l.x W.obj).hom
              (cotangentPulledBackRingSections
                (relativeCotangentAugmentation hS f hf a hX).geometric (𝟙 W)
                ((e l.V).inv.app (op l.U) l.lift)
                (((structureSheafCommRing X.toSchPseudofunctor).obj.map g.etale.op).hom
                  ((toSheafify (etaleTopology X.toSchPseudofunctor)
                    (structurePresheaf X.toSchPseudofunctor)).app (op k.V) t))) :=
            congrArg _ (hsect _)
        _ = (p.toPresheafFiber l.U l.x W.obj).hom
              (cotangentPulledBackRingSections
                (relativeCotangentAugmentation hS f hf a hX).geometric (𝟙 W)
                ((e l.V).inv.app (op l.U) l.lift)
                ((toSheafify (etaleTopology X.toSchPseudofunctor)
                  (structurePresheaf X.toSchPseudofunctor)).app (op l.V)
                  (globalFunctionsMap g.etale.φ.hom t))) := by
            rw [hsh]
    show ((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op l.V) ≫
        CommRingCat.ofHom (cotangentPulledBackRingSections
          (relativeCotangentAugmentation hS f hf a hX).geometric (𝟙 W)
          ((e l.V).inv.app (op l.U) l.lift)) ≫
        p.toPresheafFiber l.U l.x W.obj).hom
      ((eqToHom (j l).symm).hom
        (((chartLiftSourceDiagram hS f hf a p).map g).hom ((eqToHom (j k)).hom s))) =
      ((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op k.V) ≫
        CommRingCat.ofHom (cotangentPulledBackRingSections
          (relativeCotangentAugmentation hS f hf a hX).geometric (𝟙 W)
          ((e k.V).inv.app (op k.U) k.lift)) ≫
        p.toPresheafFiber k.U k.x W.obj).hom s
    rw [hmap]
    exact (hs s).symm
  · intro k
    rw [colimit.ι_desc, ← Category.assoc, eqToHom_trans]
    have hrr : (j k).trans (j k).symm = Eq.refl _ := rfl
    rw [hrr, eqToHom_refl, Category.id_comp]
    rfl

end HodgeAtoms.Stack
