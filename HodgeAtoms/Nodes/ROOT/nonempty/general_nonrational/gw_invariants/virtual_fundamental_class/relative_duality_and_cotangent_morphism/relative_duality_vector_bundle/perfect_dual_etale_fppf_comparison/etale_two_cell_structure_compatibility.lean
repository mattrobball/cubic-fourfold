module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open Bicategory
open scoped Bicategory
open Sheaf.RingedToposMorphism

/-- The structure maps intertwine under the 2-cell inverse-image comparison. -/
@[blueprint "etale_two_cell_structure_compatibility"]
theorem etaleTwoCellStructureCompatibility :
    ∀ {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
      {f g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (α : f ≅ g)
      (β : sectionPairFunctor f hX hY ≅ sectionPairFunctor g hX hY),
      (∀ V W (s : (sectionPairPresheaf f V hX hY).obj (op W)),
        ((β.hom.app V).hom.app (op W)) s =
          ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso W.v α⟩) →
      ∀ (a : (inducedEtaleRingedToposMorphism f hX hY).geometric.L ≅
        (inducedEtaleRingedToposMorphism g hX hY).geometric.L),
        a = Functor.isoWhiskerLeft
            (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
            (uliftYoneda.{u + 1}.lan.mapIso β) →
        (inverseImageTwoMorphismComparison
          (geometricIsoFromInverseImage a)).hom.app
          (structureSheafCommRing X.toSchPseudofunctor) ≫
          (inducedEtaleRingedToposMorphism g hX hY).structureMap =
          (inducedEtaleRingedToposMorphism f hX hY).structureMap := by
  intro X Y hX hY f g α β hβ a ha
  let pf := inducedEtaleRingedToposMorphism f hX hY
  let pg := inducedEtaleRingedToposMorphism g hX hY
  let F := inducedEtaleGeometricMorphism f hX hY
  let G := inducedEtaleGeometricMorphism g hX hY
  let a' : F.L ≅ G.L := a
  let t : GeometricMorphism.Iso F G := geometricIsoFromInverseImage a'
  let OX := structureSheafCommRing X.toSchPseudofunctor
  let OY := structureSheafCommRing Y.toSchPseudofunctor
  let JX := etaleTopology X.toSchPseudofunctor
  let JY := etaleTopology Y.toSchPseudofunctor
  let I := sheafToPresheaf JX (Type (u + 1))
  let lhs : (Sheaf.ringedInverseImage F).obj OX ⟶ OY :=
    (inverseImageTwoMorphismComparison t).hom.app OX ≫ pg.structureMap
  change lhs = pf.structureMap
  let : @MonoidalCategory (Sheaf JX (Type (u + 1))) _ :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let : @MonoidalCategory (Sheaf JY (Type (u + 1))) _ :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let : @BraidedCategory (Sheaf JX (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf JY (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let UX := (Sheaf.sheafCommRingEquivCommRingObj JX).functor ⋙
    CommRingObjCat.forget (Sheaf JX (Type (u + 1)))
  let UY := (Sheaf.sheafCommRingEquivCommRingObj JY).functor ⋙
    CommRingObjCat.forget (Sheaf JY (Type (u + 1)))
  -- Step 1: pass to direct-image transpose under `ringedInverseDirectAdjunction F`.
  apply ((ringedInverseDirectAdjunction F).homEquiv OX OY).injective
  have hrhs_adj :
      (ringedInverseDirectAdjunction F).homEquiv OX OY pf.structureMap =
        structureSheafRingMap f hX hY :=
    ((ringedInverseDirectAdjunction F).homEquiv OX OY).apply_symm_apply _
  rw [hrhs_adj]
  -- Step 2: pass to presheaf transpose under `sheafificationAdjunction JX CommRingCat`.
  let Tf := (Sheaf.ringedDirectImage F).obj OY
  apply ((sheafificationAdjunction JX CommRingCat.{u + 1}).homEquiv
    (structurePresheaf X.toSchPseudofunctor) Tf).injective
  -- Step 3: compute the underlying sheaf-of-sets map of `lhs`.
  have htwo_underlying :
      (underlyingInverseImageIdentification F).hom.app OX ≫
        UY.map ((inverseImageTwoMorphismComparison t).hom.app OX) =
      a'.hom.app (UX.obj OX) ≫ (underlyingInverseImageIdentification G).hom.app OX := by
    let : Limits.PreservesFiniteLimits F.L := F.preservesFiniteLimits
    let : Limits.PreservesFiniteLimits G.L := G.preservesFiniteLimits
    let : F.L.Braided := Functor.Braided.ofChosenFiniteProducts F.L
    let : G.L.Braided := Functor.Braided.ofChosenFiniteProducts G.L
    let EX := Sheaf.sheafCommRingEquivCommRingObj JX
    let EY := Sheaf.sheafCommRingEquivCommRingObj JY
    let comp2 := (finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf JX (Type (u + 1))) (Sheaf JY (Type (u + 1))) F.L G.L t.alpha).1
    have hnat := congrArg CommRingObjCat.Hom.hom
      (EY.counitIso.symm.hom.naturality (comp2.hom.app (EX.functor.obj OX)))
    have hcomp2 : (comp2.hom.app (EX.functor.obj OX)).hom = a'.hom.app (UX.obj OX) :=
      eq_of_heq ((finiteProductCommRingObjectTransport.2.2.2.1
        (Sheaf JX (Type (u + 1))) (Sheaf JY (Type (u + 1))) F.L G.L t.alpha).2.1
        (EX.functor.obj OX))
    have hmap2 : UY.map ((inverseImageTwoMorphismComparison t).hom.app OX) =
        (EY.functor.map (EY.inverse.map (comp2.hom.app (EX.functor.obj OX)))).hom := by
      apply ObjectProperty.hom_ext
      ext W x
      rfl
    have huiF : (underlyingInverseImageIdentification F).hom.app OX =
        (EY.counitIso.symm.hom.app
          ((finiteProductCommRingObjectTransport.1 (Sheaf JX (Type (u + 1)))
            (Sheaf JY (Type (u + 1))) F.L).1.obj (EX.functor.obj OX))).hom := by
      apply ObjectProperty.hom_ext
      ext W x
      rfl
    have huiG : (underlyingInverseImageIdentification G).hom.app OX =
        (EY.counitIso.symm.hom.app
          ((finiteProductCommRingObjectTransport.1 (Sheaf JX (Type (u + 1)))
            (Sheaf JY (Type (u + 1))) G.L).1.obj (EX.functor.obj OX))).hom := by
      apply ObjectProperty.hom_ext
      ext W x
      rfl
    rw [huiF, huiG, hmap2, ← hcomp2]
    exact hnat.symm
  let kg : UX.obj OX ⟶ G.R.obj (UY.obj OY) :=
    UX.map (structureSheafRingMap g hX hY) ≫ (underlyingDirectImageIdentification G).inv.app OY
  let φ : G.L.obj (UX.obj OX) ⟶ UY.obj OY :=
    (G.adj.homEquiv (UX.obj OX) (UY.obj OY)).symm kg
  have hg_adj :
      (underlyingInverseImageIdentification G).hom.app OX ≫ UY.map pg.structureMap = φ :=
    (ringedHomEquivalenceUnderlyingAgreement G OX OY).2 (structureSheafRingMap g hX hY)
  have hlhs_underlying :
      (underlyingInverseImageIdentification F).hom.app OX ≫ UY.map lhs =
        a'.hom.app (UX.obj OX) ≫ φ := by
    calc
      (underlyingInverseImageIdentification F).hom.app OX ≫ UY.map lhs
          = ((underlyingInverseImageIdentification F).hom.app OX ≫
              UY.map ((inverseImageTwoMorphismComparison t).hom.app OX)) ≫
              UY.map pg.structureMap := by
                have hm : UY.map lhs =
                    UY.map ((inverseImageTwoMorphismComparison t).hom.app OX) ≫
                      UY.map (pg.structureMap : (Sheaf.ringedInverseImage G).obj OX ⟶ OY) :=
                  UY.map_comp ((inverseImageTwoMorphismComparison t).hom.app OX)
                    (pg.structureMap : (Sheaf.ringedInverseImage G).obj OX ⟶ OY)
                exact (congrArg ((underlyingInverseImageIdentification F).hom.app OX ≫ ·) hm).trans
                  (Category.assoc _ _ _).symm
      _ = a'.hom.app (UX.obj OX) ≫
            ((underlyingInverseImageIdentification G).hom.app OX ≫ UY.map pg.structureMap) := by
                rw [htwo_underlying, Category.assoc]
      _ = a'.hom.app (UX.obj OX) ≫ φ := by rw [hg_adj]
  have hdirect :
      UX.map ((ringedInverseDirectAdjunction F).homEquiv OX OY lhs) ≫
        (underlyingDirectImageIdentification F).inv.app OY =
      F.adj.homEquiv (UX.obj OX) (UY.obj OY) (a'.hom.app (UX.obj OX) ≫ φ) := by
    rw [← hlhs_underlying]
    exact (ringedHomEquivalenceUnderlyingAgreement F OX OY).1 lhs
  -- Step 4: compare both presheaf morphisms on each `(V, s)`.
  ext V s
  let unitO := (sheafificationAdjunction JX CommRingCat.{u + 1}).unit.app
    (structurePresheaf X.toSchPseudofunctor)
  let s' : (UX.obj OX).obj.obj V := unitO.app V s
  -- Step 5: evaluation formula for the geometric adjunctions `F.adj` and `G.adj`.
  have hadj_eval :
      ∀ (k : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        (ψ : (inducedEtaleGeometricMorphism k hX hY).L.obj (UX.obj OX) ⟶ UY.obj OY),
        ((inducedEtaleGeometricMorphism k hX hY).adj.homEquiv (UX.obj OX) (UY.obj OY) ψ).hom.app V s' =
          (uliftYoneda.{u + 1}.leftKanExtensionUnit (sectionPairFunctor k hX hY)).app V.unop ≫
            (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor k hX hY)).map
              (uliftYonedaEquiv.{u + 1}.symm s') ≫ ψ := by
    intro k ψ
    let Pk := sectionPairFunctor k hX hY
    let K := inducedEtaleGeometricMorphism k hX hY
    let R' : Sheaf JY (Type (u + 1)) ⥤ (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1) :=
      Presheaf.restrictedULiftYoneda.{u + 1} Pk
    let comm1 : sheafToPresheaf JX (Type (u + 1)) ⋙
          uliftYoneda.{u + 1}.leftKanExtension Pk ≅ K.L ⋙ 𝟭 _ :=
      (Functor.rightUnitor K.L).symm
    let comm2 : 𝟭 _ ⋙ R' ≅ K.R ⋙ sheafToPresheaf JX (Type (u + 1)) :=
      (Functor.leftUnitor R').trans
        (Functor.isoWhiskerRight
          (uliftYonedaIsoYoneda.{u + 1, u + 1} (C := Sheaf JY (Type (u + 1))))
          ((Functor.whiskeringLeft (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ
            (Sheaf JY (Type (u + 1)))ᵒᵖ (Type (u + 1))).obj Pk.op))
    let adj0 : uliftYoneda.{u + 1}.leftKanExtension Pk ⊣ R' :=
      Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
        (L := uliftYoneda.{u + 1}.leftKanExtension Pk)
        (uliftYoneda.{u + 1}.leftKanExtensionUnit Pk)
    have hff := Adjunction.restrictFullyFaithful_homEquiv_apply
      (adj := adj0)
      (hiC := fullyFaithfulSheafToPresheaf JX (Type (u + 1)))
      (hiD := Functor.FullyFaithful.id (Sheaf JY (Type (u + 1))))
      (comm1 := comm1) (comm2 := comm2)
      (X := UX.obj OX) (Y := UY.obj OY) ψ
    have hff_eq :
        K.adj.homEquiv (UX.obj OX) (UY.obj OY) ψ =
          (fullyFaithfulSheafToPresheaf JX (Type (u + 1))).preimage
            ((adj0.homEquiv (I.obj (UX.obj OX)) (UY.obj OY) ψ) ≫ comm2.hom.app (UY.obj OY)) := by
      change (adj0.restrictFullyFaithful
        (fullyFaithfulSheafToPresheaf JX (Type (u + 1)))
        (Functor.FullyFaithful.id (Sheaf JY (Type (u + 1))))
        comm1 comm2).homEquiv (UX.obj OX) (UY.obj OY) ψ = _
      rw [hff]
      congr 1
    have hff_app :
        (K.adj.homEquiv (UX.obj OX) (UY.obj OY) ψ).hom.app V s' =
        ULift.down ((adj0.homEquiv (I.obj (UX.obj OX)) (UY.obj OY) ψ).app V s') :=
      congrArg (fun m => m.hom.app V s') hff_eq
    have h0 := Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{u + 1}
      (α := uliftYoneda.{u + 1}.leftKanExtensionUnit Pk)
      (f := ψ) (Z := V) s'
    exact hff_app.trans (congrArg ULift.down h0)
  -- Step 6: compute the geometric transpose of `a'.hom.app (UX.obj OX) ≫ φ` at `(V, s')`.
  have hgeom :
      (F.adj.homEquiv (UX.obj OX) (UY.obj OY) (a'.hom.app (UX.obj OX) ≫ φ)).hom.app V s' =
        sectionwiseValue f hX hY V.unop s := by
    refine (hadj_eval f (a'.hom.app (UX.obj OX) ≫ φ)).trans ?_
    let y : uliftYoneda.{u + 1}.obj V.unop ⟶ (UX.obj OX).obj := uliftYonedaEquiv.{u + 1}.symm s'
    let bO : (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor f hX hY)).obj (UX.obj OX).obj ⟶
        (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hY)).obj (UX.obj OX).obj :=
      (uliftYoneda.{u + 1}.lan.map β.hom).app (UX.obj OX).obj
    let bV : (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor f hX hY)).obj
          (uliftYoneda.{u + 1}.obj V.unop) ⟶
        (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hY)).obj
          (uliftYoneda.{u + 1}.obj V.unop) :=
      (uliftYoneda.{u + 1}.lan.map β.hom).app (uliftYoneda.{u + 1}.obj V.unop)
    let uPf : (sectionPairFunctor f hX hY).obj V.unop ⟶
        (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor f hX hY)).obj
          (uliftYoneda.{u + 1}.obj V.unop) :=
      (uliftYoneda.{u + 1}.leftKanExtensionUnit (sectionPairFunctor f hX hY)).app V.unop
    let uPg : (sectionPairFunctor g hX hY).obj V.unop ⟶
        (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hY)).obj
          (uliftYoneda.{u + 1}.obj V.unop) :=
      (uliftYoneda.{u + 1}.leftKanExtensionUnit (sectionPairFunctor g hX hY)).app V.unop
    have ha_app : a'.hom.app (UX.obj OX) = bO := by
      change a.hom.app (UX.obj OX) = _
      rw [ha]
      rfl
    have hnat_β :
        (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor f hX hY)).map y ≫ bO =
        bV ≫ (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hY)).map y :=
      (uliftYoneda.{u + 1}.lan.map β.hom).naturality y
    have hfac_β : uPf ≫ bV = β.hom.app V.unop ≫ uPg := by
      simp [uPf, bV, uPg, Functor.lan]
    have hstep_lan :
        uPf ≫ (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor f hX hY)).map y ≫
            a'.hom.app (UX.obj OX) ≫ φ =
        β.hom.app V.unop ≫ uPg ≫
          (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hY)).map y ≫ φ := by
      rw [ha_app]
      let φ' : (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hY)).obj
          (UX.obj OX).obj ⟶ UY.obj OY := φ
      change uPf ≫ (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor f hX hY)).map y ≫
          bO ≫ φ' =
        β.hom.app V.unop ≫ uPg ≫
          (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hY)).map y ≫ φ'
      calc
        uPf ≫ (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor f hX hY)).map y ≫ bO ≫ φ'
            = uPf ≫ ((uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor f hX hY)).map y ≫ bO) ≫
                φ' := by
                  rw [Category.assoc]
        _ = (uPf ≫ bV) ≫
              (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hY)).map y ≫ φ' := by
                  rw [hnat_β, Category.assoc, Category.assoc]
        _ = β.hom.app V.unop ≫ uPg ≫
              (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hY)).map y ≫ φ' := by
                  rw [hfac_β, Category.assoc]
    refine hstep_lan.trans ?_
    have hG_eval :
        (uliftYoneda.{u + 1}.leftKanExtensionUnit (sectionPairFunctor g hX hY)).app V.unop ≫
          (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hY)).map y ≫ φ =
        (G.adj.homEquiv (UX.obj OX) (UY.obj OY) φ).hom.app V s' :=
      (hadj_eval g φ).symm
    rw [hG_eval]
    have hφ : G.adj.homEquiv (UX.obj OX) (UY.obj OY) φ = kg :=
      (G.adj.homEquiv (UX.obj OX) (UY.obj OY)).apply_symm_apply kg
    rw [hφ]
    have hkg_eval : kg.hom.app V s' = sectionwiseValue g hX hY V.unop s := by
      let Tg := (Sheaf.ringedDirectImage G).obj OY
      have h1 : (((sheafificationAdjunction JX CommRingCat.{u + 1}).homEquiv
          (structurePresheaf X.toSchPseudofunctor) Tg)
          (structureSheafRingMap g hX hY)).app V s = sectionwiseValue g hX hY V.unop s :=
        congrArg (fun m => m.app V s)
          (((sheafificationAdjunction JX CommRingCat.{u + 1}).homEquiv
            (structurePresheaf X.toSchPseudofunctor) Tg).apply_symm_apply _)
      have hu := congrArg (fun m => m.app V s)
        ((sheafificationAdjunction JX CommRingCat.{u + 1}).homEquiv_unit
          (X := structurePresheaf X.toSchPseudofunctor) (Y := Tg)
          (structureSheafRingMap g hX hY))
      have hdi : (((underlyingDirectImageIdentification G).inv.app OY).hom.app V
          ((UX.map (structureSheafRingMap g hX hY)).hom.app V s')) =
          (UX.map (structureSheafRingMap g hX hY)).hom.app V s' := rfl
      exact hdi.trans (hu.symm.trans h1)
    rw [hkg_eval]
    apply ObjectProperty.hom_ext
    ext W p
    rcases W with ⟨W⟩
    change (sectionwiseValue g hX hY V.unop s).hom.app (op W)
        ((β.hom.app V.unop).hom.app (op W) p) =
      (sectionwiseValue f hX hY V.unop s).hom.app (op W) p
    rw [hβ V.unop W p]
    rfl
  -- Step 7: connect LHS and RHS of the goal to `hdirect` and `hgeom`.
  have hlhs_eval :
      (((sheafificationAdjunction JX CommRingCat.{u + 1}).homEquiv
        (structurePresheaf X.toSchPseudofunctor) Tf)
        ((ringedInverseDirectAdjunction F).homEquiv OX OY lhs)).app V s =
      (F.adj.homEquiv (UX.obj OX) (UY.obj OY) (a'.hom.app (UX.obj OX) ≫ φ)).hom.app V s' := by
    rw [Adjunction.homEquiv_unit]
    exact congrArg (fun m => m.hom.app V s') hdirect
  have hrhs_eval :
      (((sheafificationAdjunction JX CommRingCat.{u + 1}).homEquiv
        (structurePresheaf X.toSchPseudofunctor) Tf)
        (structureSheafRingMap f hX hY)).app V s =
      sectionwiseValue f hX hY V.unop s :=
    congrArg (fun m => m.app V s)
      (((sheafificationAdjunction JX CommRingCat.{u + 1}).homEquiv
        (structurePresheaf X.toSchPseudofunctor) Tf).apply_symm_apply _)
  exact hlhs_eval.trans (hgeom.trans hrhs_eval.symm)

end HodgeAtoms.Stack
