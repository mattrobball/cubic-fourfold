module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«5acaf1165906981cb1c4d238»
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.action_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product_public.coherentActionTwoFibreProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.maps.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.strict_leg
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.refinement
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_is_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_isStack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.maps.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product_public.coherentActionTwoFibreProduct.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

variable {S : Scheme.{u}} {T : Grp (Over S)}

/-- Restriction of fixed objects, shrunk to small hom sets. -/
noncomputable def torusFixedStageRes
    {X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U) :
    torusFixedFiberCat X A i U ⟶ torusFixedFiberCat X A i V := by
  letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
  letI : (HomotopyFixedFiber.evaluate i.overTarget A V).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 V
  letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A V) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A V)
  exact ((ShrinkHoms.equivalence _).inverse ⋙
    HomotopyFixedFiber.restrict i.overTarget (𝟙 i.presheaf) i.overTarget
      (Category.id_comp _) A f ⋙
    (ShrinkHoms.equivalence _).functor).toCatHom

/-- The evaluation functor of the stage map at a test object. -/
noncomputable def torusFixedStageEvalCat
    {X Y : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val}
    (D_Y : TorusFixedDiagram Y B) (α : A.action ⟶ B.action)
    (i : TorusReparametrizations T) (U : Over S) :
    torusFixedFiberCat X A i U ⟶ (D_Y.diagram.obj ⟨i⟩).val.obj ⟨op U⟩ := by
  letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
  letI : (HomotopyFixedFiber.evaluate i.overTarget B U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ B Y.property.1 U
  letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget B U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ B U)
  exact ((ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A U)).inverse ⋙
    HomotopyFixedFiber.map i.overTarget A B α U ⋙
    (ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget B U)).functor ⋙
    (eqToHom (D_Y.fiber_eq i U).symm).toFunctor).toCatHom

set_option backward.isDefEq.respectTransparency false

/-- The strong transformation underlying a stage map induced by an action map. -/
noncomputable def torusFixedDiagramStageStrongTransData
    {X Y : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val}
    (D_X : TorusFixedDiagram X A) (D_Y : TorusFixedDiagram Y B)
    (α : A.action ⟶ B.action)
    (i : TorusReparametrizations T) :
    { s : (D_X.diagram.obj ⟨i⟩).val ⟶ (D_Y.diagram.obj ⟨i⟩).val //
      ∀ U : Over S,
        (eqToHom (D_X.fiber_eq i U).symm).toFunctor ⋙ (s.app ⟨op U⟩).toFunctor =
          (torusFixedStageEvalCat D_Y α i U).toFunctor } := by
  let P := (D_X.diagram.obj ⟨i⟩).val
  let Q := (D_Y.diagram.obj ⟨i⟩).val
  let ex := (strictStrongTrans_exists
    (F := P) (G := Q)
    (E := fun U : Over S => torusFixedFiberCat X A i U)
    (hE := fun U => D_X.fiber_eq i U)
    (r := fun {V U} f => (torusFixedStageRes A i f).toFunctor)
    (hR := by
      intro V U f
      exact D_X.restrict i f)
    (hI := by
      intro U
      exact D_X.restrict_id i U)
    (hC := by
      intro W V U f g
      exact D_X.restrict_comp i f g)
    (ev := fun U => (torusFixedStageEvalCat D_Y α i U).toFunctor)
    (nu := by
      intro V U f
      letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
      letI : (HomotopyFixedFiber.evaluate i.overTarget A V).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 V
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A V) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A V)
      letI : (HomotopyFixedFiber.evaluate i.overTarget B U).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ B Y.property.1 U
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget B U) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ B U)
      letI : (HomotopyFixedFiber.evaluate i.overTarget B V).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ B Y.property.1 V
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget B V) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ B V)
      let IAU := (ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A U)).inverse
      let IAV := (ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A V)).inverse
      let FAV := (ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A V)).functor
      let FBU := (ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget B U)).functor
      let IBU := (ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget B U)).inverse
      let FBV := (ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget B V)).functor
      let RA := HomotopyFixedFiber.restrict i.overTarget (𝟙 i.presheaf) i.overTarget
        (Category.id_comp _) A f
      let RB := HomotopyFixedFiber.restrict i.overTarget (𝟙 i.presheaf) i.overTarget
        (Category.id_comp _) B f
      let mapU := HomotopyFixedFiber.map i.overTarget A B α U
      let mapV := HomotopyFixedFiber.map i.overTarget A B α V
      let eU := (eqToHom (D_Y.fiber_eq i U)).toFunctor
      let eUsym := (eqToHom (D_Y.fiber_eq i U).symm).toFunctor
      let eVsym := (eqToHom (D_Y.fiber_eq i V).symm).toFunctor
      have hres : (torusFixedStageRes A i f).toFunctor = IAU ⋙ RA ⋙ FAV := rfl
      have hQ := cat_eq_of_heq (D_Y.fiber_eq i U) (D_Y.fiber_eq i V) (D_Y.restrict i f)
      have hQfun : (Q.map ⟨f.op⟩).toFunctor = eU ⋙ IBU ⋙ RB ⋙ FBV ⋙ eVsym := by
        rw [hQ]
        rfl
      have hcancel : eUsym ⋙ eU = 𝟭 (torusFixedFiberCat Y B i U) := by
        have hcomp : (eqToHom (D_Y.fiber_eq i U).symm ≫
            eqToHom (D_Y.fiber_eq i U) : _) = 𝟙 _ := by
          rw [eqToHom_trans, eqToHom_refl]
        have h := congrArg CategoryTheory.Cat.Hom.toFunctor hcomp
        simpa only [CategoryTheory.Cat.Hom.comp_toFunctor,
          CategoryTheory.Cat.Hom.id_toFunctor, eUsym, eU] using h
      have hshrinkA : FAV ⋙ IAV = 𝟭 (HomotopyFixedFiber i.overTarget A V) := by
        simp only [FAV, IAV]
        exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ g => by
          simp only [Functor.comp_map, ShrinkHoms.equivalence, ShrinkHoms.functor,
            ShrinkHoms.inverse, Functor.id_map]
          erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
          exact Equiv.symm_apply_apply _ g)
      have hshrinkB : FBU ⋙ IBU = 𝟭 (HomotopyFixedFiber i.overTarget B U) := by
        simp only [FBU, IBU]
        exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ g => by
          simp only [Functor.comp_map, ShrinkHoms.equivalence, ShrinkHoms.functor,
            ShrinkHoms.inverse, Functor.id_map]
          erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
          exact Equiv.symm_apply_apply _ g)
      have hmap : RA ⋙ mapV = mapU ⋙ RB :=
        HomotopyFixedFiber.map_restrict i.overTarget A B
          (𝟙 i.presheaf) i.overTarget (Category.id_comp _) f α
      have hfun : ((torusFixedStageRes A i f).toFunctor ⋙ (IAV ⋙ mapV ⋙ FBV ⋙ eVsym)) =
          ((IAU ⋙ mapU ⋙ FBU ⋙ eUsym) ⋙ (Q.map ⟨f.op⟩).toFunctor) := by
        rw [hres, hQfun]
        have hL : ((IAU ⋙ RA ⋙ FAV) ⋙ (IAV ⋙ mapV ⋙ FBV ⋙ eVsym)) =
            (IAU ⋙ RA ⋙ mapV ⋙ FBV ⋙ eVsym) := by
          calc
            ((IAU ⋙ RA ⋙ FAV) ⋙ (IAV ⋙ mapV ⋙ FBV ⋙ eVsym))
                = (IAU ⋙ RA ⋙ (FAV ⋙ IAV) ⋙ mapV ⋙ FBV ⋙ eVsym) := rfl
            _ = (IAU ⋙ RA ⋙ (𝟭 _) ⋙ mapV ⋙ FBV ⋙ eVsym) := by rw [hshrinkA]
            _ = (IAU ⋙ RA ⋙ mapV ⋙ FBV ⋙ eVsym) := rfl
        have hR : ((IAU ⋙ mapU ⋙ FBU ⋙ eUsym) ⋙
            (eU ⋙ IBU ⋙ RB ⋙ FBV ⋙ eVsym)) =
            (IAU ⋙ mapU ⋙ RB ⋙ FBV ⋙ eVsym) := by
          calc
            ((IAU ⋙ mapU ⋙ FBU ⋙ eUsym) ⋙ (eU ⋙ IBU ⋙ RB ⋙ FBV ⋙ eVsym))
                = (IAU ⋙ mapU ⋙ FBU ⋙ (eUsym ⋙ eU) ⋙ IBU ⋙ RB ⋙ FBV ⋙ eVsym) := rfl
            _ = (IAU ⋙ mapU ⋙ FBU ⋙ (𝟭 (torusFixedFiberCat Y B i U)) ⋙ IBU ⋙ RB ⋙ FBV ⋙ eVsym) := by
                rw [hcancel]
            _ = (IAU ⋙ mapU ⋙ FBU ⋙ IBU ⋙ RB ⋙ FBV ⋙ eVsym) := rfl
            _ = (IAU ⋙ mapU ⋙ (FBU ⋙ IBU) ⋙ RB ⋙ FBV ⋙ eVsym) := rfl
            _ = (IAU ⋙ mapU ⋙ (𝟭 (HomotopyFixedFiber i.overTarget B U)) ⋙ RB ⋙ FBV ⋙ eVsym) := by
                rw [hshrinkB]
            _ = (IAU ⋙ mapU ⋙ RB ⋙ FBV ⋙ eVsym) := rfl
        have hmid : (IAU ⋙ RA ⋙ mapV ⋙ FBV ⋙ eVsym) =
            (IAU ⋙ mapU ⋙ RB ⋙ FBV ⋙ eVsym) := by
          calc
            (IAU ⋙ RA ⋙ mapV ⋙ FBV ⋙ eVsym)
                = (IAU ⋙ (RA ⋙ mapV) ⋙ FBV ⋙ eVsym) := rfl
            _ = (IAU ⋙ (mapU ⋙ RB) ⋙ FBV ⋙ eVsym) := by rw [hmap]
            _ = (IAU ⋙ mapU ⋙ RB ⋙ FBV ⋙ eVsym) := rfl
        exact hL.trans (hmid.trans hR.symm)
      exact eqToIso hfun)
    (nu_id := by
      intro U y hr
      letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
      letI : (HomotopyFixedFiber.evaluate i.overTarget B U).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ B Y.property.1 U
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget B U) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ B U)
      obtain ⟨h, e⟩ := D_Y.restrict_id i U
      rw [e]
      dsimp only
      rw [CategoryTheory.eqToIso.hom, CategoryTheory.eqToHom_app,
        CategoryTheory.Cat.eqToHom_app, eqToHom_trans])
    (nu_comp := by
      intro W V U f g y hr
      letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
      letI : (HomotopyFixedFiber.evaluate i.overTarget A V).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 V
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A V) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A V)
      letI : (HomotopyFixedFiber.evaluate i.overTarget A W).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 W
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A W) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A W)
      letI : (HomotopyFixedFiber.evaluate i.overTarget B U).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ B Y.property.1 U
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget B U) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ B U)
      letI : (HomotopyFixedFiber.evaluate i.overTarget B V).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ B Y.property.1 V
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget B V) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ B V)
      obtain ⟨h, e⟩ := D_Y.restrict_comp i f g
      rw [e]
      dsimp only
      simp only [CategoryTheory.eqToIso.hom, CategoryTheory.eqToHom_app,
        CategoryTheory.Cat.eqToHom_app, CategoryTheory.eqToHom_map, eqToHom_trans]))
  refine ⟨Classical.choose ex, ?_⟩
  exact (Classical.choose_spec ex).1

/-- The strong transformation underlying the stage map. -/
noncomputable def torusFixedDiagramStageStrongTrans
    {X Y : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val}
    (D_X : TorusFixedDiagram X A) (D_Y : TorusFixedDiagram Y B)
    (α : A.action ⟶ B.action)
    (i : TorusReparametrizations T) :
    (D_X.diagram.obj ⟨i⟩).val ⟶ (D_Y.diagram.obj ⟨i⟩).val :=
  (torusFixedDiagramStageStrongTransData D_X D_Y α i).1

/-- An action map induces a map between the corresponding reparametrized fixed stages. -/
noncomputable def torusFixedDiagramStageMap
    {X Y : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val}
    (D_X : TorusFixedDiagram X A) (D_Y : TorusFixedDiagram Y B)
    (α : A.action ⟶ B.action)
    (i : TorusReparametrizations T) :
    D_X.diagram.obj ⟨i⟩ ⟶ D_Y.diagram.obj ⟨i⟩ :=
  Bicategory.InducedBicategory.mkHom (torusFixedDiagramStageStrongTrans D_X D_Y α i)

/-- The fibre functor of a stage map, after unshrinking the source. -/
theorem torusFixedDiagramStageMap_eval
    {X Y : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val}
    (D_X : TorusFixedDiagram X A) (D_Y : TorusFixedDiagram Y B)
    (α : A.action ⟶ B.action)
    (i : TorusReparametrizations T) (U : Over S) :
    (eqToHom (D_X.fiber_eq i U).symm).toFunctor ⋙
        ((Bicategory.InducedBicategory.mkHom
          (torusFixedDiagramStageStrongTrans D_X D_Y α i)).hom.app ⟨op U⟩).toFunctor =
      (torusFixedStageEvalCat D_Y α i U).toFunctor :=
  (torusFixedDiagramStageStrongTransData D_X D_Y α i).2 U

end HodgeAtoms
