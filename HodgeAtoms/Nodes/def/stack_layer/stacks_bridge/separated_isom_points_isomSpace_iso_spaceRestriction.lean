module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeDiagonalIsomSpace
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_isom_points_gt_fiber_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_isom_points_equiv_transport
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_isom_points_morRestrict_coherence

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- Pullback comparison for a fibre object `x` over `U` identified over `U` with the evaluation at
the identity of a map `c : h_U ⟶ 𝒳`: over every `W` in the big fppf site of `U`, the chosen
pullback of `x` is isomorphic in the fibre to the evaluation of `c` at `W`, via a morphism lifting
the iterated slice map. -/
private theorem isomSpace_point_pullback_lift (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (𝒳 : StackOver S) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    [(toCatFiberedInGroupoids B S hS 𝒳).val.p.IsFibered]
    (x : (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber U)
    (c : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X)
    (hc_id : 𝒳.str ((c.app (.mk (op U.left.obj))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)) = U.hom.hom)
    (hc : ∀ (T : Scheme.{u}) (h : T ⟶ U.left.obj),
      𝒳.str ((c.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ U.hom.hom)
    (e : x.val ≅ (toCatFiberedInGroupoidsObj B S hS (⟨⟨U, (c.app (.mk (op U.left.obj))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, hc_id⟩ :
        ToBigFppfObj B S hS 𝒳)))
    (he : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 U) e.hom)
    (W : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ) :
    ∃ (α : (Stacks.CategoryTheory.Functor.pullbackFiber (toCatFiberedInGroupoids B S hS 𝒳).val.p) x
        ((Over.iteratedSliceBackward U).obj W.unop).hom ≅
      (⟨toCatFiberedInGroupoidsObj B S hS
        (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
          (c.app (.mk (op W.unop.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj)) from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
          hc W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳),
        toCatFiberedInGroupoids_p_obj B S hS _⟩ :
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
          ((Over.iteratedSliceBackward U).obj W.unop).left))
      (ψ : (⟨toCatFiberedInGroupoidsObj B S hS
        (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
          (c.app (.mk (op W.unop.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj)) from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
          hc W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳),
        toCatFiberedInGroupoids_p_obj B S hS _⟩ :
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
          ((Over.iteratedSliceBackward U).obj W.unop).left).val ⟶
        toCatFiberedInGroupoidsObj B S hS
          (⟨⟨U, (c.app (.mk (op U.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, hc_id⟩ :
            ToBigFppfObj B S hS 𝒳)),
      CategoryTheory.Functor.Fiber.fiberInclusion.map α.hom ≫ (ψ ≫ e.inv) =
        CategoryTheory.Functor.IsPreFibered.pullbackMap x.property
          ((Over.iteratedSliceBackward U).obj W.unop).hom ∧
      (toCatFiberedInGroupoidsToObj B S hS 𝒳).map ψ =
        eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _) ≫
          (⟨((Over.iteratedSliceBackward U).obj W.unop).hom,
            (c.app (.mk (op W.unop.left.obj))).toFunctor.map
                (eqToHom ((by
                  show ((Pseudofunctor.ofPresheaf (yoneda.obj U.left.obj)).map
                      W.unop.hom.hom.op.toLoc).toFunctor.obj
                      (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩) =
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)
                  simp
                  exact congrArg (fun q => (show ULift.{u + 1}
                    (Discrete (W.unop.left.obj ⟶ U.left.obj)) from ⟨⟨q⟩⟩))
                    (CategoryTheory.Category.comp_id _)) :
                  ((schemeStack U.left.obj).toSchPseudofunctor.map
                      W.unop.hom.hom.op.toLoc).toFunctor.obj
                      (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩) =
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)).symm) ≫
              (Cat.Hom.toNatIso (c.naturality W.unop.hom.hom.op.toLoc)).hom.app
                (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩ :
            ToBigFppfHom
              (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                (c.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                hc W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)
              (⟨⟨U, (c.app (.mk (op U.left.obj))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, hc_id⟩ :
                ToBigFppfObj B S hS 𝒳)) ≫
        eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _).symm ∧
      (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
        ((Over.iteratedSliceBackward U).obj W.unop).hom ψ ∧
      (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
        (𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left)
        (CategoryTheory.Functor.Fiber.fiberInclusion.map α.hom) ∧
      (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
        (𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left)
        (CategoryTheory.Functor.Fiber.fiberInclusion.map α.inv) := by
  have hp : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (toCatFiberedInGroupoids B S hS 𝒳).val.p) :=
    (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids
  set G := (Over.iteratedSliceBackward U).obj W.unop with hG
  set u : W.unop.left.obj ⟶ U.left.obj := W.unop.hom.hom with hu
  have hobjEq : ((schemeStack U.left.obj).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩) =
      (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj)) from ⟨⟨u⟩⟩) := by
    show ((Pseudofunctor.ofPresheaf (yoneda.obj U.left.obj)).map u.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩) =
        (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj)) from ⟨⟨u⟩⟩)
    simp [hu]
  let aFiberObj : (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber G.left :=
    ⟨toCatFiberedInGroupoidsObj B S hS
      (⟨⟨G.left, (c.app (.mk (op W.unop.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj)) from ⟨⟨u⟩⟩)⟩,
        hc W.unop.left.obj u⟩ : ToBigFppfObj B S hS 𝒳),
      toCatFiberedInGroupoids_p_obj B S hS _⟩
  let bObj : ToBigFppfObj B S hS 𝒳 :=
    (⟨⟨U, (c.app (.mk (op U.left.obj))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, hc_id⟩ :
      ToBigFppfObj B S hS 𝒳)
  let Gt := toCatFiberedInGroupoidsToObj B S hS 𝒳
  set ψToBig : ToBigFppfHom (⟨⟨G.left, (c.app (.mk (op W.unop.left.obj))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj)) from ⟨⟨u⟩⟩)⟩,
      hc W.unop.left.obj u⟩ : ToBigFppfObj B S hS 𝒳) bObj :=
    ⟨G.hom, (c.app (.mk (op W.unop.left.obj))).toFunctor.map (eqToHom hobjEq.symm) ≫
      (Cat.Hom.toNatIso (c.naturality u.op.toLoc)).hom.app
        (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩ with hψdef
  let ψval : aFiberObj.val ⟶ toCatFiberedInGroupoidsObj B S hS bObj :=
    Gt.preimage (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _) ≫ ψToBig ≫
      eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS bObj).symm)
  have hψval : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift G.hom ψval := by
    apply CategoryTheory.IsHomLift.of_fac' _ _ _ aFiberObj.property
      (toCatFiberedInGroupoids_p_obj B S hS bObj)
    have hmapEqProj : ∀ {X Y : ToBigFppfObj B S hS 𝒳} (h : X = Y),
          (toBigFppfProj B S hS 𝒳).map (eqToHom h) =
            eqToHom (congrArg (toBigFppfProj B S hS 𝒳).obj h) := by
        intro X Y h
        cases h
        simp
    have h1 : (Gt ⋙ toBigFppfProj B S hS 𝒳).map ψval =
        eqToHom (congrArg (toBigFppfProj B S hS 𝒳).obj
          (toCatFiberedInGroupoidsToObj_obj B S hS _)) ≫
        eqToHom (toBigFppfProj_obj B S hS 𝒳 _) ≫ G.hom ≫
        eqToHom (toBigFppfProj_obj B S hS 𝒳 bObj).symm ≫
        eqToHom (congrArg (toBigFppfProj B S hS 𝒳).obj
          (toCatFiberedInGroupoidsToObj_obj B S hS bObj).symm) := by
      show (toBigFppfProj B S hS 𝒳).map (Gt.map ψval) = _
      rw [show Gt.map ψval =
        eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _) ≫ ψToBig ≫
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS bObj).symm from Gt.map_preimage _]
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      simp only [hψdef, hmapEqProj, toBigFppfProj_map, CategoryTheory.Category.assoc,
        CategoryTheory.eqToHom_trans]
    have hnat := (eqToHom (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳).symm).naturality ψval
    simp only [eqToHom_app] at hnat
    have h2 : (toCatFiberedInGroupoids B S hS 𝒳).val.p.map ψval ≫
          eqToHom (Functor.congr_obj (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳).symm
            (toCatFiberedInGroupoidsObj B S hS bObj)) =
        eqToHom aFiberObj.property ≫ G.hom ≫
          eqToHom (toCatFiberedInGroupoids_p_obj B S hS bObj).symm ≫
          eqToHom (Functor.congr_obj (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳).symm
            (toCatFiberedInGroupoidsObj B S hS bObj)) := by
      rw [hnat, h1]
      simp [CategoryTheory.Category.assoc, CategoryTheory.eqToHom_trans,
        ← CategoryTheory.Functor.comp_obj, toCatFiberedInGroupoidsToObj_comp_proj,
        toCatFiberedInGroupoids_p_obj, toBigFppfProj_obj]
    exact (cancel_mono _).mp h2
  have hψ : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift G.hom (ψval ≫ e.inv) := by
    haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 U) e.inv := by
      apply CategoryTheory.IsHomLift.of_fac' _ _ _
        (toCatFiberedInGroupoids_p_obj B S hS bObj) x.property
      have hfac := CategoryTheory.IsHomLift.fac' ((toCatFiberedInGroupoids B S hS 𝒳).val.p)
        (𝟙 U) e.hom
      calc (toCatFiberedInGroupoids B S hS 𝒳).val.p.map e.inv
          = inv ((toCatFiberedInGroupoids B S hS 𝒳).val.p.map e.hom) := by rw [← CategoryTheory.Functor.map_inv, CategoryTheory.IsIso.eq_inv_of_hom_inv_id (Iso.hom_inv_id e)]
        _ = eqToHom (toCatFiberedInGroupoids_p_obj B S hS bObj) ≫ 𝟙 U ≫
            eqToHom x.property.symm := by
          have h1 : (toCatFiberedInGroupoids B S hS 𝒳).val.p.map e.hom =
              eqToHom x.property ≫ 𝟙 U ≫ eqToHom (toCatFiberedInGroupoids_p_obj B S hS bObj).symm := by
            rw [hfac]
          simp only [h1, CategoryTheory.IsIso.inv_comp, CategoryTheory.inv_eqToHom, CategoryTheory.IsIso.inv_id]
          rw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id, CategoryTheory.eqToHom_trans]
    haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift G.hom ψval := hψval
    simpa using (inferInstance :
      (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (G.hom ≫ 𝟙 U) (ψval ≫ e.inv))
  haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsStronglyCartesian G.hom (ψval ≫ e.inv) :=
    hp.isStronglyCartesian_homLift _ _
  haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift G.hom
      (CategoryTheory.Functor.IsPreFibered.pullbackMap x.property G.hom) :=
    inferInstanceAs ((toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift G.hom
      (CategoryTheory.Functor.IsPreFibered.pullbackMap x.property G.hom))
  haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsStronglyCartesian G.hom
      (CategoryTheory.Functor.IsPreFibered.pullbackMap x.property G.hom) :=
    hp.isStronglyCartesian_homLift G.hom
      (CategoryTheory.Functor.IsPreFibered.pullbackMap x.property G.hom)
  let αt : ((Stacks.CategoryTheory.Functor.pullbackFiber (toCatFiberedInGroupoids B S hS 𝒳).val.p) x G.hom).val ≅ aFiberObj.val :=
    CategoryTheory.Functor.IsStronglyCartesian.domainIsoOfBaseIso
      (p := (toCatFiberedInGroupoids B S hS 𝒳).val.p) (g := Iso.refl G.left)
      (f := G.hom) (f' := G.hom) (a := aFiberObj.val)
      (a' := CategoryTheory.Functor.IsPreFibered.pullbackObj x.property G.hom)
      (CategoryTheory.Category.id_comp _).symm (ψval ≫ e.inv)
      (CategoryTheory.Functor.IsPreFibered.pullbackMap x.property G.hom)
  haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 G.left) αt.hom :=
    CategoryTheory.Functor.IsStronglyCartesian.domainUniqueUpToIso_inv_isHomLift
      (p := (toCatFiberedInGroupoids B S hS 𝒳).val.p) (g := Iso.refl G.left)
      (f := G.hom) (f' := G.hom) (a := aFiberObj.val)
      (a' := CategoryTheory.Functor.IsPreFibered.pullbackObj x.property G.hom)
      (CategoryTheory.Category.id_comp _).symm (ψval ≫ e.inv)
      (CategoryTheory.Functor.IsPreFibered.pullbackMap x.property G.hom)
  haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 G.left) αt.inv :=
    CategoryTheory.Functor.IsStronglyCartesian.domainUniqueUpToIso_hom_isHomLift
      (p := (toCatFiberedInGroupoids B S hS 𝒳).val.p) (g := Iso.refl G.left)
      (f := G.hom) (f' := G.hom) (a := aFiberObj.val)
      (a' := CategoryTheory.Functor.IsPreFibered.pullbackObj x.property G.hom)
      (CategoryTheory.Category.id_comp _).symm (ψval ≫ e.inv)
      (CategoryTheory.Functor.IsPreFibered.pullbackMap x.property G.hom)
  have hfacα : αt.hom ≫ (ψval ≫ e.inv) =
      CategoryTheory.Functor.IsPreFibered.pullbackMap x.property G.hom := by
    show (CategoryTheory.Functor.IsStronglyCartesian.domainIsoOfBaseIso
        (p := (toCatFiberedInGroupoids B S hS 𝒳).val.p) (g := Iso.refl G.left)
        (f := G.hom) (f' := G.hom) (a := aFiberObj.val)
        (a' := CategoryTheory.Functor.IsPreFibered.pullbackObj x.property G.hom)
        (CategoryTheory.Category.id_comp _).symm (ψval ≫ e.inv)
        (CategoryTheory.Functor.IsPreFibered.pullbackMap x.property G.hom)).hom ≫
      (ψval ≫ e.inv) = CategoryTheory.Functor.IsPreFibered.pullbackMap x.property G.hom
    rw [CategoryTheory.Functor.IsStronglyCartesian.domainIsoOfBaseIso_hom]
    exact CategoryTheory.Functor.IsCartesian.fac
      (toCatFiberedInGroupoids B S hS 𝒳).val.p G.hom (ψval ≫ e.inv)
      (CategoryTheory.Functor.IsPreFibered.pullbackMap x.property G.hom)
  refine ⟨⟨CategoryTheory.Functor.Fiber.homMk _ _ αt.hom,
    CategoryTheory.Functor.Fiber.homMk _ _ αt.inv, by
      ext
      simp only [CategoryTheory.Functor.Fiber.fiberInclusion_homMk, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_id]
      show αt.hom ≫ αt.inv = 𝟙 (((Stacks.CategoryTheory.Functor.pullbackFiber (toCatFiberedInGroupoids B S hS 𝒳).val.p) x G.hom).val)
      exact Iso.hom_inv_id αt, by
      ext
      simp only [CategoryTheory.Functor.Fiber.fiberInclusion_homMk, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_id]
      show αt.inv ≫ αt.hom = 𝟙 aFiberObj.val
      exact Iso.inv_hom_id αt⟩, ψval, ?_, Gt.map_preimage _, hψval, ?_, ?_⟩
  · simpa only [CategoryTheory.Functor.Fiber.fiberInclusion_homMk] using hfacα
  · simpa only [CategoryTheory.Functor.Fiber.fiberInclusion_homMk] using
      (inferInstance : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 G.left) αt.hom)
  · simpa only [CategoryTheory.Functor.Fiber.fiberInclusion_homMk] using
      (inferInstance : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 G.left) αt.inv)

/-- Converting a section of `isomSpace` over `W` (an isomorphism between the pullbacks of `x₁`
and `x₂` along the iterated slice morphism) into an isomorphism between the evaluations of `a`
and `b` at `W`, given fibre comparison isomorphisms `α₁W`, `α₂W`. -/
private theorem isomSpace_hom_to_fiber_iso (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (𝒳 : StackOver S) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    [(toCatFiberedInGroupoids B S hS 𝒳).val.p.IsFibered]
    (x₁ x₂ : (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber U)
    (a b : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X)
    (W : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ)
    (hca : 𝒳.str ((a.app (.mk (op W.unop.left.obj))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
        from ⟨⟨W.unop.hom.hom⟩⟩)) = W.unop.hom.hom ≫ U.hom.hom)
    (hcb : 𝒳.str ((b.app (.mk (op W.unop.left.obj))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
        from ⟨⟨W.unop.hom.hom⟩⟩)) = W.unop.hom.hom ≫ U.hom.hom)
    (α₁W : (Stacks.CategoryTheory.Functor.pullbackFiber (toCatFiberedInGroupoids B S hS 𝒳).val.p) x₁
        ((Over.iteratedSliceBackward U).obj W.unop).hom ≅
      (⟨toCatFiberedInGroupoidsObj B S hS
        (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
          (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
              from ⟨⟨W.unop.hom.hom⟩⟩)⟩, hca⟩ : ToBigFppfObj B S hS 𝒳),
        toCatFiberedInGroupoids_p_obj B S hS _⟩ :
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
          ((Over.iteratedSliceBackward U).obj W.unop).left))
    (α₂W : (Stacks.CategoryTheory.Functor.pullbackFiber (toCatFiberedInGroupoids B S hS 𝒳).val.p) x₂
        ((Over.iteratedSliceBackward U).obj W.unop).hom ≅
      (⟨toCatFiberedInGroupoidsObj B S hS
        (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
          (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
              from ⟨⟨W.unop.hom.hom⟩⟩)⟩, hcb⟩ : ToBigFppfObj B S hS 𝒳),
        toCatFiberedInGroupoids_p_obj B S hS _⟩ :
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
          ((Over.iteratedSliceBackward U).obj W.unop).left))
    (m : (Stacks.AlgebraicGeometry.Stack.isomSpace B S hS
      (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).obj W) :
    ∃ i : (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
            from ⟨⟨W.unop.hom.hom⟩⟩) ≅
        (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
            from ⟨⟨W.unop.hom.hom⟩⟩),
      CategoryTheory.Functor.Fiber.fiberInclusion.map (α₁W.inv ≫ m.val ≫ α₂W.hom) =
        (toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
          (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS
            (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
              (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                  from ⟨⟨W.unop.hom.hom⟩⟩)⟩, hca⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            (⟨𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left,
              i.hom ≫ (Cat.Hom.toNatIso
                (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.unop.left.obj)))).inv.app
                ((b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩))⟩ :
              ToBigFppfHom
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩, hca⟩ : ToBigFppfObj B S hS 𝒳)
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩, hcb⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS
              (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩)⟩, hcb⟩ :
                ToBigFppfObj B S hS 𝒳)).symm) ∧
      CategoryTheory.Functor.Fiber.fiberInclusion.map
          (α₂W.inv ≫ (Classical.choose (@CategoryTheory.IsIso.out _ _ _ _ _ (m.property : IsIso m.val))) ≫ α₁W.hom) =
        (toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
          (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS
            (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
              (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                  from ⟨⟨W.unop.hom.hom⟩⟩)⟩, hcb⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            (⟨𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left,
              i.inv ≫ (Cat.Hom.toNatIso
                (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.unop.left.obj)))).inv.app
                ((a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩))⟩ :
              ToBigFppfHom
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩, hcb⟩ : ToBigFppfObj B S hS 𝒳)
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩, hca⟩ :
                  ToBigFppfObj B S hS 𝒳)) ≫
            eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS
              (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩)⟩, hca⟩ :
                ToBigFppfObj B S hS 𝒳)).symm) := by
  obtain ⟨mval, hmiso⟩ := m
  haveI : IsIso mval := hmiso
  have hspec1 : ∀ {Z : (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
        ((Over.iteratedSliceBackward U).obj W.unop).left}
      (f : (Stacks.CategoryTheory.Functor.pullbackFiber (toCatFiberedInGroupoids B S hS 𝒳).val.p) x₁
        ((Over.iteratedSliceBackward U).obj W.unop).hom ⟶ Z),
      mval ≫ (Classical.choose (@CategoryTheory.IsIso.out _ _ _ _ _ hmiso)) ≫ f = f := by
    intro Z f
    rw [← CategoryTheory.Category.assoc,
      (Classical.choose_spec (@CategoryTheory.IsIso.out _ _ _ _ _ hmiso)).1,
      CategoryTheory.Category.id_comp]
  have hspec2 : ∀ {Z : (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
        ((Over.iteratedSliceBackward U).obj W.unop).left}
      (f : (Stacks.CategoryTheory.Functor.pullbackFiber (toCatFiberedInGroupoids B S hS 𝒳).val.p) x₂
        ((Over.iteratedSliceBackward U).obj W.unop).hom ⟶ Z),
      (Classical.choose (@CategoryTheory.IsIso.out _ _ _ _ _ hmiso)) ≫ mval ≫ f = f := by
    intro Z f
    rw [← CategoryTheory.Category.assoc,
      (Classical.choose_spec (@CategoryTheory.IsIso.out _ _ _ _ _ hmiso)).2,
      CategoryTheory.Category.id_comp]
  refine gtFiberIso_to_iso B S hS 𝒳 ((Over.iteratedSliceBackward U).obj W.unop).left
    ((a.app (.mk (op W.unop.left.obj))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
        from ⟨⟨W.unop.hom.hom⟩⟩))
    ((b.app (.mk (op W.unop.left.obj))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
        from ⟨⟨W.unop.hom.hom⟩⟩))
    hca hcb
    (CategoryTheory.Functor.Fiber.fiberInclusion.map (α₁W.inv ≫ mval ≫ α₂W.hom))
    (CategoryTheory.Functor.Fiber.fiberInclusion.map
      (α₂W.inv ≫ (Classical.choose (@CategoryTheory.IsIso.out _ _ _ _ _ hmiso)) ≫ α₁W.hom))
    inferInstance inferInstance ?_ ?_
  · show CategoryTheory.Functor.Fiber.fiberInclusion.map (α₁W.inv ≫ mval ≫ α₂W.hom) ≫
        CategoryTheory.Functor.Fiber.fiberInclusion.map
          (α₂W.inv ≫ (Classical.choose (@CategoryTheory.IsIso.out _ _ _ _ _ hmiso)) ≫
            α₁W.hom) = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    simp only [CategoryTheory.Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, CategoryTheory.IsIso.hom_inv_id_assoc, CategoryTheory.IsIso.inv_hom_id_assoc,
      hspec1, hspec2, CategoryTheory.Functor.map_id,
      CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
  · show CategoryTheory.Functor.Fiber.fiberInclusion.map
        (α₂W.inv ≫ (Classical.choose (@CategoryTheory.IsIso.out _ _ _ _ _ hmiso)) ≫
          α₁W.hom) ≫
        CategoryTheory.Functor.Fiber.fiberInclusion.map (α₁W.inv ≫ mval ≫ α₂W.hom) = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    simp only [CategoryTheory.Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, CategoryTheory.IsIso.hom_inv_id_assoc, CategoryTheory.IsIso.inv_hom_id_assoc,
      hspec1, hspec2, CategoryTheory.Functor.map_id,
      CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]

/-- Fibre-level naturality square relating the transported isomorphism between evaluations of `a`
and `b` along `vlh0 : T ⟶ T'` to the naturality components of `a` and `b`. -/
private theorem isomSpace_fibre_square {S : Scheme.{u}} (𝒳 : StackOver S) {U₀ T T' : Scheme.{u}}
    (a b : StackInGroupoids.Hom (schemeStack U₀) 𝒳.X)
    (vlh0 : T ⟶ T') (q' : T' ⟶ U₀) (q : T ⟶ U₀) (hvlhu : vlh0 ≫ q' = q)
    (j : (a.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ U₀)) from ⟨⟨q'⟩⟩) ≅
      (b.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ U₀)) from ⟨⟨q'⟩⟩)) :
    let sectionAt {Z : Scheme.{u}} (v : Z ⟶ U₀) :
        (schemeStack U₀).toSchPseudofunctor.obj (.mk (op Z)) :=
      show ULift.{u + 1} (Discrete (Z ⟶ U₀)) from ⟨⟨v⟩⟩
    let i := cast (congrArg (fun v : T ⟶ U₀ =>
      (a.app (.mk (op T))).toFunctor.obj (sectionAt v) ≅
        (b.app (.mk (op T))).toFunctor.obj (sectionAt v)) hvlhu)
      (cast (mapObjIso_eq a b (vlh0 ≫ q') (vlh0 ≫ q'))
        (transpIso (α := a) (β := b) vlh0 (cast (mapObjIso_eq a b q' q').symm j)))
    i.hom ≫
        ((b.app (.mk (op T))).toFunctor.map (eqToHom (congrArg sectionAt hvlhu.symm)) ≫
          (Cat.Hom.toNatIso (b.naturality vlh0.op.toLoc)).hom.app (sectionAt q')) =
      ((a.app (.mk (op T))).toFunctor.map (eqToHom (congrArg sectionAt hvlhu.symm)) ≫
        (Cat.Hom.toNatIso (a.naturality vlh0.op.toLoc)).hom.app (sectionAt q')) ≫
        (𝒳.X.toSchPseudofunctor.map vlh0.op.toLoc).toFunctor.map j.hom := by
  intro sectionAt i
  have castIsoHom {v v' : T ⟶ U₀} (eq : v = v')
      (k : (a.app (.mk (op T))).toFunctor.obj (sectionAt v) ≅
        (b.app (.mk (op T))).toFunctor.obj (sectionAt v)) :
      (cast (congrArg (fun w => (a.app (.mk (op T))).toFunctor.obj (sectionAt w) ≅
          (b.app (.mk (op T))).toFunctor.obj (sectionAt w)) eq) k).hom =
        (a.app (.mk (op T))).toFunctor.map (eqToHom (congrArg sectionAt eq.symm)) ≫
          k.hom ≫
          (b.app (.mk (op T))).toFunctor.map (eqToHom (congrArg sectionAt eq)) := by
    cases eq
    simp only [cast_eq, eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]
  have hi := castIsoHom hvlhu
    (cast (mapObjIso_eq a b (vlh0 ≫ q') (vlh0 ≫ q'))
      (transpIso (α := a) (β := b) vlh0 (cast (mapObjIso_eq a b q' q').symm j)))
  change i.hom = _ at hi
  have htransport := congrArg Iso.hom (transpIso_cast_eq a b vlh0 (p := q') (q := q') j)
  rw [hi, htransport]
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
    Iso.app_hom, Iso.app_inv]
  have hcancel :
      (b.app (.mk (op T))).toFunctor.map (eqToHom (congrArg sectionAt hvlhu)) ≫
        (b.app (.mk (op T))).toFunctor.map (eqToHom (congrArg sectionAt hvlhu.symm)) = 𝟙 _ := by
    rw [← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
  simp only [Category.assoc]
  rw [reassoc_of% hcancel]
  simp only [sectionAt, Iso.inv_hom_id_app, Cat.Hom.comp_toFunctor, Functor.comp_obj,
    Category.comp_id]

/-- For two objects `x₁, x₂` of the fibre of the bridge stack over `U` that are isomorphic over `U` to
the objects at the identity of two maps `a, b : h_U ⟶ 𝒳` over `U`, the StacksFrontier Isom
space `Isom(x₁, x₂)` on the big fppf site of `U` is isomorphic to the restriction to that site
of the Isom presheaf `Isom_U(a, b)` of any representing algebraic space `R`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_isom_points.isomSpace_iso_spaceRestriction"]
theorem isomSpace_iso_spaceRestriction_isomSpace (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (𝒳 : StackOver S) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (x₁ x₂ : (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber U)
    (a b : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X)
    (ha : 𝒳.str ((a.app (.mk (op U.left.obj))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)) = U.hom.hom)
    (hb : 𝒳.str ((b.app (.mk (op U.left.obj))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)) = U.hom.hom)
    (e₁ : x₁.val ≅ (toCatFiberedInGroupoidsObj B S hS (⟨⟨U, (a.app (.mk (op U.left.obj))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, ha⟩ :
        ToBigFppfObj B S hS 𝒳)))
    (e₂ : x₂.val ≅ (toCatFiberedInGroupoidsObj B S hS (⟨⟨U, (b.app (.mk (op U.left.obj))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, hb⟩ :
        ToBigFppfObj B S hS 𝒳)))
    (he₁ : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 U) e₁.hom)
    (he₂ : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 U) e₂.hom)
    (R : SpaceRep a b) :
    Nonempty (Stacks.AlgebraicGeometry.Stack.isomSpace B S hS
        (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂ ≅
      (spaceRestriction B U.left.obj U.left.property R.isomSpace R.isomToBase).toFunctor) := by
  have hp : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (toCatFiberedInGroupoids B S hS 𝒳).val.p) :=
    (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids
  haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsFibered := hp.isFibered
  have key := isomSpace_point_pullback_lift B S hS 𝒳 U
  have hc_deriv : ∀ (c : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X)
      (hc_id : 𝒳.str ((c.app (.mk (op U.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)) = U.hom.hom)
      (T : Scheme.{u}) (h : T ⟶ U.left.obj),
      𝒳.str ((c.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ U.hom.hom := by
    intro c hc_id T h
    have hobjEq : ((schemeStack U.left.obj).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩) =
        (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩) := by
      show ((Pseudofunctor.ofPresheaf (yoneda.obj U.left.obj)).map h.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩) =
          (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩)
      simp
    have hiso : (c.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩) ≅
        (𝒳.X.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          ((c.app (.mk (op U.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)) :=
      eqToIso (congrArg (c.app (.mk (op T))).toFunctor.obj hobjEq.symm) ≪≫
        (Cat.Hom.toNatIso (c.naturality h.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)
    have hstr : 𝒳.str ((c.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩)) =
        𝒳.str ((𝒳.X.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          ((c.app (.mk (op U.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩))) :=
      hom_eq (yoneda.obj S) ((𝒳.toBase.app (.mk (op T))).toFunctor.map hiso.hom)
    exact hstr.trans ((str_pullback 𝒳 h _).trans (congrArg (fun q => h ≫ q) hc_id))
  have key₁ : ∀ (W : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ),
      ∃ (α : (Stacks.CategoryTheory.Functor.pullbackFiber (toCatFiberedInGroupoids B S hS 𝒳).val.p) x₁
          ((Over.iteratedSliceBackward U).obj W.unop).hom ≅
        (⟨toCatFiberedInGroupoidsObj B S hS
          (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
            (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj)) from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
            (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳),
          toCatFiberedInGroupoids_p_obj B S hS _⟩ :
          (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
            ((Over.iteratedSliceBackward U).obj W.unop).left))
        (ψ : (⟨toCatFiberedInGroupoidsObj B S hS
          (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
            (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj)) from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
            (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳),
          toCatFiberedInGroupoids_p_obj B S hS _⟩ :
          (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
            ((Over.iteratedSliceBackward U).obj W.unop).left).val ⟶
          toCatFiberedInGroupoidsObj B S hS
            (⟨⟨U, (a.app (.mk (op U.left.obj))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, ha⟩ :
              ToBigFppfObj B S hS 𝒳)),
        CategoryTheory.Functor.Fiber.fiberInclusion.map α.hom ≫ (ψ ≫ e₁.inv) =
          CategoryTheory.Functor.IsPreFibered.pullbackMap x₁.property
            ((Over.iteratedSliceBackward U).obj W.unop).hom ∧
        (toCatFiberedInGroupoidsToObj B S hS 𝒳).map ψ =
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _) ≫
            (⟨((Over.iteratedSliceBackward U).obj W.unop).hom,
              (a.app (.mk (op W.unop.left.obj))).toFunctor.map
                  (eqToHom ((by
                    show ((Pseudofunctor.ofPresheaf (yoneda.obj U.left.obj)).map
                        W.unop.hom.hom.op.toLoc).toFunctor.obj
                        (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩) =
                      (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                        from ⟨⟨W.unop.hom.hom⟩⟩)
                    simp
                    exact congrArg (fun q => (show ULift.{u + 1}
                      (Discrete (W.unop.left.obj ⟶ U.left.obj)) from ⟨⟨q⟩⟩))
                      (CategoryTheory.Category.comp_id _)) :
                    ((schemeStack U.left.obj).toSchPseudofunctor.map
                        W.unop.hom.hom.op.toLoc).toFunctor.obj
                        (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩) =
                      (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                        from ⟨⟨W.unop.hom.hom⟩⟩)).symm) ≫
                (Cat.Hom.toNatIso (a.naturality W.unop.hom.hom.op.toLoc)).hom.app
                  (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩ :
              ToBigFppfHom
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                  (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)
                (⟨⟨U, (a.app (.mk (op U.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, ha⟩ :
                  ToBigFppfObj B S hS 𝒳)) ≫
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _).symm ∧
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
          ((Over.iteratedSliceBackward U).obj W.unop).hom ψ ∧
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
          (𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left)
          (CategoryTheory.Functor.Fiber.fiberInclusion.map α.hom) ∧
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
          (𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left)
          (CategoryTheory.Functor.Fiber.fiberInclusion.map α.inv) :=
    fun W => key x₁ a ha (hc_deriv a ha) e₁ he₁ W
  have key₂ : ∀ (W : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ),
      ∃ (α : (Stacks.CategoryTheory.Functor.pullbackFiber (toCatFiberedInGroupoids B S hS 𝒳).val.p) x₂
          ((Over.iteratedSliceBackward U).obj W.unop).hom ≅
        (⟨toCatFiberedInGroupoidsObj B S hS
          (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
            (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj)) from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
            (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳),
          toCatFiberedInGroupoids_p_obj B S hS _⟩ :
          (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
            ((Over.iteratedSliceBackward U).obj W.unop).left))
        (ψ : (⟨toCatFiberedInGroupoidsObj B S hS
          (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
            (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj)) from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
            (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳),
          toCatFiberedInGroupoids_p_obj B S hS _⟩ :
          (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
            ((Over.iteratedSliceBackward U).obj W.unop).left).val ⟶
          toCatFiberedInGroupoidsObj B S hS
            (⟨⟨U, (b.app (.mk (op U.left.obj))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, hb⟩ :
              ToBigFppfObj B S hS 𝒳)),
        CategoryTheory.Functor.Fiber.fiberInclusion.map α.hom ≫ (ψ ≫ e₂.inv) =
          CategoryTheory.Functor.IsPreFibered.pullbackMap x₂.property
            ((Over.iteratedSliceBackward U).obj W.unop).hom ∧
        (toCatFiberedInGroupoidsToObj B S hS 𝒳).map ψ =
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _) ≫
            (⟨((Over.iteratedSliceBackward U).obj W.unop).hom,
              (b.app (.mk (op W.unop.left.obj))).toFunctor.map
                  (eqToHom ((by
                    show ((Pseudofunctor.ofPresheaf (yoneda.obj U.left.obj)).map
                        W.unop.hom.hom.op.toLoc).toFunctor.obj
                        (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩) =
                      (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                        from ⟨⟨W.unop.hom.hom⟩⟩)
                    simp
                    exact congrArg (fun q => (show ULift.{u + 1}
                      (Discrete (W.unop.left.obj ⟶ U.left.obj)) from ⟨⟨q⟩⟩))
                      (CategoryTheory.Category.comp_id _)) :
                    ((schemeStack U.left.obj).toSchPseudofunctor.map
                        W.unop.hom.hom.op.toLoc).toFunctor.obj
                        (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩) =
                      (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                        from ⟨⟨W.unop.hom.hom⟩⟩)).symm) ≫
                (Cat.Hom.toNatIso (b.naturality W.unop.hom.hom.op.toLoc)).hom.app
                  (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩ :
              ToBigFppfHom
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                  (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)
                (⟨⟨U, (b.app (.mk (op U.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, hb⟩ :
                  ToBigFppfObj B S hS 𝒳)) ≫
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _).symm ∧
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
          ((Over.iteratedSliceBackward U).obj W.unop).hom ψ ∧
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
          (𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left)
          (CategoryTheory.Functor.Fiber.fiberInclusion.map α.hom) ∧
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
          (𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left)
          (CategoryTheory.Functor.Fiber.fiberInclusion.map α.inv) :=
    fun W => key x₂ b hb (hc_deriv b hb) e₂ he₂ W
  choose α₁ ψ₁ hfac₁ hψeq₁ hψlift₁ hα₁h hα₁i using key₁
  choose α₂ ψ₂ hfac₂ hψeq₂ hψlift₂ hα₂h hα₂i using key₂
  have homIsoSpec := fun (W : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ)
      (m : (Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).obj W) =>
    isomSpace_hom_to_fiber_iso B S hS 𝒳 U x₁ x₂ a b W
      ((hc_deriv a ha) W.unop.left.obj W.unop.hom.hom)
      ((hc_deriv b hb) W.unop.left.obj W.unop.hom.hom) (α₁ W) (α₂ W) m

  let homIso : ∀ (W : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ)
      (m : (Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).obj W),
      (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
            from ⟨⟨W.unop.hom.hom⟩⟩) ≅
        (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
            from ⟨⟨W.unop.hom.hom⟩⟩) :=
    fun W m => Classical.choose (homIsoSpec W m)
  have homIso_spec : ∀ (W : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ)
      (m : (Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).obj W),
      CategoryTheory.Functor.Fiber.fiberInclusion.map ((α₁ W).inv ≫ m.val ≫ (α₂ W).hom) =
        (toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
          (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS
            (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
              (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                  from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
              (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            (⟨𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left,
              (homIso W m).hom ≫ (Cat.Hom.toNatIso
                (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.unop.left.obj)))).inv.app
                ((b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩))⟩ :
              ToBigFppfHom
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                  (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                  (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS
              (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ :
                ToBigFppfObj B S hS 𝒳)).symm) ∧
      CategoryTheory.Functor.Fiber.fiberInclusion.map
          ((α₂ W).inv ≫ (Classical.choose (@CategoryTheory.IsIso.out _ _ _ _ _
            (show IsIso m.val from m.property))) ≫ (α₁ W).hom) =
        (toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
          (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS
            (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
              (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                  from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
              (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            (⟨𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left,
              (homIso W m).inv ≫ (Cat.Hom.toNatIso
                (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.unop.left.obj)))).inv.app
                ((a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩))⟩ :
              ToBigFppfHom
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                  (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                  (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ :
                  ToBigFppfObj B S hS 𝒳)) ≫
            eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS
              (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ :
                ToBigFppfObj B S hS 𝒳)).symm) :=
    by
      intro W m
      simpa only [homIso] using Classical.choose_spec (homIsoSpec W m)
  have invPhiSpec : ∀ (W : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ)
      (i : (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
            from ⟨⟨W.unop.hom.hom⟩⟩) ≅
        (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
            from ⟨⟨W.unop.hom.hom⟩⟩)),
      ∃ (φ : (⟨toCatFiberedInGroupoidsObj B S hS
            (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
              (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                  from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
              (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳),
            toCatFiberedInGroupoids_p_obj B S hS _⟩ :
            (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
              ((Over.iteratedSliceBackward U).obj W.unop).left).val ⟶
          (⟨toCatFiberedInGroupoidsObj B S hS
            (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
              (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                  from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
              (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳),
            toCatFiberedInGroupoids_p_obj B S hS _⟩ :
            (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
              ((Over.iteratedSliceBackward U).obj W.unop).left).val)
        (ψ : (⟨toCatFiberedInGroupoidsObj B S hS
            (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
              (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                  from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
              (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳),
            toCatFiberedInGroupoids_p_obj B S hS _⟩ :
            (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
              ((Over.iteratedSliceBackward U).obj W.unop).left).val ⟶
          (⟨toCatFiberedInGroupoidsObj B S hS
            (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
              (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                  from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
              (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳),
            toCatFiberedInGroupoids_p_obj B S hS _⟩ :
            (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
              ((Over.iteratedSliceBackward U).obj W.unop).left).val),
        φ ≫ ψ = 𝟙 _ ∧ ψ ≫ φ = 𝟙 _ ∧
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
          (𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left) φ ∧
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
          (𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left) ψ ∧
        φ = (toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
          (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS
            (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
              (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                  from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
              (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            (⟨𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left,
              i.hom ≫ (Cat.Hom.toNatIso
                (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.unop.left.obj)))).inv.app
                ((b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩))⟩ :
              ToBigFppfHom
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                  (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                  (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ :
                  ToBigFppfObj B S hS 𝒳)) ≫
            eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS
              (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ :
                ToBigFppfObj B S hS 𝒳)).symm) ∧
        ψ = (toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
          (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS
            (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
              (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                  from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
              (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            (⟨𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left,
              i.inv ≫ (Cat.Hom.toNatIso
                (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.unop.left.obj)))).inv.app
                ((a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩))⟩ :
              ToBigFppfHom
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                  (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                  (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ :
                  ToBigFppfObj B S hS 𝒳)) ≫
            eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS
              (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ :
                ToBigFppfObj B S hS 𝒳)).symm) :=
    fun W i => (gt_fiberIso_iff B S hS 𝒳 ((Over.iteratedSliceBackward U).obj W.unop).left
      ((a.app (.mk (op W.unop.left.obj))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
          from ⟨⟨W.unop.hom.hom⟩⟩))
      ((b.app (.mk (op W.unop.left.obj))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
          from ⟨⟨W.unop.hom.hom⟩⟩))
      ((hc_deriv a ha) W.unop.left.obj W.unop.hom.hom)
      ((hc_deriv b hb) W.unop.left.obj W.unop.hom.hom)).1 i
  let homApp : ∀ (W : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ)
      (m : (Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).obj W),
      ((spaceRestriction B U.left.obj U.left.property R.isomSpace R.isomToBase).toFunctor).obj W :=
    fun W m => ⟨((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).invFun (homIso W m)).val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W _).mpr ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).invFun (homIso W m)).property⟩
  let invApp : ∀ (W : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ)
      (s : ((spaceRestriction B U.left.obj U.left.property R.isomSpace R.isomToBase).toFunctor).obj W),
      (Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).obj W := by
    intro W s
    let i := (equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun
      ⟨s.val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W s.val).mp s.property⟩
    let φ := Classical.choose (invPhiSpec W i)
    let ψ := Classical.choose (Classical.choose_spec (invPhiSpec W i))
    have hspec := Classical.choose_spec (Classical.choose_spec (invPhiSpec W i))
    haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
        (𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left) φ := hspec.2.2.1
    haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
        (𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left) ψ := hspec.2.2.2.1
    let φF := CategoryTheory.Functor.Fiber.homMk (toCatFiberedInGroupoids B S hS 𝒳).val.p
      ((Over.iteratedSliceBackward U).obj W.unop).left φ
    let ψF := CategoryTheory.Functor.Fiber.homMk (toCatFiberedInGroupoids B S hS 𝒳).val.p
      ((Over.iteratedSliceBackward U).obj W.unop).left ψ
    have hφψ : φF ≫ ψF = 𝟙 _ := by
      ext
      simp only [φF, ψF, CategoryTheory.Functor.Fiber.fiberInclusion_homMk,
        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
      exact hspec.1
    have hψφ : ψF ≫ φF = 𝟙 _ := by
      ext
      simp only [φF, ψF, CategoryTheory.Functor.Fiber.fiberInclusion_homMk,
        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
      exact hspec.2.1
    exact ⟨(α₁ W).hom ≫ φF ≫ (α₂ W).inv,
      ⟨⟨(α₂ W).hom ≫ ψF ≫ (α₁ W).inv, by
        calc ((α₁ W).hom ≫ φF ≫ (α₂ W).inv) ≫ ((α₂ W).hom ≫ ψF ≫ (α₁ W).inv)
            = (α₁ W).hom ≫ (φF ≫ ψF) ≫ (α₁ W).inv := by
              simp only [CategoryTheory.Category.assoc, Iso.inv_hom_id_assoc]
          _ = 𝟙 _ := by
              rw [hφψ]
              exact (congrArg ((α₁ W).hom ≫ ·) (CategoryTheory.Category.id_comp (α₁ W).inv)).trans (Iso.hom_inv_id (α₁ W)), by
        calc ((α₂ W).hom ≫ ψF ≫ (α₁ W).inv) ≫ ((α₁ W).hom ≫ φF ≫ (α₂ W).inv)
            = (α₂ W).hom ≫ (ψF ≫ φF) ≫ (α₂ W).inv := by
              simp only [CategoryTheory.Category.assoc, Iso.inv_hom_id_assoc]
          _ = 𝟙 _ := by
              rw [hψφ]
              exact (congrArg ((α₂ W).hom ≫ ·) (CategoryTheory.Category.id_comp (α₂ W).inv)).trans (Iso.hom_inv_id (α₂ W))⟩⟩⟩

  have hInvHom : ∀ (W : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ)
      (m : (Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).obj W),
      invApp W (homApp W m) = m := by
    intro W m
    have hkey : (equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨(homApp W m).val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W (homApp W m).val).mp (homApp W m).property⟩ = homIso W m :=
      (equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).apply_symm_apply (homIso W m)
    have hφspec := Classical.choose_spec (invPhiSpec W ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨(homApp W m).val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W (homApp W m).val).mp (homApp W m).property⟩))
    obtain ⟨_, _, _, hliftφ, hliftψ, hφeq, _⟩ := hφspec
    haveI := hliftφ
    haveI := hliftψ
    have hφeq2 : (Classical.choose (invPhiSpec W ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨(homApp W m).val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W (homApp W m).val).mp (homApp W m).property⟩))) =
        (toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
          (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS
            (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
              (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                  from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
              (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            (⟨𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left,
              (homIso W m).hom ≫ (Cat.Hom.toNatIso
                (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.unop.left.obj)))).inv.app
                ((b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩))⟩ :
              ToBigFppfHom
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                  (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                  (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS
              (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ :
                ToBigFppfObj B S hS 𝒳)).symm) := by
      rw [← hkey]
      exact hφeq
    have hval : (invApp W (homApp W m)).val =
        (α₁ W).hom ≫ CategoryTheory.Functor.Fiber.homMk _ _ (Classical.choose (invPhiSpec W ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨(homApp W m).val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W (homApp W m).val).mp (homApp W m).property⟩))) ≫ (α₂ W).inv := rfl
    apply Subtype.ext
    rw [hval]
    have hfib : CategoryTheory.Functor.Fiber.fiberInclusion.map
        (CategoryTheory.Functor.Fiber.homMk _ _ (Classical.choose (invPhiSpec W ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨(homApp W m).val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W (homApp W m).val).mp (homApp W m).property⟩)))) =
        CategoryTheory.Functor.Fiber.fiberInclusion.map ((α₁ W).inv ≫ m.val ≫ (α₂ W).hom) := by
      calc CategoryTheory.Functor.Fiber.fiberInclusion.map
            (CategoryTheory.Functor.Fiber.homMk _ _ (Classical.choose (invPhiSpec W ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨(homApp W m).val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W (homApp W m).val).mp (homApp W m).property⟩))))
          = _ := CategoryTheory.Functor.Fiber.fiberInclusion_homMk _ _ _
        _ = _ := hφeq2
        _ = CategoryTheory.Functor.Fiber.fiberInclusion.map ((α₁ W).inv ≫ m.val ≫ (α₂ W).hom) :=
            (homIso_spec W m).1.symm
    have hmorph : CategoryTheory.Functor.Fiber.homMk _ _ (Classical.choose (invPhiSpec W ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨(homApp W m).val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W (homApp W m).val).mp (homApp W m).property⟩))) =
        (α₁ W).inv ≫ m.val ≫ (α₂ W).hom :=
      CategoryTheory.Functor.Faithful.map_injective hfib
    calc (α₁ W).hom ≫ CategoryTheory.Functor.Fiber.homMk _ _ (Classical.choose (invPhiSpec W ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨(homApp W m).val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W (homApp W m).val).mp (homApp W m).property⟩))) ≫ (α₂ W).inv
        = (α₁ W).hom ≫ ((α₁ W).inv ≫ m.val ≫ (α₂ W).hom) ≫ (α₂ W).inv := by rw [hmorph]
      _ = m.val := by simp only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id,
          Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
          CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]

  have hHomInv : ∀ (W : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ)
      (s : ((spaceRestriction B U.left.obj U.left.property R.isomSpace R.isomToBase).toFunctor).obj W),
      homApp W (invApp W s) = s := by
    intro W s
    have hφspec := Classical.choose_spec (invPhiSpec W ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨s.val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W s.val).mp s.property⟩))
    obtain ⟨_, _, _, hliftφ, hliftψ, hφeq, _⟩ := hφspec
    haveI := hliftφ
    haveI := hliftψ
    have hval : (invApp W s).val =
        (α₁ W).hom ≫ CategoryTheory.Functor.Fiber.homMk _ _ (Classical.choose (invPhiSpec W ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨s.val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W s.val).mp s.property⟩))) ≫ (α₂ W).inv := rfl
    have hinner : (α₁ W).inv ≫ ((α₁ W).hom ≫ CategoryTheory.Functor.Fiber.homMk _ _ (Classical.choose (invPhiSpec W ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨s.val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W s.val).mp s.property⟩))) ≫ (α₂ W).inv) ≫ (α₂ W).hom =
        CategoryTheory.Functor.Fiber.homMk _ _ (Classical.choose (invPhiSpec W ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨s.val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W s.val).mp s.property⟩))) := by
      simp only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc,
        Iso.inv_hom_id_assoc, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
    have h2 : CategoryTheory.Functor.Fiber.fiberInclusion.map ((α₁ W).inv ≫ (invApp W s).val ≫ (α₂ W).hom) =
        (toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
          (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS
            (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
              (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                  from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
              (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            (⟨𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left,
              ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨s.val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W s.val).mp s.property⟩).hom ≫ (Cat.Hom.toNatIso
                (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.unop.left.obj)))).inv.app
                ((b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩))⟩ :
              ToBigFppfHom
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                  (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                  (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ :
                  ToBigFppfObj B S hS 𝒳)) ≫
            eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS
              (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ :
                ToBigFppfObj B S hS 𝒳)).symm) := by
      calc CategoryTheory.Functor.Fiber.fiberInclusion.map ((α₁ W).inv ≫ (invApp W s).val ≫ (α₂ W).hom)
          = CategoryTheory.Functor.Fiber.fiberInclusion.map ((α₁ W).inv ≫ ((α₁ W).hom ≫ CategoryTheory.Functor.Fiber.homMk _ _ (Classical.choose (invPhiSpec W ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨s.val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W s.val).mp s.property⟩))) ≫ (α₂ W).inv) ≫ (α₂ W).hom) := by rw [hval]
        _ = CategoryTheory.Functor.Fiber.fiberInclusion.map (CategoryTheory.Functor.Fiber.homMk _ _ (Classical.choose (invPhiSpec W ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨s.val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W s.val).mp s.property⟩)))) := by rw [hinner]
        _ = (Classical.choose (invPhiSpec W ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨s.val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W s.val).mp s.property⟩))) := CategoryTheory.Functor.Fiber.fiberInclusion_homMk _ _ _
        _ = (toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
          (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS
            (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
              (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                  from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
              (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            (⟨𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left,
              ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨s.val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W s.val).mp s.property⟩).hom ≫ (Cat.Hom.toNatIso
                (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.unop.left.obj)))).inv.app
                ((b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩))⟩ :
              ToBigFppfHom
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                  (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)
                (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                  (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                      from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                  (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ :
                  ToBigFppfObj B S hS 𝒳)) ≫
            eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS
              (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
                (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
                (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom⟩ :
                ToBigFppfObj B S hS 𝒳)).symm) := hφeq
    have hkey : homIso W (invApp W s) = (equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨s.val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W s.val).mp s.property⟩ := by
      apply fiberIso_unique (V := ((Over.iteratedSliceBackward U).obj W.unop).left) (hA := (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom) (hB := (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom)
      exact (homIso_spec W (invApp W s)).1.symm.trans h2
    apply Subtype.ext
    show ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).invFun (homIso W (invApp W s))).val = s.val
    rw [hkey]
    exact congrArg Subtype.val ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).left_inv ⟨s.val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W s.val).mp s.property⟩)

  have hNatHom : ∀ {W' W : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ} (f : W' ⟶ W)
      (m : (Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).obj W'),
      homApp W ((Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).map f m) = ((spaceRestriction B U.left.obj U.left.property R.isomSpace R.isomToBase).toFunctor).map f (homApp W' m) := by
    intro W' W f m
    set vlh0 : W.unop.left.obj ⟶ W'.unop.left.obj :=
      ((CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop).left).left.hom with hvlh0def
    have hvlhu : vlh0 ≫ W'.unop.hom.hom = W.unop.hom.hom :=
      congrArg (fun k => k.left.hom)
        (Over.w (CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop))
    obtain ⟨χ₁, vlh₁, χToBig₁, hbase₁, hvlh₁, hproof₁, hmapχ₁, hfiber₁, hliftχ₁⟩ :=
      exists_chi a (hc_deriv a ha) W W' f
    obtain ⟨χ₂, vlh₂, χToBig₂, hbase₂, hvlh₂, hproof₂, hmapχ₂, hfiber₂, hliftχ₂⟩ :=
      exists_chi b (hc_deriv b hb) W W' f
    have hvlh₁eq : vlh₁ = vlh0 := by rw [← hvlh₁, hbase₁]
    have hvlh₂eq : vlh₂ = vlh0 := by rw [← hvlh₂, hbase₂]
    have hmapval : ((Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).map f m).val =
        Stacks.CategoryTheory.Functor.morRestrict (toCatFiberedInGroupoids B S hS 𝒳).val.p x₁ x₂
          (CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop) m.val := rfl
    let transportAlong {T V : Scheme.{u}} (g : V ⟶ T) {q : T ⟶ U.left.obj}
        (j : (a.app (.mk (op T))).toFunctor.obj ⟨⟨q⟩⟩ ≅
          (b.app (.mk (op T))).toFunctor.obj ⟨⟨q⟩⟩) :=
      cast (mapObjIso_eq a b (g ≫ q) (g ≫ q))
        (transpIso (α := a) (β := b) g (cast (mapObjIso_eq a b q q).symm j))
    have hEqW : (equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨(homApp W ((Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).map f m)).val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W (homApp W ((Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).map f m)).val).mp (homApp W ((Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).map f m)).property⟩ =
        (equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨(((spaceRestriction B U.left.obj U.left.property R.isomSpace R.isomToBase).toFunctor).map f (homApp W' m)).val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W (((spaceRestriction B U.left.obj U.left.property R.isomSpace R.isomToBase).toFunctor).map f (homApp W' m)).val).mp (((spaceRestriction B U.left.obj U.left.property R.isomSpace R.isomToBase).toFunctor).map f (homApp W' m)).property⟩ := by
      have h1 : (equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨(homApp W ((Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).map f m)).val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W (homApp W ((Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).map f m)).val).mp (homApp W ((Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).map f m)).property⟩ =
          homIso W ((Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).map f m) := (equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).apply_symm_apply _
      have h2 : (equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).toFun ⟨(((spaceRestriction B U.left.obj U.left.property R.isomSpace R.isomToBase).toFunctor).map f (homApp W' m)).val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W (((spaceRestriction B U.left.obj U.left.property R.isomSpace R.isomToBase).toFunctor).map f (homApp W' m)).val).mp (((spaceRestriction B U.left.obj U.left.property R.isomSpace R.isomToBase).toFunctor).map f (homApp W' m)).property⟩ =
          cast (congrArg (fun q : W.unop.left.obj ⟶ U.left.obj =>
          (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj)) from ⟨⟨q⟩⟩) ≅
            (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj)) from ⟨⟨q⟩⟩)) hvlhu)
        (transportAlong vlh0 (q := W'.unop.hom.hom) (homIso W' m)) := by
        have hfr := fwdIso'_naturality R vlh0 W'.unop.hom.hom W.unop.hom.hom hvlhu.symm
          ⟨(homApp W' m).val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W' (homApp W' m).val).mp (homApp W' m).property⟩
        rw [show (equiv_transport_iso B S hS 𝒳 U a b R W'.unop.left.obj W'.unop.hom.hom).toFun ⟨(homApp W' m).val, (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase W' (homApp W' m).val).mp (homApp W' m).property⟩ = homIso W' m from
          (equiv_transport_iso B S hS 𝒳 U a b R W'.unop.left.obj W'.unop.hom.hom).apply_symm_apply _] at hfr
        exact hfr
      rw [h1, h2]
      apply fiberIso_unique (V := ((Over.iteratedSliceBackward U).obj W.unop).left)
        (hA := (hc_deriv a ha) W.unop.left.obj W.unop.hom.hom)
        (hB := (hc_deriv b hb) W.unop.left.obj W.unop.hom.hom)
      refine (homIso_spec W ((Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).map f m)).1.symm.trans ?_
      let p := (toCatFiberedInGroupoids B S hS 𝒳).val.p
      let g := (Over.iteratedSliceBackward U).map f.unop
      let F := toCatFiberedInGroupoidsToObj B S hS 𝒳
      let incl {V} := CategoryTheory.Functor.Fiber.fiberInclusion (p := p) (S := V)
      let r := Stacks.CategoryTheory.Functor.morRestrict p x₁ x₂ g m.val
      let i := cast (congrArg (fun q : W.unop.left.obj ⟶ U.left.obj =>
        (a.app (.mk (op W.unop.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj)) from ⟨⟨q⟩⟩) ≅
          (b.app (.mk (op W.unop.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj)) from ⟨⟨q⟩⟩))
        hvlhu) (transportAlong vlh0 (q := W'.unop.hom.hom) (homIso W' m))
      let H := 𝒳.X.toSchPseudofunctor
      let readArrow {A C : ToBigFppfObj B S hS 𝒳} (k : ToBigFppfHom A C) :
          (⟨A.base.left.obj, A.fiber⟩ : Pseudofunctor.CoGrothendieck H) ⟶
            ⟨C.base.left.obj, C.fiber⟩ :=
        ⟨k.base.left.hom, k.fiber⟩
      have ofGroth {A C : ToBigFppfObj B S hS 𝒳} {k l : ToBigFppfHom A C}
          (hb : k.base = l.base) (h : readArrow k = readArrow l) : k = l := by
        refine ToBigFppfHom.ext hb ?_
        exact Pseudofunctor.CoGrothendieck.Hom.congr h
      have readArrow_comp {A D C : ToBigFppfObj B S hS 𝒳} (k : A ⟶ D) (l : D ⟶ C) :
          readArrow (k ≫ l) = readArrow k ≫ readArrow l :=
        Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
          ((toBigFppfObj_comp_fiber B S hS k l).trans (Category.comp_id _).symm)
      have conjugate_comp {A A' D D' C C' : ToBigFppfObj B S hS 𝒳}
          (hA : A = A') (hD : D = D') (hC : C = C')
          (k : A' ⟶ D') (l : D' ⟶ C') :
          (eqToHom hA ≫ k ≫ eqToHom hD.symm) ≫ (eqToHom hD ≫ l ≫ eqToHom hC.symm) =
            eqToHom hA ≫ (k ≫ l) ≫ eqToHom hC.symm := by
        cases hD
        simp only [eqToHom_refl, Category.assoc, Category.id_comp, Category.comp_id]
      -- Use the functor on Grothendieck constructions to compose the transports of a point.
      let P := (schemeStack U.left.obj).toSchPseudofunctor
      let sectionAt {T : Scheme.{u}} (q : T ⟶ U.left.obj) : P.obj (.mk (op T)) :=
        (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨q⟩⟩)
      let atSite (Z : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ) :
          Pseudofunctor.CoGrothendieck P := ⟨Z.unop.left.obj, sectionAt Z.unop.hom.hom⟩
      let atId : Pseudofunctor.CoGrothendieck P :=
        ⟨U.left.obj, sectionAt (𝟙 U.left.obj)⟩
      have pointEq {T T' : Scheme.{u}} (v : T ⟶ T') (q : T' ⟶ U.left.obj)
          (q' : T ⟶ U.left.obj) (hv : v ≫ q = q') :
          (P.map v.op.toLoc).toFunctor.obj (sectionAt q) = sectionAt q' := by
        show ((Pseudofunctor.ofPresheaf (yoneda.obj U.left.obj)).map v.op.toLoc).toFunctor.obj
          (sectionAt q) = sectionAt q'
        rw [Pseudofunctor.ofPresheaf_map_obj]
        exact congrArg sectionAt hv
      let restrictPoint : atSite W ⟶ atSite W' :=
        ⟨vlh0, eqToHom (pointEq vlh0 _ _ hvlhu).symm⟩
      let toId (Z : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ) : atSite Z ⟶ atId :=
        ⟨Z.unop.hom.hom, eqToHom (pointEq Z.unop.hom.hom _ _ (Category.comp_id _)).symm⟩
      have hToId : restrictPoint ≫ toId W' = toId W := by
        refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hvlhu ?_
        exact (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
          (yoneda.obj U.left.obj) _ _).elim _ _
      let Eval (c : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X)
          (hc : ∀ (T : Scheme.{u}) (q : T ⟶ U.left.obj),
            𝒳.str ((c.app (.mk (op T))).toFunctor.obj (sectionAt q)) = q ≫ U.hom.hom)
          (Z : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ) : ToBigFppfObj B S hS 𝒳 :=
        ⟨⟨((Over.iteratedSliceBackward U).obj Z.unop).left,
          (c.app (.mk (op Z.unop.left.obj))).toFunctor.obj (sectionAt Z.unop.hom.hom)⟩,
          hc _ _⟩
      let EvalId (c : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X)
          (hc : 𝒳.str ((c.app (.mk (op U.left.obj))).toFunctor.obj (sectionAt (𝟙 _))) =
            U.hom.hom) : ToBigFppfObj B S hS 𝒳 :=
        ⟨⟨U, (c.app (.mk (op U.left.obj))).toFunctor.obj (sectionAt (𝟙 _))⟩, hc⟩
      let χBig (c : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X) (hc : _) :
          ToBigFppfHom (Eval c hc W) (Eval c hc W') :=
        ⟨g.left, ((Pseudofunctor.CoGrothendieck.map c).map restrictPoint).fiber⟩
      let ψBig (c : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X) (hcId : _) (hc : _)
          (Z : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ) :
          ToBigFppfHom (Eval c hc Z) (EvalId c hcId) :=
        ⟨((Over.iteratedSliceBackward U).obj Z.unop).hom,
          ((Pseudofunctor.CoGrothendieck.map c).map (toId Z)).fiber⟩
      have χψBig (c : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X) (hcId : _) (hc : _) :
          @Eq (ToBigFppfHom (Eval c hc W) (EvalId c hcId))
            (@CategoryTheory.CategoryStruct.comp (ToBigFppfObj B S hS 𝒳) inferInstance
              (Eval c hc W) (Eval c hc W') (EvalId c hcId) (χBig c hc) (ψBig c hcId hc W'))
            (ψBig c hcId hc W) := by
        apply ofGroth
        · exact Over.w g
        · rw [readArrow_comp]
          change (Pseudofunctor.CoGrothendieck.map c).map restrictPoint ≫
            (Pseudofunctor.CoGrothendieck.map c).map (toId W') =
              (Pseudofunctor.CoGrothendieck.map c).map (toId W)
          rw [← Functor.map_comp, hToId]
      have hχBig₁ : χToBig₁ = χBig a (hc_deriv a ha) := by
        refine ToBigFppfHom.ext hbase₁ ?_
        subst hvlh₁eq
        have e := congrArg (fun q : W.unop.left.obj ⟶ W'.unop.left.obj =>
          (H.map q.op.toLoc).toFunctor.obj (Eval a (hc_deriv a ha) W').fiber) hvlh₁
        change χToBig₁.fiber = (χBig a (hc_deriv a ha)).fiber ≫ eqToHom e.symm
        apply (cancel_mono (eqToHom e)).mp
        rw [hfiber₁, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        simp only [χBig, Pseudofunctor.CoGrothendieck.map_map_fiber, restrictPoint, atSite,
          Cat.Hom.toNatIso_hom, sectionAt]
      have hχBig₂ : χToBig₂ = χBig b (hc_deriv b hb) := by
        refine ToBigFppfHom.ext hbase₂ ?_
        subst hvlh₂eq
        have e := congrArg (fun q : W.unop.left.obj ⟶ W'.unop.left.obj =>
          (H.map q.op.toLoc).toFunctor.obj (Eval b (hc_deriv b hb) W').fiber) hvlh₂
        change χToBig₂.fiber = (χBig b (hc_deriv b hb)).fiber ≫ eqToHom e.symm
        apply (cancel_mono (eqToHom e)).mp
        rw [hfiber₂, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        simp only [χBig, Pseudofunctor.CoGrothendieck.map_map_fiber, restrictPoint, atSite,
          Cat.Hom.toNatIso_hom, sectionAt]
      have hψBig₁ (Z) : F.map (ψ₁ Z) =
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _) ≫ ψBig a ha (hc_deriv a ha) Z ≫
            eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _).symm := by
        rw [hψeq₁ Z]
        congr 1
      have hψBig₂ (Z) : F.map (ψ₂ Z) =
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _) ≫ ψBig b hb (hc_deriv b hb) Z ≫
            eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _).symm := by
        rw [hψeq₂ Z]
        congr 1
      let vertBig (Z : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ)
          (j : (Eval a (hc_deriv a ha) Z).fiber ≅ (Eval b (hc_deriv b hb) Z).fiber) :
          ToBigFppfHom (Eval a (hc_deriv a ha) Z) (Eval b (hc_deriv b hb) Z) :=
        ⟨𝟙 _, j.hom ≫ (Cat.Hom.toNatIso
          (H.mapId (.mk (op Z.unop.left.obj)))).inv.app _⟩
      let δ := F.preimage
        (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _) ≫
          vertBig W i ≫
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _).symm)
      have hliftδ : p.IsHomLift (𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left) δ := by
        obtain ⟨φ, ψ, _, _, hlift, _, hφ, _⟩ := invPhiSpec W i
        show p.IsHomLift _ δ
        rw [← show φ = δ from hφ]
        exact hlift
      have hcompat₁ : χ₁ ≫ ψ₁ W' ≫ e₁.inv = ψ₁ W ≫ e₁.inv := by
        rw [← Category.assoc]
        congr 1
        apply F.map_injective
        rw [Functor.map_comp, hmapχ₁, hψBig₁ W', hψBig₁ W,
          conjugate_comp _ _ (toCatFiberedInGroupoidsToObj_obj B S hS (EvalId a ha)), hχBig₁, χψBig]
      have hcompat₂ : χ₂ ≫ ψ₂ W' ≫ e₂.inv = ψ₂ W ≫ e₂.inv := by
        rw [← Category.assoc]
        congr 1
        apply F.map_injective
        rw [Functor.map_comp, hmapχ₂, hψBig₂ W', hψBig₂ W,
          conjugate_comp _ _ (toCatFiberedInGroupoidsToObj_obj B S hS (EvalId b hb)), hχBig₂, χψBig]
      have hχlift₁ : p.IsHomLift g.left χ₁ := hbase₁ ▸ hliftχ₁
      have hcoh₁ := morRestrict_coherence x₁ a ha (hc_deriv a ha) e₁ he₁ W W' f
        (α₁ W) (α₁ W') (ψ₁ W) (ψ₁ W') χ₁ (hfac₁ W) (hfac₁ W')
        (hψlift₁ W) (hψlift₁ W') (hα₁h W) (hα₁h W') hχlift₁ hcompat₁
      have hFibreSquare :
          i.hom ≫ (χBig b (hc_deriv b hb)).fiber =
            (χBig a (hc_deriv a ha)).fiber ≫
              (H.map vlh0.op.toLoc).toFunctor.map (homIso W' m).hom :=
        isomSpace_fibre_square 𝒳 a b vlh0 W'.unop.hom.hom W.unop.hom.hom hvlhu (homIso W' m)
      have hBigSquare :
          @Eq (ToBigFppfHom (Eval a (hc_deriv a ha) W) (Eval b (hc_deriv b hb) W'))
            (@CategoryTheory.CategoryStruct.comp (ToBigFppfObj B S hS 𝒳) inferInstance
              (Eval a (hc_deriv a ha) W) (Eval b (hc_deriv b hb) W) (Eval b (hc_deriv b hb) W')
              (vertBig W i) (χBig b (hc_deriv b hb)))
            (@CategoryTheory.CategoryStruct.comp (ToBigFppfObj B S hS 𝒳) inferInstance
              (Eval a (hc_deriv a ha) W) (Eval a (hc_deriv a ha) W') (Eval b (hc_deriv b hb) W')
              (χBig a (hc_deriv a ha)) (vertBig W' (homIso W' m))) := by
        apply ofGroth
        · exact (Category.id_comp g.left).trans (Category.comp_id g.left).symm
        · rw [readArrow_comp, readArrow_comp]
          change (Pseudofunctor.CoGrothendieck.ι H W.unop.left.obj).map i.hom ≫
              (Pseudofunctor.CoGrothendieck.map b).map restrictPoint =
            (Pseudofunctor.CoGrothendieck.map a).map restrictPoint ≫
              (Pseudofunctor.CoGrothendieck.ι H W'.unop.left.obj).map (homIso W' m).hom
          rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq,
            Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq]
          exact congrArg (fun k => (⟨vlh0, k⟩ :
            (⟨W.unop.left.obj, (Eval a (hc_deriv a ha) W).fiber⟩ : Pseudofunctor.CoGrothendieck H) ⟶
              ⟨W'.unop.left.obj, (Eval b (hc_deriv b hb) W').fiber⟩)) hFibreSquare
      have hsquare : δ ≫ χ₂ =
          χ₁ ≫ incl.map ((α₁ W').inv ≫ m.val ≫ (α₂ W').hom) := by
        have hVert := congrArg (fun k => F.map k) (homIso_spec W' m).1
        rw [Functor.map_preimage] at hVert
        change F.map (incl.map ((α₁ W').inv ≫ m.val ≫ (α₂ W').hom)) =
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _) ≫
            vertBig W' (homIso W' m) ≫ eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _).symm at hVert
        apply F.map_injective
        rw [Functor.map_comp, Functor.map_comp, hVert, hmapχ₁, hmapχ₂]
        simp only [δ, Functor.map_preimage, hχBig₁, hχBig₂]
        have hA := toCatFiberedInGroupoidsToObj_obj B S hS (Eval a (hc_deriv a ha) W)
        have hB := toCatFiberedInGroupoidsToObj_obj B S hS (Eval b (hc_deriv b hb) W)
        have hA' := toCatFiberedInGroupoidsToObj_obj B S hS (Eval a (hc_deriv a ha) W')
        have hB' := toCatFiberedInGroupoidsToObj_obj B S hS (Eval b (hc_deriv b hb) W')
        rw [conjugate_comp hA hB hB', conjugate_comp hA hA' hB', hBigSquare]
      change incl.map ((α₁ W).inv ≫ r ≫ (α₂ W).hom) = δ
      haveI := hliftδ
      let n := (α₁ W).hom ≫ CategoryTheory.Functor.Fiber.homMk _ _ δ ≫ (α₂ W).inv
      have hn : n = r := by
        apply Stacks.CategoryTheory.Functor.morRestrict_uniq
        have hW := hfac₂ W
        have hW' := hfac₂ W'
        change incl.map (α₂ W).hom ≫ (ψ₂ W ≫ e₂.inv) = _ at hW
        change incl.map (α₂ W').hom ≫ (ψ₂ W' ≫ e₂.inv) = _ at hW'
        have hi₂ : incl.map (α₂ W).inv ≫
            CategoryTheory.Functor.IsPreFibered.pullbackMap x₂.property
              ((Over.iteratedSliceBackward U).obj W.unop).hom = ψ₂ W ≫ e₂.inv := by
          rw [← hW, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
            CategoryTheory.Functor.map_id, Category.id_comp]
        rw [← hW']
        simp only [n, Functor.map_comp, CategoryTheory.Functor.Fiber.fiberInclusion_homMk,
          Category.assoc]
        change incl.map (α₁ W).hom ≫ δ ≫ incl.map (α₂ W).inv ≫
          CategoryTheory.Functor.IsPreFibered.pullbackMap x₂.property
            ((Over.iteratedSliceBackward U).obj W.unop).hom = _
        rw [hi₂, ← hcompat₂, ← Category.assoc δ, hsquare]
        simp only [Functor.map_comp, Category.assoc]
        rw [reassoc_of% hcoh₁]
        have hCancel : incl.map (α₁ W').hom ≫ incl.map (α₁ W').inv = 𝟙 _ := by
          rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
        rw [reassoc_of% hCancel]
      rw [← hn]
      have hCancel₁ : incl.map (α₁ W).inv ≫ incl.map (α₁ W).hom = 𝟙 _ := by
        rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      have hCancel₂ : incl.map (α₂ W).inv ≫ incl.map (α₂ W).hom = 𝟙 _ := by
        rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      have hinclδ : incl.map (CategoryTheory.Functor.Fiber.homMk p
          ((Over.iteratedSliceBackward U).obj W.unop).left δ) = δ :=
        CategoryTheory.Functor.Fiber.fiberInclusion_homMk _ _ _
      simp only [n, Functor.map_comp, Category.assoc, reassoc_of% hCancel₁, hCancel₂,
        Category.id_comp]
      exact (Category.comp_id _).trans hinclδ
    apply Subtype.ext
    exact congrArg (Subtype.val (p := fun s : R.isomSpace.obj (op W.unop.left.obj) => R.isomToBase.app (op W.unop.left.obj) s = W.unop.hom.hom)) ((equiv_transport_iso B S hS 𝒳 U a b R W.unop.left.obj W.unop.hom.hom).injective hEqW)
  refine ⟨{ hom := { app := fun W => TypeCat.ofHom (homApp W), naturality := ?_ },
            inv := { app := fun W => TypeCat.ofHom (invApp W), naturality := ?_ },
            hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · intro W' W f
    ext m
    show homApp W ((Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).map f m) = ((spaceRestriction B U.left.obj U.left.property R.isomSpace R.isomToBase).toFunctor).map f (homApp W' m)
    exact hNatHom f m
  · intro W' W f
    ext s
    show invApp W (((spaceRestriction B U.left.obj U.left.property R.isomSpace R.isomToBase).toFunctor).map f s) = (Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).map f (invApp W' s)
    apply Function.LeftInverse.injective (g := invApp W)
    · intro t
      exact hInvHom W t
    show homApp W (invApp W (((spaceRestriction B U.left.obj U.left.property R.isomSpace R.isomToBase).toFunctor).map f s)) = homApp W ((Stacks.AlgebraicGeometry.Stack.isomSpace B S hS (toCatFiberedInGroupoids B S hS 𝒳) U x₁ x₂).map f (invApp W' s))
    rw [hHomInv, hNatHom, hHomInv]
  · ext W m
    exact hInvHom W m
  · ext W s
    exact hHomInv W s

end HodgeAtoms.Stack.StacksBridge





