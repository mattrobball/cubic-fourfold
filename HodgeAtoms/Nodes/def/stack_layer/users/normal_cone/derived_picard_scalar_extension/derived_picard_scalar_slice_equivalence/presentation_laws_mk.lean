module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.presentation_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.scalar_cells

/-!
# Scalar presentation laws from their values at objects
-/

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}}

set_option quotPrecheck false in
local notation "pur" => (multiplicativeScalarRestrictionSection O.obj).toFunctor
set_option quotPrecheck false in
local notation "scal[" b ", " s "]" =>
  (show (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj b ⟶
      (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj b from
    (Grothendieck.ι (scalarMonoids O.obj) b).map
      (show SingleObj.star (O.obj.obj b) ⟶ SingleObj.star (O.obj.obj b) from s))

variable {d : Arrow (SheafOfModules.{w} O)}
    {H : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))}
    {h : H.Transition}
    {η : (H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
      (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d))
      (PicardStackDiagram.reindexTransition
        (multiplicativeScalarRestrictionSection O.obj).toFunctor h)
      (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj d))}
    {σ : ∀ (U : C) (s : O.obj.obj (op U)),
      (H.diagram.map ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
        (show (SingleObj.star (O.obj.obj (op U))) ⟶ SingleObj.star (O.obj.obj (op U)) from
          s)).toLoc).toFunctor ⋙ (η.toStrongTrans.app ⟨op U⟩).toFunctor ≅
        (η.toStrongTrans.app ⟨op U⟩).toFunctor ⋙ moduleScalar d.hom U s}

set_option quotPrecheck false in
local notation "gen[" U ", " s ", " x ", " W ", " p "]" =>
  sliceQuotientSectionMap (((σ U s)).inv.app x) W
    (moduleScalarGen (d).hom U s (((η).toStrongTrans.app ⟨op U⟩).toFunctor.obj x) W p)

/-- The laws of a scalar presentation, from their values at the objects of the fibres. -/
theorem scalarPresentationLaws_mk
    (h₁ : ∀ (U : C) (e : scal[op U, (1 : O.obj.obj (op U))] = 𝟙 _)
      (x : H.diagram.obj ⟨(pur).obj (op U)⟩) (W : Over U)
      (p : ((η.toStrongTrans.app ⟨op U⟩).toFunctor.obj x).torsor.sheaf.obj.obj (op W)),
      sliceQuotientSectionMap ((η.toStrongTrans.app ⟨op U⟩).toFunctor.map
        (eqToHom (congrArg (fun k : (pur).obj (op U) ⟶ (pur).obj (op U) =>
          (H.diagram.map k.toLoc).toFunctor.obj x) e) ≫
        (H.diagram.mapId ⟨(pur).obj (op U)⟩).hom.toNatTrans.app x)) W
        (gen[U, (1 : O.obj.obj (op U)), x, W, p]) = p)
    (h₂ : ∀ (U : C) (s t : O.obj.obj (op U))
      (e : scal[op U, s * t] = scal[op U, t] ≫ scal[op U, s])
      (x : H.diagram.obj ⟨(pur).obj (op U)⟩) (W : Over U)
      (p : ((η.toStrongTrans.app ⟨op U⟩).toFunctor.obj x).torsor.sheaf.obj.obj (op W)),
      sliceQuotientSectionMap ((η.toStrongTrans.app ⟨op U⟩).toFunctor.map
        (eqToHom (congrArg (fun k : (pur).obj (op U) ⟶ (pur).obj (op U) =>
          (H.diagram.map k.toLoc).toFunctor.obj x) e) ≫
        (H.diagram.mapComp (scal[op U, t]).toLoc (scal[op U, s]).toLoc).hom.toNatTrans.app x)) W
        (gen[U, s * t, x, W, p]) =
      gen[U, s, ((H.diagram.map (scal[op U, t]).toLoc).toFunctor.obj x), W, gen[U, t, x, W, p]])
    (h₃ : ∀ {U V : C} (f : V ⟶ U) (s : O.obj.obj (op U))
      (e : scal[op U, s] ≫ (pur).map f.op = (pur).map f.op ≫ scal[op V, O.obj.map f.op s])
      (x : H.diagram.obj ⟨(pur).obj (op U)⟩) (W : Over V)
      (p : ((η.toStrongTrans.app ⟨op U⟩).toFunctor.obj x).torsor.sheaf.obj.obj
        (op ((Over.map f).obj W))),
      sliceQuotientSectionMap ((η.toStrongTrans.app ⟨op V⟩).toFunctor.map
        ((H.diagram.mapComp (scal[op U, s]).toLoc ((pur).map f.op).toLoc).inv.toNatTrans.app x ≫
        eqToHom (congrArg (fun k : (pur).obj (op U) ⟶ (pur).obj (op V) =>
          (H.diagram.map k.toLoc).toFunctor.obj x) e) ≫
        (H.diagram.mapComp ((pur).map f.op).toLoc
          (scal[op V, O.obj.map f.op s]).toLoc).hom.toNatTrans.app x)) W
        (sliceQuotientSectionMap ((η.toStrongTrans.naturality f.op.toLoc).inv.toNatTrans.app
          ((H.diagram.map (scal[op U, s]).toLoc).toFunctor.obj x)) W
          (gen[U, s, x, ((Over.map f).obj W), p])) =
      gen[V, O.obj.map f.op s, ((H.diagram.map ((pur).map f.op).toLoc).toFunctor.obj x), W,
        sliceQuotientSectionMap
          ((η.toStrongTrans.naturality f.op.toLoc).inv.toNatTrans.app x) W p])
    (h₄ : ∀ (U : C) (s : O.obj.obj (op U)),
      letI := H.monoidal ⟨(pur).obj (op U)⟩
      letI : (H.diagram.map (scal[op U, s]).toLoc).toFunctor.Monoidal := h (scal[op U, s]).toLoc
      ∀ (x y : H.diagram.obj ⟨(pur).obj (op U)⟩) (W : Over U)
        (p : ((η.toStrongTrans.app ⟨op U⟩).toFunctor.obj x).torsor.sheaf.obj.obj (op W))
        (q : ((η.toStrongTrans.app ⟨op U⟩).toFunctor.obj y).torsor.sheaf.obj.obj (op W)),
        sliceQuotientSectionMap ((η.toStrongTrans.app ⟨op U⟩).toFunctor.map
          (Functor.LaxMonoidal.μ (H.diagram.map (scal[op U, s]).toLoc).toFunctor x y)) W
          (sliceQuotientSectionMap (@Functor.LaxMonoidal.μ _ _ _ _ _ _
              (η.toStrongTrans.app ⟨op U⟩).toFunctor
              (η.braided ⟨op U⟩).toMonoidal.toLaxMonoidal _ _) W
            (quotientPicardSection J ((SheafOfModules.toSheaf O).mapArrow.obj d).left
              ((SheafOfModules.toSheaf O).mapArrow.obj d).right
              ((SheafOfModules.toSheaf O).mapArrow.obj d).hom U _ _ W
              (gen[U, s, x, W, p]) (gen[U, s, y, W, q]))) =
        gen[U, s, (MonoidalCategoryStruct.tensorObj (C := H.diagram.obj ⟨(pur).obj (op U)⟩) x y), W,
          sliceQuotientSectionMap (@Functor.LaxMonoidal.μ _ _ _ _ _ _
              (η.toStrongTrans.app ⟨op U⟩).toFunctor
              (η.braided ⟨op U⟩).toMonoidal.toLaxMonoidal x y) W
            (quotientPicardSection J ((SheafOfModules.toSheaf O).mapArrow.obj d).left
              ((SheafOfModules.toSheaf O).mapArrow.obj d).right
              ((SheafOfModules.toSheaf O).mapArrow.obj d).hom U _ _ W p q)]) :
    ScalarPresentationLaws d H h η σ := by
  refine ⟨fun U => ⟨scalarHom_one O.obj (op U), fun x W p => ?_⟩,
    fun U s t => ⟨scalarHom_mul O.obj (op U) s t, fun x W p => ?_⟩,
    fun {U V} f s => ⟨scalarHom_pure O.obj f.op s, fun x W p => ?_⟩, h₄⟩
  · have h' := h₁ U (scalarHom_one O.obj (op U)) x W p
    simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
    exact h'
  · have h' := h₂ U s t (scalarHom_mul O.obj (op U) s t) x W p
    simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
    exact h'
  · have h' := h₃ f s (scalarHom_pure O.obj f.op s) x W p
    have he := eqToHom_app (congrArg (fun k : (pur).obj (op U) ⟶ (pur).obj (op V) =>
      (H.diagram.map k.toLoc).toFunctor) (scalarHom_pure O.obj f.op s)) x
    exact (congrArg (fun k => ((η.toStrongTrans.app ⟨op V⟩).toFunctor.map
      ((H.diagram.mapComp _ _).inv.toNatTrans.app x ≫ k ≫
        (H.diagram.mapComp _ _).hom.toNatTrans.app x)).toIso.hom.hom.hom.app (op W) _)
      he).trans h'

end HodgeAtoms.Stack
