module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSection

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}}

/-- A scalar presentation with a single system of additive comparisons.
The laws are evaluated on the canonical local generators of the pushforward torsors. -/
@[blueprint "coherent_scalar_picard_presentation"]
structure CoherentScalarPicardPresentation (d : Arrow (SheafOfModules.{w} O))
    (H : PicardStackDiagram (Grothendieck (scalarMonoids O.obj)))
    (h : H.Transition)
    (η : (H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
      (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d))
      (PicardStackDiagram.reindexTransition
        (multiplicativeScalarRestrictionSection O.obj).toFunctor h)
      (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj d))) : Prop where
  presentation : IsScalarPicardDiagram d H h η
  compatible :
    let k := (multiplicativeScalarRestrictionSection O.obj).toFunctor
    let a (U : C) (s : O.obj.obj (op U)) : k.obj (op U) ⟶ k.obj (op U) :=
      (Grothendieck.ι (scalarMonoids O.obj) (op U)).map
        (show (SingleObj.star (O.obj.obj (op U))) ⟶ SingleObj.star (O.obj.obj (op U)) from s)
    let A (U : C) (s : O.obj.obj (op U)) := (H.diagram.map (a U s).toLoc).toFunctor
    let φ (U : C) := (η.toStrongTrans.app ⟨op U⟩).toFunctor
    ∃ σ : ∀ U s, A U s ⋙ φ U ≅ φ U ⋙ moduleScalar d.hom U s,
      let gen (U : C) (s : O.obj.obj (op U)) (x : H.diagram.obj ⟨k.obj (op U)⟩)
          (W : Over U) (p : ((φ U).obj x).torsor.sheaf.obj.obj (op W)) :=
        ((σ U s).inv.app x).toIso.hom.hom.hom.app (op W)
          (moduleScalarGen d.hom U s ((φ U).obj x) W p)
      (∀ U, ∃ e : a U 1 = 𝟙 _,
        let c : A U 1 ≅ 𝟭 _ :=
          eqToIso (congrArg (fun (z : k.obj (op U) ⟶ k.obj (op U)) =>
            (H.diagram.map z.toLoc).toFunctor) e) ≪≫
          Cat.Hom.toNatIso (H.diagram.mapId ⟨k.obj (op U)⟩)
        ∀ x W p, ((φ U).map (c.hom.app x)).toIso.hom.hom.hom.app (op W) (gen U 1 x W p) = p) ∧
      (∀ (U : C) (s t : O.obj.obj (op U)), ∃ e : a U (s * t) = a U t ≫ a U s,
        let c : A U (s * t) ≅ A U t ⋙ A U s :=
          eqToIso (congrArg (fun (z : k.obj (op U) ⟶ k.obj (op U)) =>
            (H.diagram.map z.toLoc).toFunctor) e) ≪≫
          Cat.Hom.toNatIso (H.diagram.mapComp (a U t).toLoc (a U s).toLoc)
        ∀ x W p, ((φ U).map (c.hom.app x)).toIso.hom.hom.hom.app (op W) (gen U (s*t) x W p) =
          gen U s ((A U t).obj x) W (gen U t x W p)) ∧
      (∀ {U V : C} (f : V ⟶ U) (s : O.obj.obj (op U)),
        let r := k.map f.op
        let t := O.obj.map f.op s
        let R := (H.diagram.map r.toLoc).toFunctor
        let res := (η.toStrongTrans.naturality f.op.toLoc).inv.toNatTrans
        ∃ e : a U s ≫ r = r ≫ a V t,
          let c : A U s ⋙ R ≅ R ⋙ A V t := (Cat.Hom.toNatIso (H.diagram.mapComp (a U s).toLoc r.toLoc)).symm ≪≫
            eqToIso (congrArg (fun (z : k.obj (op U) ⟶ k.obj (op V)) =>
              (H.diagram.map z.toLoc).toFunctor) e) ≪≫
            Cat.Hom.toNatIso (H.diagram.mapComp r.toLoc (a V t).toLoc)
          ∀ (x : H.diagram.obj ⟨k.obj (op U)⟩) (W : Over V)
            (p : ((φ U).obj x).torsor.sheaf.obj.obj (op ((Over.map f).obj W))),
            ((φ V).map (c.hom.app x)).toIso.hom.hom.hom.app (op W)
              ((res.app ((A U s).obj x)).toIso.hom.hom.hom.app (op W)
                (gen U s x ((Over.map f).obj W) p)) =
            gen V t (R.obj x) W ((res.app x).toIso.hom.hom.hom.app (op W) p)) ∧
      ∀ (U : C) (s : O.obj.obj (op U)),
        let d' := (SheafOfModules.toSheaf O).mapArrow.obj d
        letI := H.monoidal ⟨k.obj (op U)⟩
        letI : (A U s).Monoidal := h (a U s).toLoc
        let add (x y : H.diagram.obj ⟨k.obj (op U)⟩) (W : Over U)
            (p : ((φ U).obj x).torsor.sheaf.obj.obj (op W))
            (q : ((φ U).obj y).torsor.sheaf.obj.obj (op W)) :=
          (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (φ U)
            (η.braided ⟨op U⟩).toMonoidal.toLaxMonoidal x y).toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J d'.left d'.right d'.hom U
              ((φ U).obj x) ((φ U).obj y) W p q)
        ∀ x y W p q,
          ((φ U).map (Functor.LaxMonoidal.μ (A U s) x y)).toIso.hom.hom.hom.app (op W)
            (add ((A U s).obj x) ((A U s).obj y) W (gen U s x W p) (gen U s y W q)) =
          gen U s (x ⊗ y) W (add x y W p q)

end HodgeAtoms.Stack
