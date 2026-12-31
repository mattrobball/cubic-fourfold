module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_zero_comparison
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api.pullback_id_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api.pullback_comp_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_restriction_laws_mul
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_restriction_laws_add
import TauCeti.CategoryTheory.Sites.CoversTop

@[expose] public noncomputable section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}} {M N : SheafOfModules.{w} O}

/-- Scalar comparisons with restriction that send each generator class `[p, 0]` to the
corresponding generator class respect the identity and composition comparisons of the quotient
stack pseudofunctor. -/
private theorem moduleScalar_restriction_laws_id_comp (δ : M ⟶ N)
    (ρ : ∀ {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U)),
      moduleScalar δ U s ⋙
          QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g ≅
        QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g ⋙
          moduleScalar δ V (O.obj.map g.op s))
    (hρ : ∀ {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U))
        (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
      ((ρ g s).hom.app x).toIso.hom.hom.hom.app (op W)
          (moduleScalarGen δ U s x ((Over.map g).obj W) p) =
        moduleScalarGen δ V (O.obj.map g.op s)
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj x) W p) :
    (∀ (c : C) (s : O.obj.obj (op c))
      (x : (abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).obj ⟨op c⟩),
    (ρ (𝟙 c) s).hom.app x ≫
        eqToHom (congrArg
          (fun a => (moduleScalar δ c a).obj
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) (𝟙 c)).obj x))
          (O.obj.map_id_apply (op c) s)) ≫
        (moduleScalar δ c s).map
          (((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapId ⟨op c⟩).hom.toNatTrans.app x) =
      ((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapId ⟨op c⟩).hom.toNatTrans.app
        ((moduleScalar δ c s).obj x)) ∧
    (∀ (c d e : C) (f : d ⟶ c) (g : e ⟶ d)
      (s : O.obj.obj (op c))
      (x : (abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).obj ⟨op c⟩),
    (ρ (g ≫ f) s).hom.app x ≫
        eqToHom (congrArg
          (fun a => (moduleScalar δ e a).obj
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) (g ≫ f)).obj x))
          (O.obj.map_comp_apply f.op g.op s)) ≫
        (moduleScalar δ e (O.obj.map g.op (O.obj.map f.op s))).map
          (((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapComp
            f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) =
      ((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapComp
          f.op.toLoc g.op.toLoc).hom.toNatTrans.app ((moduleScalar δ c s).obj x) ≫
        (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).map
          ((ρ f s).hom.app x) ≫
        (ρ g (O.obj.map f.op s)).hom.app
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x)) := by
  have hEq : ∀ {U : C} {s t : O.obj.obj (op U)} (hst : s = t)
      (y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (p : y.torsor.sheaf.obj.obj (op W)),
      ((eqToHom (congrArg (fun a => (moduleScalar δ U a).obj y) hst)).toIso.hom.hom.hom.app
          (op W) (moduleScalarGen δ U s y W p)) =
        moduleScalarGen δ U t y W p := by
    intro U s t hst y W p
    subst hst
    rfl
  have hPush : ∀ (U : C) (s : O.obj.obj (op U))
      (y z : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (F : y ⟶ z)
      (W : Over U) (p : y.torsor.sheaf.obj.obj (op W)),
      (((moduleScalar δ U s).map F).toIso.hom.hom.hom.app (op W)
          (moduleScalarGen δ U s y W p)) =
        moduleScalarGen δ U s z W (F.toIso.hom.hom.hom.app (op W) p) := by
    intro U s y z F W p
    have h := congrArg (fun η => η.hom.app (op W) p)
      (QuotientIso.pushforwardCarrierMap_toMap (_root_.SheafOfModules.sliceSMul M U s) F)
    simp at h
    show (QuotientIso.pushforwardCarrierMap (_root_.SheafOfModules.sliceSMul M U s) F).hom.hom.app (op W)
          ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            (_root_.SheafOfModules.sliceSMul M U s))).hom.app (op W) p) =
        (z.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (_root_.SheafOfModules.sliceSMul M U s))).hom.app (op W)
          (F.toIso.hom.hom.hom.app (op W) p)
    exact h
  have hPb : ∀ {U V : C} (g : V ⟶ U)
      {y z : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U} (u : y ⟶ z)
      (W : Over V)
      (q : ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj
        y).torsor.sheaf.obj.obj (op W)),
      (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).map
          u).toIso.hom.hom.hom.app (op W) q) =
        u.toIso.hom.hom.hom.app (op ((Over.map g).obj W)) q := by
    intro U V g y z u W q
    have h := congrArg (fun η => η.hom.app (op W) q)
      (QuotientObject.pullbackFunctor_map_hom J _ _ ((SheafOfModules.toSheaf O).map δ) g u)
    exact h
  have hIdEval : ∀ (c : C) (s : O.obj.obj (op c))
      (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) (W : Over c)
      (p : ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ)
        (𝟙 c)).obj x).torsor.sheaf.obj.obj (op W)),
      (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map δ) c).hom.app
          ((moduleScalar δ c s).obj x)).toIso.hom.hom.hom.app (op W)
          (moduleScalarGen δ c s x ((Over.map (𝟙 c)).obj W) p)) =
        moduleScalarGen δ c s x W
          (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map δ) c).hom.app
            x).toIso.hom.hom.hom.app (op W) p) := by
    intro c s x W p
    have hy := congrArg (fun η => η.hom.app (op W)
        (moduleScalarGen δ c s x ((Over.map (𝟙 c)).obj W) p))
      (QuotientObject.pullbackIdIso_hom_app_sheaf J _ _ ((SheafOfModules.toSheaf O).map δ) c
        ((moduleScalar δ c s).obj x))
    have hx := congrArg (fun η => η.hom.app (op W) p)
      (QuotientObject.pullbackIdIso_hom_app_sheaf J _ _ ((SheafOfModules.toSheaf O).map δ) c x)
    simp at hy hx
    rw [hy, hx]
    exact (NatTrans.naturality_apply
      (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over c)).map
        (_root_.SheafOfModules.sliceSMul M c s))).hom ((Over.mapId c).inv.app W).op p).symm
  have hCompEval : ∀ {c d e : C} (f : d ⟶ c) (g : e ⟶ d) (s : O.obj.obj (op c))
      (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) (W : Over e)
      (p : ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ)
        (g ≫ f)).obj x).torsor.sheaf.obj.obj (op W)),
      (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map δ) g f).hom.app
          ((moduleScalar δ c s).obj x)).toIso.hom.hom.hom.app (op W)
          (moduleScalarGen δ c s x ((Over.map (g ≫ f)).obj W) p)) =
        moduleScalarGen δ c s x ((Over.map f).obj ((Over.map g).obj W))
          (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map δ) g f).hom.app
            x).toIso.hom.hom.hom.app (op W) p) := by
    intro c d e f g s x W p
    have hy := congrArg (fun η => η.hom.app (op W)
        (moduleScalarGen δ c s x ((Over.map (g ≫ f)).obj W) p))
      (QuotientObject.pullbackCompIso_hom_app_sheaf J _ _ ((SheafOfModules.toSheaf O).map δ) g f
        ((moduleScalar δ c s).obj x))
    have hx := congrArg (fun η => η.hom.app (op W) p)
      (QuotientObject.pullbackCompIso_hom_app_sheaf J _ _ ((SheafOfModules.toSheaf O).map δ) g f x)
    simp at hy hx
    rw [hy, hx]
    exact (NatTrans.naturality_apply
      (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over c)).map
        (_root_.SheafOfModules.sliceSMul M c s))).hom ((Over.mapComp g f).inv.app W).op p).symm
  have hMapId : ∀ (c : C)
      (x : (abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).obj ⟨op c⟩),
      ((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapId ⟨op c⟩).hom.toNatTrans.app x =
        (QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map δ) c).hom.app x :=
    fun _ _ => rfl
  have hMapComp : ∀ {c d e : C} (f : d ⟶ c) (g : e ⟶ d)
      (x : (abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).obj ⟨op c⟩),
      ((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapComp
          f.op.toLoc g.op.toLoc).hom.toNatTrans.app x =
        (QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map δ) g f).hom.app x :=
    fun _ _ _ => rfl
  refine ⟨fun c s x => ?_, fun c d e f g s x => ?_⟩
  · apply QuotientIso.ext
    apply Iso.ext
    refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
      (I := {W : Over c // Nonempty
        (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) (𝟙 c)).obj
          x).torsor.sheaf.obj.obj (op W))})
      (Y := fun i => i.val)
      (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) (𝟙 c)).obj
        x).torsor.coversTop)
      (fun i => moduleScalarGen δ c s x ((Over.map (𝟙 c)).obj i.val)
        (Classical.choice i.property))
      ?_
    intro i
    show ((moduleScalar δ c s).map
        (((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapId
          ⟨op c⟩).hom.toNatTrans.app x)).toIso.hom.hom.hom.app (op i.val)
      ((eqToHom (congrArg
          (fun a => (moduleScalar δ c a).obj
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ)
              (𝟙 c)).obj x))
          (O.obj.map_id_apply (op c) s))).toIso.hom.hom.hom.app (op i.val)
        (((ρ (𝟙 c) s).hom.app x).toIso.hom.hom.hom.app (op i.val)
          (moduleScalarGen δ c s x ((Over.map (𝟙 c)).obj i.val)
            (Classical.choice i.property)))) =
      (((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapId
        ⟨op c⟩).hom.toNatTrans.app ((moduleScalar δ c s).obj x)).toIso.hom.hom.hom.app
        (op i.val)
        (moduleScalarGen δ c s x ((Over.map (𝟙 c)).obj i.val)
          (Classical.choice i.property))
    trans ((moduleScalar δ c s).map
        (((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapId
          ⟨op c⟩).hom.toNatTrans.app x)).toIso.hom.hom.hom.app (op i.val)
      (moduleScalarGen δ c s
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) (𝟙 c)).obj x)
        i.val (Classical.choice i.property))
    · exact congrArg (fun u => ((moduleScalar δ c s).map
          (((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapId
            ⟨op c⟩).hom.toNatTrans.app x)).toIso.hom.hom.hom.app (op i.val) u)
        ((congrArg (fun u => ((eqToHom (congrArg
            (fun a => (moduleScalar δ c a).obj
              ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ)
                (𝟙 c)).obj x))
            (O.obj.map_id_apply (op c) s))).toIso.hom.hom.hom.app (op i.val) u))
          (hρ (𝟙 c) s x i.val _)).trans
          (hEq (s := O.obj.map (𝟙 c).op s) (t := s) (O.obj.map_id_apply (op c) s) _ _ _))
    trans (moduleScalarGen δ c s x i.val
      ((((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapId
        ⟨op c⟩).hom.toNatTrans.app x).toIso.hom.hom.hom.app (op i.val)
        (Classical.choice i.property)))
    · exact hPush c s _ _ _ i.val _
    trans (moduleScalarGen δ c s x i.val
      (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map δ) c).hom.app
        x).toIso.hom.hom.hom.app (op i.val) (Classical.choice i.property)))
    · exact congrArg (fun F => moduleScalarGen δ c s x i.val
        (F.toIso.hom.hom.hom.app (op i.val) (Classical.choice i.property))) (hMapId c x)
    exact (hIdEval c s x i.val _).symm.trans
      (congrArg (fun F => F.toIso.hom.hom.hom.app (op i.val)
        (moduleScalarGen δ c s x ((Over.map (𝟙 c)).obj i.val) (Classical.choice i.property)))
        (hMapId c ((moduleScalar δ c s).obj x)).symm)

  · apply QuotientIso.ext
    apply Iso.ext
    refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
      (I := {W : Over e // Nonempty
        (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) (g ≫ f)).obj
          x).torsor.sheaf.obj.obj (op W))})
      (Y := fun i => i.val)
      (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) (g ≫ f)).obj
        x).torsor.coversTop)
      (fun i => moduleScalarGen δ c s x ((Over.map (g ≫ f)).obj i.val)
        (Classical.choice i.property))
      ?_
    intro i
    show ((moduleScalar δ e (O.obj.map g.op (O.obj.map f.op s))).map
        (((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapComp
          f.op.toLoc g.op.toLoc).hom.toNatTrans.app x)).toIso.hom.hom.hom.app (op i.val)
      ((eqToHom (congrArg
          (fun a => (moduleScalar δ e a).obj
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ)
              (g ≫ f)).obj x))
          (O.obj.map_comp_apply f.op g.op s))).toIso.hom.hom.hom.app (op i.val)
        (((ρ (g ≫ f) s).hom.app x).toIso.hom.hom.hom.app (op i.val)
          (moduleScalarGen δ c s x ((Over.map (g ≫ f)).obj i.val)
            (Classical.choice i.property)))) =
      ((ρ g (O.obj.map f.op s)).hom.app
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
            x)).toIso.hom.hom.hom.app (op i.val)
        (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).map
            ((ρ f s).hom.app x)).toIso.hom.hom.hom.app (op i.val)
          ((((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapComp
              f.op.toLoc g.op.toLoc).hom.toNatTrans.app
              ((moduleScalar δ c s).obj x)).toIso.hom.hom.hom.app (op i.val)
            (moduleScalarGen δ c s x ((Over.map (g ≫ f)).obj i.val)
              (Classical.choice i.property))))
    have hStep : ∀ q : ((moduleScalar δ c s).obj x).torsor.sheaf.obj.obj
        (op ((Over.map f).obj ((Over.map g).obj i.val))),
        ((ρ f s).hom.app x).toIso.hom.hom.hom.app (op ((Over.map g).obj i.val)) q =
          (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).map
            ((ρ f s).hom.app x)).toIso.hom.hom.hom.app (op i.val) q) := by
      intro q
      exact (hPb g ((ρ f s).hom.app x) i.val q).symm
    have hInner4 : (moduleScalarGen δ d (O.obj.map f.op s)
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x)
            ((Over.map g).obj i.val) (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map δ) g f).hom.app
                x).toIso.hom.hom.hom.app (op i.val) (Classical.choice i.property))) =
        (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).map
                    ((ρ f s).hom.app x)).toIso.hom.hom.hom.app (op i.val) (moduleScalarGen δ c s x ((Over.map f).obj ((Over.map g).obj i.val))
              (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map δ) g f).hom.app
                x).toIso.hom.hom.hom.app (op i.val) (Classical.choice i.property)))) := by
      exact (hρ f s x ((Over.map g).obj i.val) (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map δ) g f).hom.app
                x).toIso.hom.hom.hom.app (op i.val) (Classical.choice i.property))).symm.trans (hStep (moduleScalarGen δ c s x ((Over.map f).obj ((Over.map g).obj i.val))
              (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map δ) g f).hom.app
                x).toIso.hom.hom.hom.app (op i.val) (Classical.choice i.property))))
    have hInner5 : (moduleScalarGen δ c s x ((Over.map f).obj ((Over.map g).obj i.val))
              (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map δ) g f).hom.app
                x).toIso.hom.hom.hom.app (op i.val) (Classical.choice i.property))) =
        (((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapComp
                f.op.toLoc g.op.toLoc).hom.toNatTrans.app
                ((moduleScalar δ c s).obj x)).toIso.hom.hom.hom.app (op i.val) (moduleScalarGen δ c s x ((Over.map (g ≫ f)).obj i.val) (Classical.choice i.property)) := by
      exact (hCompEval f g s x i.val _).symm.trans
        (congrArg (fun F => F.toIso.hom.hom.hom.app (op i.val) (moduleScalarGen δ c s x ((Over.map (g ≫ f)).obj i.val) (Classical.choice i.property)))
          (hMapComp f g ((moduleScalar δ c s).obj x)).symm)
    have hρgstep : ((ρ g (O.obj.map f.op s)).hom.app
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
              x)).toIso.hom.hom.hom.app (op i.val) (moduleScalarGen δ d (O.obj.map f.op s)
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x)
            ((Over.map g).obj i.val) (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map δ) g f).hom.app
                x).toIso.hom.hom.hom.app (op i.val) (Classical.choice i.property))) = (moduleScalarGen δ e (O.obj.map g.op (O.obj.map f.op s))
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj
              ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x)) i.val (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map δ) g f).hom.app
                x).toIso.hom.hom.hom.app (op i.val) (Classical.choice i.property))) :=
      hρ g (O.obj.map f.op s)
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x) i.val
        (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map δ) g f).hom.app
                x).toIso.hom.hom.hom.app (op i.val) (Classical.choice i.property))
    have hInner3 : (moduleScalarGen δ e (O.obj.map g.op (O.obj.map f.op s))
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj
              ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x)) i.val (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map δ) g f).hom.app
                x).toIso.hom.hom.hom.app (op i.val) (Classical.choice i.property))) =
        ((ρ g (O.obj.map f.op s)).hom.app
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
              x)).toIso.hom.hom.hom.app (op i.val) ((((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).map
                    ((ρ f s).hom.app x)).toIso.hom.hom.hom.app (op i.val) (moduleScalarGen δ c s x ((Over.map f).obj ((Over.map g).obj i.val))
              (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map δ) g f).hom.app
                x).toIso.hom.hom.hom.app (op i.val) (Classical.choice i.property))))) := by
      exact hρgstep.symm.trans
        (congrArg (fun u : ((moduleScalar δ d (O.obj.map f.op s)).obj ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x)).torsor.sheaf.obj.obj (op ((Over.map g).obj i.val)) => ((ρ g (O.obj.map f.op s)).hom.app
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
              x)).toIso.hom.hom.hom.app (op i.val) u) hInner4)
    have hFinal : ((ρ g (O.obj.map f.op s)).hom.app
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
              x)).toIso.hom.hom.hom.app (op i.val) ((((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).map
                    ((ρ f s).hom.app x)).toIso.hom.hom.hom.app (op i.val) (moduleScalarGen δ c s x ((Over.map f).obj ((Over.map g).obj i.val))
              (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map δ) g f).hom.app
                x).toIso.hom.hom.hom.app (op i.val) (Classical.choice i.property))))) =
        ((ρ g (O.obj.map f.op s)).hom.app
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
              x)).toIso.hom.hom.hom.app (op i.val) ((((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).map
                    ((ρ f s).hom.app x)).toIso.hom.hom.hom.app (op i.val) ((((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapComp
                f.op.toLoc g.op.toLoc).hom.toNatTrans.app
                ((moduleScalar δ c s).obj x)).toIso.hom.hom.hom.app (op i.val) (moduleScalarGen δ c s x ((Over.map (g ≫ f)).obj i.val) (Classical.choice i.property))))) := by
      exact congrArg (fun u : ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj (((moduleScalar δ c s) ⋙ (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f)).obj x)).torsor.sheaf.obj.obj (op i.val) => ((ρ g (O.obj.map f.op s)).hom.app
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
              x)).toIso.hom.hom.hom.app (op i.val) ((((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).map
                    ((ρ f s).hom.app x)).toIso.hom.hom.hom.app (op i.val) u))) hInner5
    have hA : ((moduleScalar δ e (O.obj.map g.op (O.obj.map f.op s))).map
        (((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapComp
          f.op.toLoc g.op.toLoc).hom.toNatTrans.app x)).toIso.hom.hom.hom.app (op i.val)
      ((eqToHom (congrArg
          (fun a => (moduleScalar δ e a).obj
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ)
              (g ≫ f)).obj x))
          (O.obj.map_comp_apply f.op g.op s))).toIso.hom.hom.hom.app (op i.val)
        (((ρ (g ≫ f) s).hom.app x).toIso.hom.hom.hom.app (op i.val)
          (moduleScalarGen δ c s x ((Over.map (g ≫ f)).obj i.val)
            (Classical.choice i.property)))) =
        ((moduleScalar δ e (O.obj.map g.op (O.obj.map f.op s))).map
          (((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapComp
            f.op.toLoc g.op.toLoc).hom.toNatTrans.app x)).toIso.hom.hom.hom.app (op i.val)
        (moduleScalarGen δ e (O.obj.map g.op (O.obj.map f.op s))
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) (g ≫ f)).obj x)
          i.val (Classical.choice i.property)) := by
      exact congrArg (fun u => ((moduleScalar δ e (O.obj.map g.op (O.obj.map f.op s))).map
          (((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapComp
            f.op.toLoc g.op.toLoc).hom.toNatTrans.app x)).toIso.hom.hom.hom.app (op i.val) u)
        ((congrArg (fun u => ((eqToHom (congrArg
            (fun a => (moduleScalar δ e a).obj
              ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ)
                (g ≫ f)).obj x))
            (O.obj.map_comp_apply f.op g.op s))).toIso.hom.hom.hom.app (op i.val) u))
          (hρ (g ≫ f) s x i.val _)).trans
          (hEq (s := O.obj.map (g ≫ f).op s) (t := O.obj.map g.op (O.obj.map f.op s))
            (O.obj.map_comp_apply f.op g.op s) _ _ _))
    have hB : ((moduleScalar δ e (O.obj.map g.op (O.obj.map f.op s))).map
          (((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapComp
            f.op.toLoc g.op.toLoc).hom.toNatTrans.app x)).toIso.hom.hom.hom.app (op i.val)
        (moduleScalarGen δ e (O.obj.map g.op (O.obj.map f.op s))
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) (g ≫ f)).obj x)
          i.val (Classical.choice i.property)) =
        (moduleScalarGen δ e (O.obj.map g.op (O.obj.map f.op s))
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj
              ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x)) i.val
            (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map δ) g f).hom.app
              x).toIso.hom.hom.hom.app (op i.val) (Classical.choice i.property))) := by
      exact (hPush e (O.obj.map g.op (O.obj.map f.op s))
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) (g ≫ f)).obj x)
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x))
          (((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapComp
            f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) i.val (Classical.choice i.property)).trans
        (congrArg (fun F => moduleScalarGen δ e (O.obj.map g.op (O.obj.map f.op s))
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x)) i.val
          (F.toIso.hom.hom.hom.app (op i.val) (Classical.choice i.property))) (hMapComp f g x))
    exact ((hA.trans hB).trans hInner3).trans hFinal

/-- Scalar comparisons with restriction that send each generator class `[p, 0]` to the
corresponding generator class respect the unit comparison. -/
private theorem moduleScalar_restriction_laws_one (δ : M ⟶ N)
    (ρ : ∀ {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U)),
      moduleScalar δ U s ⋙
          QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g ≅
        QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g ⋙
          moduleScalar δ V (O.obj.map g.op s))
    (hρ : ∀ {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U))
        (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
      ((ρ g s).hom.app x).toIso.hom.hom.hom.app (op W)
          (moduleScalarGen δ U s x ((Over.map g).obj W) p) =
        moduleScalarGen δ V (O.obj.map g.op s)
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj x) W p) :
    ∀ (c d : C) (f : d ⟶ c)
      (x : (abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).obj ⟨op c⟩),
    (ρ f 1).hom.app x ≫
        eqToHom (congrArg
          (fun a => (moduleScalar δ d a).obj
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x))
          (map_one (O.obj.map f.op).hom)) ≫
        (moduleScalarOne δ d).hom.app
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x) =
      (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).map
        ((moduleScalarOne δ c).hom.app x) := by
  have hEq : ∀ {U : C} {s t : O.obj.obj (op U)} (hst : s = t)
      (y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (p : y.torsor.sheaf.obj.obj (op W)),
      ((eqToHom (congrArg (fun a => (moduleScalar δ U a).obj y) hst)).toIso.hom.hom.hom.app
          (op W) (moduleScalarGen δ U s y W p)) =
        moduleScalarGen δ U t y W p := by
    intro U s t hst y W p
    subst hst
    rfl
  have hPb : ∀ {U V : C} (g : V ⟶ U)
      {y z : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U} (u : y ⟶ z)
      (W : Over V)
      (q : ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj
        y).torsor.sheaf.obj.obj (op W)),
      (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).map
          u).toIso.hom.hom.hom.app (op W) q) =
        u.toIso.hom.hom.hom.app (op ((Over.map g).obj W)) q := by
    intro U V g y z u W q
    have h := congrArg (fun η => η.hom.app (op W) q)
      (QuotientObject.pullbackFunctor_map_hom J _ _ ((SheafOfModules.toSheaf O).map δ) g u)
    exact h
  intro c d f x
  apply QuotientIso.ext
  apply Iso.ext
  refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
    (I := {W : Over d // Nonempty
      (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
        x).torsor.sheaf.obj.obj (op W))})
    (Y := fun i => i.val)
    (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
      x).torsor.coversTop)
    (fun i => moduleScalarGen δ c 1 x ((Over.map f).obj i.val)
      (Classical.choice i.property))
    ?_
  intro i
  show ((moduleScalarOne δ d).hom.app
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
          x)).toIso.hom.hom.hom.app (op i.val)
      ((eqToHom (congrArg
          (fun a => (moduleScalar δ d a).obj
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x))
          (map_one (O.obj.map f.op).hom))).toIso.hom.hom.hom.app (op i.val)
        (((ρ f 1).hom.app x).toIso.hom.hom.hom.app (op i.val)
          (moduleScalarGen δ c 1 x ((Over.map f).obj i.val)
            (Classical.choice i.property)))) =
    (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).map
        ((moduleScalarOne δ c).hom.app x)).toIso.hom.hom.hom.app (op i.val)
      (moduleScalarGen δ c 1 x ((Over.map f).obj i.val)
        (Classical.choice i.property)))
  trans (((moduleScalarOne δ d).hom.app
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
          x)).toIso.hom.hom.hom.app (op i.val)
      (moduleScalarGen δ d 1
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x)
        i.val (Classical.choice i.property)))
  · exact congrArg (fun u => ((moduleScalarOne δ d).hom.app
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
            x)).toIso.hom.hom.hom.app (op i.val) u)
        ((congrArg (fun u => ((eqToHom (congrArg
            (fun a => (moduleScalar δ d a).obj
              ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x))
            (map_one (O.obj.map f.op).hom))).toIso.hom.hom.hom.app (op i.val) u))
          (hρ f 1 x i.val _)).trans
          (hEq (s := O.obj.map f.op (1 : O.obj.obj (op c)))
            (t := (1 : O.obj.obj (op d))) (map_one (O.obj.map f.op).hom) _ _ _))
  exact (moduleScalarOne_hom_gen δ d _ i.val _).trans
    ((moduleScalarOne_hom_gen δ c x ((Over.map f).obj i.val) _).symm.trans
      (hPb f ((moduleScalarOne δ c).hom.app x) i.val _).symm)

/-- Scalar comparisons with restriction that preserve the local classes are monoidal and
respect product, sum, unit, zero, identities and composition, when the monoidal structure on
restriction carries each contracted-product class to the corresponding restricted class. -/
@[blueprint "module_scalar_restriction_laws"]
theorem moduleScalar_restriction_laws (δ : M ⟶ N) :
    letI : ∀ c : C, MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) c
    letI : ∀ c : C, SymmetricCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map δ) c
    let pullback := fun {U V : C} (g : V ⟶ U) =>
      QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g
    ∀ (μ : ∀ (c : C) (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c)
        (W : Over c),
        x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
          (x ⊗ y).torsor.sheaf.obj.obj (op W))
      (e : ∀ c : C, QuotientObject.Trivialization J ((SheafOfModules.toSheaf O).obj M)
        ((SheafOfModules.toSheaf O).obj N) ((SheafOfModules.toSheaf O).map δ) c
        (𝟙_ (sliceQuotientObjects J ((SheafOfModules.toSheaf O).obj M)
          ((SheafOfModules.toSheaf O).obj N) ((SheafOfModules.toSheaf O).map δ) c)) 0)
      (hbal : ∀ (c : C) (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c)
        (W : Over c) (a : (((SheafOfModules.toSheaf O).obj M).over c).obj.obj (op W))
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        μ c x y W (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over c)
          (op W) (Multiplicative.ofAdd a) • p) q =
          abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over c)
            (op W) (Multiplicative.ofAdd a) • μ c x y W p q)
      (hunit : ∀ (c : C) (y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c)
        (W : Over c) (q : y.torsor.sheaf.obj.obj (op W)),
        (λ_ y).hom.toIso.hom.hom.hom.app (op W)
          (μ c _ y W ((e c).iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over c)
              (op W) (Multiplicative.ofAdd 0))) q) = q)
      (hμcan : μ = fun c => sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) c),
    ∀ (restrictionMonoidal : ∀ {U V : C} (g : V ⟶ U), (pullback g).Monoidal)
      (ρ : ∀ {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U)),
        moduleScalar δ U s ⋙ pullback g ≅ pullback g ⋙ moduleScalar δ V (O.obj.map g.op s)),
    letI := @restrictionMonoidal
    letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar δ c s).Braided := moduleScalarBraided δ
    (∀ {U V : C} (g : V ⟶ U)
        (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
        (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
      (Functor.LaxMonoidal.μ (pullback g) x y).toIso.hom.hom.hom.app (op W)
          (μ V ((pullback g).obj x) ((pullback g).obj y) W p q) =
        μ U x y ((Over.map g).obj W) p q) →
    (∀ {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U))
        (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
      ((ρ g s).hom.app x).toIso.hom.hom.hom.app (op W)
          (moduleScalarGen δ U s x ((Over.map g).obj W) p) =
        moduleScalarGen δ V (O.obj.map g.op s) ((pullback g).obj x) W p) →
    (∀ {c d : C} (f : d ⟶ c) (s : O.obj.obj (op c)),
      NatTrans.IsMonoidal (ρ f s).hom) ∧
    (∀ (c d : C) (f : d ⟶ c) (s t : O.obj.obj (op c))
      (x : (abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).obj ⟨op c⟩),
    (ρ f (s * t)).hom.app x ≫
        eqToHom (congrArg
          (fun a => (moduleScalar δ d a).obj ((pullback f).obj x))
          (map_mul (O.obj.map f.op).hom s t)) ≫
        (moduleScalarMul δ d (O.obj.map f.op s) (O.obj.map f.op t)).hom.app
          ((pullback f).obj x) =
      (pullback f).map ((moduleScalarMul δ c s t).hom.app x) ≫
        (ρ f s).hom.app ((moduleScalar δ c t).obj x) ≫
        (moduleScalar δ d (O.obj.map f.op s)).map ((ρ f t).hom.app x)) ∧
    (∀ (c d : C) (f : d ⟶ c) (s t : O.obj.obj (op c))
      (x : (abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).obj ⟨op c⟩),
    (ρ f (s + t)).hom.app x ≫
        eqToHom (congrArg
          (fun a => (moduleScalar δ d a).obj ((pullback f).obj x))
          (map_add (O.obj.map f.op).hom s t)) ≫
        (moduleScalarAdd δ d (O.obj.map f.op s) (O.obj.map f.op t)).hom.app
          ((pullback f).obj x) =
      (pullback f).map ((moduleScalarAdd δ c s t).hom.app x) ≫
        Functor.OplaxMonoidal.δ (pullback f)
          ((moduleScalar δ c s).obj x) ((moduleScalar δ c t).obj x) ≫
        ((ρ f s).hom.app x ⊗ₘ (ρ f t).hom.app x)) ∧
    (∀ (c d : C) (f : d ⟶ c) (x : (abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).obj ⟨op c⟩),
    (ρ f 1).hom.app x ≫
        eqToHom (congrArg
          (fun a => (moduleScalar δ d a).obj ((pullback f).obj x))
          (map_one (O.obj.map f.op).hom)) ≫
        (moduleScalarOne δ d).hom.app ((pullback f).obj x) =
      (pullback f).map ((moduleScalarOne δ c).hom.app x)) ∧
    (∀ (c d : C) (f : d ⟶ c) (x : (abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).obj ⟨op c⟩),
    (ρ f 0).hom.app x ≫
        eqToHom (congrArg
          (fun a => (moduleScalar δ d a).obj ((pullback f).obj x))
          (map_zero (O.obj.map f.op).hom)) ≫
        (moduleScalarZero δ d (μ d) (e d) (hbal d) (hunit d)).hom.app ((pullback f).obj x) =
      (pullback f).map ((moduleScalarZero δ c (μ c) (e c) (hbal c) (hunit c)).hom.app x) ≫
        Functor.OplaxMonoidal.η (pullback f)) ∧
    (∀ (c : C) (s : O.obj.obj (op c)) (x : (abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).obj ⟨op c⟩),
    (ρ (𝟙 c) s).hom.app x ≫
        eqToHom (congrArg
          (fun a => (moduleScalar δ c a).obj ((pullback (𝟙 c)).obj x))
          (O.obj.map_id_apply (op c) s)) ≫
        (moduleScalar δ c s).map (((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapId ⟨op c⟩).hom.toNatTrans.app x) =
      ((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapId ⟨op c⟩).hom.toNatTrans.app ((moduleScalar δ c s).obj x)) ∧
    (∀ (c d e : C) (f : d ⟶ c) (g : e ⟶ d)
      (s : O.obj.obj (op c)) (x : (abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).obj ⟨op c⟩),
    (ρ (g ≫ f) s).hom.app x ≫
        eqToHom (congrArg
          (fun a => (moduleScalar δ e a).obj ((pullback (g ≫ f)).obj x))
          (O.obj.map_comp_apply f.op g.op s)) ≫
        (moduleScalar δ e (O.obj.map g.op (O.obj.map f.op s))).map
          (((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) =
      ((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app ((moduleScalar δ c s).obj x) ≫
        (pullback g).map ((ρ f s).hom.app x) ≫
        (ρ g (O.obj.map f.op s)).hom.app
          ((pullback f).obj x)) := by
  letI : ∀ c : C, MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) c
  letI : ∀ c : C, SymmetricCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map δ) c
  refine fun μ e hbal hunit hμcan restrictionMonoidal ρ hμ hρ => ?_
  subst μ
  have hcanon : ∀ {U V : C} (g : V ⟶ U)
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
      (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
      (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J _ _
          ((SheafOfModules.toSheaf O).map δ) g) x y).toIso.hom.hom.hom.app (op W)
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) V
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj x)
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj y)
          W p q) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y
          ((Over.map g).obj W) p q := by
    intro U V g x y W p q
    exact hμ g x y W p q
  refine ⟨?_, (moduleScalar_restriction_laws_mul δ ρ hρ), ?_,
    (moduleScalar_restriction_laws_one δ ρ hρ), ?_,
    (moduleScalar_restriction_laws_id_comp δ ρ hρ).1,
    (moduleScalar_restriction_laws_id_comp δ ρ hρ).2⟩
  · -- monoidal law (1)
    intro c d f s
    letI : ∀ (U : C) (t : O.obj.obj (op U)), (moduleScalar δ U t).Braided :=
      moduleScalarBraided δ
    let dmap := (SheafOfModules.toSheaf O).map δ
    let F := QuotientObject.pullbackFunctor J _ _ dmap f
    let h := moduleScalar δ c s
    let h' := moduleScalar δ d (O.obj.map f.op s)
    -- pullback of the zero section of the unit trivialization is the zero section
    have hEpsF : ∀ (W : Over d),
        ((Functor.LaxMonoidal.ε F).toIso.hom.hom.hom.app (op W)
          ((e d).iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over d)
              (op W) (Multiplicative.ofAdd 0)))) =
        (e c).iso.hom.hom.hom.app (op ((Over.map f).obj W))
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over c)
            (op ((Over.map f).obj W)) (Multiplicative.ofAdd 0)) := by
      intro W
      let W₀ : Over c := (Over.map f).obj W
      let unitC := 𝟙_ (sliceQuotientObjects J _ _ dmap c)
      let unitD := 𝟙_ (sliceQuotientObjects J _ _ dmap d)
      let e0C : unitC.torsor.sheaf.obj.obj (op W₀) :=
        (e c).iso.hom.hom.hom.app (op W₀)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over c)
            (op W₀) (Multiplicative.ofAdd 0))
      let e0D : unitD.torsor.sheaf.obj.obj (op W) :=
        (e d).iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over d)
            (op W) (Multiplicative.ofAdd 0))
      have hlawsC := contractedProductSliceLaws J ((SheafOfModules.toSheaf O).obj M)
        ((SheafOfModules.toSheaf O).obj N) dmap c
      obtain ⟨⟨-, hbalCPC, -, -, -, -⟩, -, tensorMapC⟩ := hlawsC
      have hlawsD := contractedProductSliceLaws J ((SheafOfModules.toSheaf O).obj M)
        ((SheafOfModules.toSheaf O).obj N) dmap d
      obtain ⟨⟨-, -, -, -, -, -⟩, -, tensorMapD⟩ := hlawsD
      let s0 : (unitD ⊗ F.obj unitC).torsor.sheaf.obj.obj (op W) :=
        sliceContractedSection J _ _ dmap d unitD (F.obj unitC) W e0D e0C
      have hLU := Functor.LaxMonoidal.left_unitality (F := F) unitC
      have hLUapp := congrArg (fun φ => φ.toIso.hom.hom.hom.app (op W) s0) hLU
      have hleft : ((λ_ (F.obj unitC)).hom).toIso.hom.hom.hom.app (op W) s0 = e0C := by
        change (λ_ (F.obj unitC)).hom.toIso.hom.hom.hom.app (op W)
          (sliceContractedSection J _ _ dmap d (𝟙_ (sliceQuotientObjects J _ _ dmap d))
            (F.obj unitC) W e0D e0C) = e0C
        exact hunit d (F.obj unitC) W e0C
      let v : (F.obj unitC).torsor.sheaf.obj.obj (op W) :=
        (Functor.LaxMonoidal.ε F).toIso.hom.hom.hom.app (op W) e0D
      have hstep1 :
          (((Functor.LaxMonoidal.ε F) ▷ (F.obj unitC)).toIso.hom.hom.hom.app (op W) s0) =
            sliceContractedSection J _ _ dmap d (F.obj unitC) (F.obj unitC) W v e0C := by
        have h1 : ((Functor.LaxMonoidal.ε F) ▷ (F.obj unitC)) =
            ((Functor.LaxMonoidal.ε F) ⊗ₘ 𝟙 (F.obj unitC)) :=
          (tensorHom_id _ _).symm
        rw [h1]
        rw [tensorMapD (Functor.LaxMonoidal.ε F) (𝟙 (F.obj unitC)) W e0D e0C]
        rfl
      have hstep2 :
          ((Functor.LaxMonoidal.μ F unitC unitC).toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J _ _ dmap d (F.obj unitC) (F.obj unitC) W v e0C)) =
            sliceContractedSection J _ _ dmap c unitC unitC W₀ v e0C := by
        exact hcanon f unitC unitC W v e0C
      have hstep3 :
          (((F.map (λ_ unitC).hom).toIso.hom.hom.hom.app (op W))
            (sliceContractedSection J _ _ dmap c unitC unitC W₀ v e0C)) = v := by
        have hPbF : ∀ {y z : sliceQuotientObjects J _ _ dmap c} (u : y ⟶ z)
            (q : (F.obj y).torsor.sheaf.obj.obj (op W)),
            ((F.map u).toIso.hom.hom.hom.app (op W) q) =
              u.toIso.hom.hom.hom.app (op W₀) q := by
          intro y z u q
          have h := congrArg (fun η => η.hom.app (op W) q)
            (QuotientObject.pullbackFunctor_map_hom J _ _ dmap f u)
          exact h
        have hlam : (λ_ unitC).hom.toIso.hom.hom.hom.app (op W₀)
            (sliceContractedSection J _ _ dmap c unitC unitC W₀ v e0C) = v := by
          obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
            (((abelianSheafToGrpSheaf (J.over c)).obj
              (((SheafOfModules.toSheaf O).obj M).over c)).obj.obj (op W₀))
            e0C v
          obtain ⟨a, ha⟩ := (abelianSheafToGrpSheafObjEquiv
            (((SheafOfModules.toSheaf O).obj M).over c) (op W₀)).surjective g
          have hv : abelianSheafToGrpSheafObjEquiv
              (((SheafOfModules.toSheaf O).obj M).over c) (op W₀) a • e0C = v := by
            rw [ha]
            exact hg
          have hbalc :
              sliceContractedSection J _ _ dmap c unitC unitC W₀
                (abelianSheafToGrpSheafObjEquiv
                  (((SheafOfModules.toSheaf O).obj M).over c) (op W₀) a • e0C) e0C =
              abelianSheafToGrpSheafObjEquiv
                (((SheafOfModules.toSheaf O).obj M).over c) (op W₀) a •
                sliceContractedSection J _ _ dmap c unitC unitC W₀ e0C e0C := by
            simpa only [ofAdd_toAdd] using
              (hbalCPC unitC unitC W₀ (Multiplicative.toAdd a) e0C e0C).1
          have hmap := (λ_ unitC).hom.toIso.hom.map_smul (op W₀)
            (abelianSheafToGrpSheafObjEquiv
              (((SheafOfModules.toSheaf O).obj M).over c) (op W₀) a)
            (sliceContractedSection J _ _ dmap c unitC unitC W₀ e0C e0C)
          rw [← hv]
          rw [hbalc]
          rw [hmap]
          rw [hunit c unitC W₀ e0C]
        rw [hPbF (λ_ unitC).hom
          (sliceContractedSection J _ _ dmap c unitC unitC W₀ v e0C)]
        exact hlam
      have hright :
          ((((Functor.LaxMonoidal.ε F) ▷ (F.obj unitC)) ≫
            Functor.LaxMonoidal.μ F unitC unitC ≫ F.map (λ_ unitC).hom).toIso.hom.hom.hom.app
            (op W) s0) = v := by
        show ((F.map (λ_ unitC).hom).toIso.hom.hom.hom.app (op W))
            (((Functor.LaxMonoidal.μ F unitC unitC).toIso.hom.hom.hom.app (op W))
              ((((Functor.LaxMonoidal.ε F) ▷ (F.obj unitC)).toIso.hom.hom.hom.app (op W)) s0)) = v
        rw [hstep1, hstep2, hstep3]
      exact hright.symm.trans (hLUapp.symm.trans hleft)
    -- unit comparison of each scalar functor on the zero section
    have hEpsScalar : ∀ (U : C) (t : O.obj.obj (op U)) (W : Over U),
        ((Functor.LaxMonoidal.ε (moduleScalar δ U t)).toIso.hom.hom.hom.app (op W)
          ((e U).iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
              (op W) (Multiplicative.ofAdd 0)))) =
        moduleScalarGen δ U t
          (𝟙_ (sliceQuotientObjects J _ _ dmap U)) W
          ((e U).iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
              (op W) (Multiplicative.ofAdd 0))) := by
      intro U t W
      letI : (moduleScalar δ U t).Braided := moduleScalarBraided δ U t
      let U0 := 𝟙_ (sliceQuotientObjects J _ _ dmap U)
      let e0 := (e U).iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
          (op W) (Multiplicative.ofAdd 0))
      let Fh := moduleScalar δ U t
      let b := moduleScalarGen δ U t U0 W e0
      have hlaws := contractedProductSliceLaws J ((SheafOfModules.toSheaf O).obj M)
        ((SheafOfModules.toSheaf O).obj N) dmap U
      obtain ⟨⟨-, hbalCPU, -, -, -, -⟩, -, tensorMapU⟩ := hlaws
      have hη : (Functor.OplaxMonoidal.η Fh).toIso.hom.hom.hom.app (op W) b = e0 := by
        have hleft := Functor.OplaxMonoidal.left_unitality_hom Fh U0
        have hleftapp := congrArg (fun η => η.toIso.hom.hom.hom.app (op W)
          (moduleScalarGen δ U t (U0 ⊗ U0) W
            (sliceContractedSection J _ _ dmap U U0 U0 W e0 e0))) hleft
        have hδsrc := moduleScalarBraided_δ_gen δ U t U0 U0 W e0 e0
        have hηtensor : (Functor.OplaxMonoidal.η Fh ▷ Fh.obj U0).toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J _ _ dmap U (Fh.obj U0) (Fh.obj U0) W b b) =
            sliceContractedSection J _ _ dmap U U0 (Fh.obj U0) W
              ((Functor.OplaxMonoidal.η Fh).toIso.hom.hom.hom.app (op W) b) b := by
          have h1 : (Functor.OplaxMonoidal.η Fh ▷ Fh.obj U0) =
              ((Functor.OplaxMonoidal.η Fh) ⊗ₘ 𝟙 (Fh.obj U0)) :=
            (CategoryTheory.MonoidalCategory.tensorHom_id _ _).symm
          rw [h1]
          rw [tensorMapU (Functor.OplaxMonoidal.η Fh) (𝟙 (Fh.obj U0)) W b b]
          rfl
        have hRHSmap : (Fh.map ((λ_ U0).hom)).toIso.hom.hom.hom.app (op W)
            (moduleScalarGen δ U t (U0 ⊗ U0) W
              (sliceContractedSection J _ _ dmap U U0 U0 W e0 e0)) = b := by
          rw [moduleScalar_map_gen δ U t ((λ_ U0).hom) W
            (sliceContractedSection J _ _ dmap U U0 U0 W e0 e0)]
          have hlam : ((λ_ U0).hom).toIso.hom.hom.hom.app (op W)
              (sliceContractedSection J _ _ dmap U U0 U0 W e0 e0) = e0 :=
            hunit U U0 W e0
          rw [hlam]
        have happ : (λ_ (Fh.obj U0)).hom.toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J _ _ dmap U U0 (Fh.obj U0) W
              ((Functor.OplaxMonoidal.η Fh).toIso.hom.hom.hom.app (op W) b) b) = b := by
          rw [← hηtensor, ← hδsrc, ← hRHSmap]
          exact hleftapp
        let G := ((abelianSheafToGrpSheaf (J.over U)).obj
          (((SheafOfModules.toSheaf O).obj M).over U)).obj.obj (op W)
        let a := (Functor.OplaxMonoidal.η Fh).toIso.hom.hom.hom.app (op W) b
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G e0 a
        obtain ⟨α, hα⟩ := (abelianSheafToGrpSheafObjEquiv
          (((SheafOfModules.toSheaf O).obj M).over U) (op W)).surjective g
        have hμa : sliceContractedSection J _ _ dmap U U0 (Fh.obj U0) W a b =
            g • sliceContractedSection J _ _ dmap U U0 (Fh.obj U0) W e0 b := by
          rw [show a = g • e0 from hg.symm]
          rw [← hα]
          exact (hbalCPU U0 (Fh.obj U0) W (Multiplicative.toAdd α) e0 b).1
        have hlamab : (λ_ (Fh.obj U0)).hom.toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J _ _ dmap U U0 (Fh.obj U0) W a b) = g • b := by
          rw [hμa]
          rw [(λ_ (Fh.obj U0)).hom.toIso.hom.map_smul (op W) g
            (sliceContractedSection J _ _ dmap U U0 (Fh.obj U0) W e0 b)]
          rw [hunit U (Fh.obj U0) W b]
        have hgb : g • b = b := by
          rw [← hlamab]
          exact happ
        have hgb' : g • b = (1 : G) • b := by
          rw [hgb, one_smul]
        have hg1 : g = 1 := (Fh.obj U0).torsor.smul_left_injective b hgb'
        change a = e0
        rw [← hg, hg1, one_smul]
      have hcomp := Functor.Monoidal.η_ε (F := Fh)
      have hc := congrArg (fun φ => φ.toIso.hom.hom.hom.app (op W) b) hcomp
      change ((Functor.LaxMonoidal.ε Fh).toIso.hom.hom.hom.app (op W)
        ((Functor.OplaxMonoidal.η Fh).toIso.hom.hom.hom.app (op W) b)) = b at hc
      rw [hη] at hc
      exact hc
    refine ⟨?_, ?_⟩
    · -- unit law
      apply QuotientIso.ext
      apply Iso.ext
      refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
        (I := {W : Over d // Nonempty
          ((𝟙_ (sliceQuotientObjects J _ _ dmap d)).torsor.sheaf.obj.obj (op W))})
        (Y := fun i => i.val)
        ((𝟙_ (sliceQuotientObjects J _ _ dmap d)).torsor.coversTop)
        (fun i => (e d).iso.hom.hom.hom.app (op i.val)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over d)
            (op i.val) (Multiplicative.ofAdd 0)))
        ?_
      intro i
      let W := i.val
      let W₀ : Over c := (Over.map f).obj W
      let unitC := 𝟙_ (sliceQuotientObjects J _ _ dmap c)
      let unitD := 𝟙_ (sliceQuotientObjects J _ _ dmap d)
      let e0C : unitC.torsor.sheaf.obj.obj (op W₀) :=
        (e c).iso.hom.hom.hom.app (op W₀)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over c)
            (op W₀) (Multiplicative.ofAdd 0))
      let e0D : unitD.torsor.sheaf.obj.obj (op W) :=
        (e d).iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over d)
            (op W) (Multiplicative.ofAdd 0))
      rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε]
      show (((ρ f s).hom.app unitC).toIso.hom.hom.hom.app (op W))
          (((F.map (Functor.LaxMonoidal.ε h)).toIso.hom.hom.hom.app (op W))
            (((Functor.LaxMonoidal.ε F).toIso.hom.hom.hom.app (op W)) e0D)) =
        ((h'.map (Functor.LaxMonoidal.ε F)).toIso.hom.hom.hom.app (op W))
          (((Functor.LaxMonoidal.ε h').toIso.hom.hom.hom.app (op W)) e0D)
      have hF0 := hEpsF W
      have hh0 := hEpsScalar c s W₀
      have hh'0 := hEpsScalar d (O.obj.map f.op s) W
      have hPbF : ∀ {y z : sliceQuotientObjects J _ _ dmap c} (u : y ⟶ z)
          (q : (F.obj y).torsor.sheaf.obj.obj (op W)),
          ((F.map u).toIso.hom.hom.hom.app (op W) q) =
            u.toIso.hom.hom.hom.app (op W₀) q := by
        intro y z u q
        exact congrArg (fun η => η.hom.app (op W) q)
          (QuotientObject.pullbackFunctor_map_hom J _ _ dmap f u)
      rw [hF0]
      rw [hPbF (Functor.LaxMonoidal.ε h) e0C]
      rw [hh0]
      rw [hρ f s unitC W e0C]
      rw [hh'0]
      rw [moduleScalar_map_gen δ d (O.obj.map f.op s) (Functor.LaxMonoidal.ε F) W e0D]
      rw [hF0]
    · -- tensor law
      intro X Y
      rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
      have hμScalarGen : ∀ (U : C) (sc : O.obj.obj (op U))
          (x y : sliceQuotientObjects J _ _ dmap U) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          ((Functor.LaxMonoidal.μ (moduleScalar δ U sc) x y).toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J _ _ dmap U
              ((moduleScalar δ U sc).obj x) ((moduleScalar δ U sc).obj y) W
              (moduleScalarGen δ U sc x W p) (moduleScalarGen δ U sc y W q))) =
            moduleScalarGen δ U sc (x ⊗ y) W
              (sliceContractedSection J _ _ dmap U x y W p q) := by
        intro U sc x y W p q
        let x' := (moduleScalar δ U sc).obj x
        let y' := (moduleScalar δ U sc).obj y
        let a := moduleScalarGen δ U sc (x ⊗ y) W
          (sliceContractedSection J _ _ dmap U x y W p q)
        have hδ := moduleScalarBraided_δ_gen δ U sc x y W p q
        have hcomp := Functor.Monoidal.δ_μ (F := moduleScalar δ U sc) x y
        have happ := congrArg (fun φ => φ.toIso.hom.hom.hom.app (op W) a) hcomp
        change ((Functor.LaxMonoidal.μ (moduleScalar δ U sc) x y).toIso.hom.hom.hom.app (op W)
          ((Functor.OplaxMonoidal.δ (moduleScalar δ U sc) x y).toIso.hom.hom.hom.app (op W) a)) = a
          at happ
        rw [hδ] at happ
        exact happ
      let hX := h.obj X
      let hY := h.obj Y
      let FhX := F.obj hX
      let FhY := F.obj hY
      -- common refinement cover where X and Y have sections over the pullback of W
      have hcovX : (J.over d).CoversTop
          (fun W : {W : Over d // Nonempty
            (X.torsor.sheaf.obj.obj (op ((Over.map f).obj W)))} => W.val) :=
        CategoryTheory.GrothendieckTopology.CoversTop.of_isCocontinuous
          (Over.map f) X.torsor.sheaf.obj X.torsor.coversTop
      have hcovY : (J.over d).CoversTop
          (fun W : {W : Over d // Nonempty
            (Y.torsor.sheaf.obj.obj (op ((Over.map f).obj W)))} => W.val) :=
        CategoryTheory.GrothendieckTopology.CoversTop.of_isCocontinuous
          (Over.map f) Y.torsor.sheaf.obj Y.torsor.coversTop
      let cr := CategoryTheory.GrothendieckTopology.CoversTop.commonRefinement hcovX hcovY
      apply QuotientIso.ext
      apply Iso.ext
      refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
        (I := cr.I) (Y := cr.X) cr.coversTop
        (fun i =>
          let W := cr.X i
          let W₀ : Over c := (Over.map f).obj W
          let r := X.torsor.sheaf.obj.map ((Over.map f).map (cr.left i)).op
            (Classical.choice (cr.leftIndex i).property)
          let t := Y.torsor.sheaf.obj.map ((Over.map f).map (cr.right i)).op
            (Classical.choice (cr.rightIndex i).property)
          let p : (F.obj (h.obj X)).torsor.sheaf.obj.obj (op W) :=
            moduleScalarGen δ c s X W₀ r
          let q : (F.obj (h.obj Y)).torsor.sheaf.obj.obj (op W) :=
            moduleScalarGen δ c s Y W₀ t
          sliceContractedSection J _ _ dmap d (F.obj (h.obj X)) (F.obj (h.obj Y)) W p q)
        ?_
      intro i
      let W := cr.X i
      let W₀ : Over c := (Over.map f).obj W
      let r := X.torsor.sheaf.obj.map ((Over.map f).map (cr.left i)).op
        (Classical.choice (cr.leftIndex i).property)
      let t := Y.torsor.sheaf.obj.map ((Over.map f).map (cr.right i)).op
        (Classical.choice (cr.rightIndex i).property)
      let p : FhX.torsor.sheaf.obj.obj (op W) :=
        moduleScalarGen δ c s X W₀ r
      let q : FhY.torsor.sheaf.obj.obj (op W) :=
        moduleScalarGen δ c s Y W₀ t
      let sD : (FhX ⊗ FhY).torsor.sheaf.obj.obj (op W) :=
        sliceContractedSection J _ _ dmap d FhX FhY W p q
      have hlawsD := contractedProductSliceLaws J ((SheafOfModules.toSheaf O).obj M)
        ((SheafOfModules.toSheaf O).obj N) dmap d
      obtain ⟨⟨-, -, -, -, -, -⟩, -, tensorMapD⟩ := hlawsD
      have hPbF : ∀ {y z : sliceQuotientObjects J _ _ dmap c} (u : y ⟶ z)
          (Wv : Over d) (qv : (F.obj y).torsor.sheaf.obj.obj (op Wv)),
          ((F.map u).toIso.hom.hom.hom.app (op Wv) qv) =
            u.toIso.hom.hom.hom.app (op ((Over.map f).obj Wv)) qv := by
        intro y z u Wv qv
        exact congrArg (fun η => η.hom.app (op Wv) qv)
          (QuotientObject.pullbackFunctor_map_hom J _ _ dmap f u)
      show (((ρ f s).hom.app (X ⊗ Y)).toIso.hom.hom.hom.app (op W))
            (((F.map (Functor.LaxMonoidal.μ h X Y)).toIso.hom.hom.hom.app (op W))
              (((Functor.LaxMonoidal.μ F hX hY).toIso.hom.hom.hom.app (op W)) sD)) =
          ((h'.map (Functor.LaxMonoidal.μ F X Y)).toIso.hom.hom.hom.app (op W))
            (((Functor.LaxMonoidal.μ h' (F.obj X) (F.obj Y)).toIso.hom.hom.hom.app (op W))
              (((((ρ f s).hom.app X) ⊗ₘ ((ρ f s).hom.app Y)).toIso.hom.hom.hom.app (op W)) sD))
      have h1 : ((Functor.LaxMonoidal.μ F hX hY).toIso.hom.hom.hom.app (op W)) sD =
          sliceContractedSection J _ _ dmap c hX hY W₀ p q := by
        exact hcanon f hX hY W p q
      have h2 : ((F.map (Functor.LaxMonoidal.μ h X Y)).toIso.hom.hom.hom.app (op W))
            (sliceContractedSection J _ _ dmap c hX hY W₀ p q) =
          moduleScalarGen δ c s (X ⊗ Y) W₀
            (sliceContractedSection J _ _ dmap c X Y W₀ r t) := by
        rw [hPbF (Functor.LaxMonoidal.μ h X Y) W
          (sliceContractedSection J _ _ dmap c hX hY W₀ p q)]
        exact hμScalarGen c s X Y W₀ r t
      have h3 : ((ρ f s).hom.app (X ⊗ Y)).toIso.hom.hom.hom.app (op W)
            (moduleScalarGen δ c s (X ⊗ Y) W₀
              (sliceContractedSection J _ _ dmap c X Y W₀ r t)) =
          moduleScalarGen δ d (O.obj.map f.op s) (F.obj (X ⊗ Y)) W
            (sliceContractedSection J _ _ dmap c X Y W₀ r t) := by
        exact hρ f s (X ⊗ Y) W (sliceContractedSection J _ _ dmap c X Y W₀ r t)
      have h4 : (((((ρ f s).hom.app X) ⊗ₘ ((ρ f s).hom.app Y)).toIso.hom.hom.hom.app (op W)) sD) =
          sliceContractedSection J _ _ dmap d (h'.obj (F.obj X)) (h'.obj (F.obj Y)) W
            (((ρ f s).hom.app X).toIso.hom.hom.hom.app (op W) p)
            (((ρ f s).hom.app Y).toIso.hom.hom.hom.app (op W) q) := by
        exact tensorMapD ((ρ f s).hom.app X) ((ρ f s).hom.app Y) W p q
      have hρX : ((ρ f s).hom.app X).toIso.hom.hom.hom.app (op W) p =
          moduleScalarGen δ d (O.obj.map f.op s) (F.obj X) W r := by
        exact hρ f s X W r
      have hρY : ((ρ f s).hom.app Y).toIso.hom.hom.hom.app (op W) q =
          moduleScalarGen δ d (O.obj.map f.op s) (F.obj Y) W t := by
        exact hρ f s Y W t
      have h5 : ((Functor.LaxMonoidal.μ h' (F.obj X) (F.obj Y)).toIso.hom.hom.hom.app (op W))
            (sliceContractedSection J _ _ dmap d (h'.obj (F.obj X)) (h'.obj (F.obj Y)) W
              (((ρ f s).hom.app X).toIso.hom.hom.hom.app (op W) p)
              (((ρ f s).hom.app Y).toIso.hom.hom.hom.app (op W) q)) =
          moduleScalarGen δ d (O.obj.map f.op s) ((F.obj X) ⊗ (F.obj Y)) W
            (sliceContractedSection J _ _ dmap d (F.obj X) (F.obj Y) W r t) := by
        rw [hρX, hρY]
        exact hμScalarGen d (O.obj.map f.op s) (F.obj X) (F.obj Y) W r t
      have h6 : ((h'.map (Functor.LaxMonoidal.μ F X Y)).toIso.hom.hom.hom.app (op W))
            (moduleScalarGen δ d (O.obj.map f.op s) ((F.obj X) ⊗ (F.obj Y)) W
              (sliceContractedSection J _ _ dmap d (F.obj X) (F.obj Y) W r t)) =
          moduleScalarGen δ d (O.obj.map f.op s) (F.obj (X ⊗ Y)) W
            (((Functor.LaxMonoidal.μ F X Y).toIso.hom.hom.hom.app (op W))
              (sliceContractedSection J _ _ dmap d (F.obj X) (F.obj Y) W r t)) := by
        exact moduleScalar_map_gen δ d (O.obj.map f.op s) (Functor.LaxMonoidal.μ F X Y) W
          (sliceContractedSection J _ _ dmap d (F.obj X) (F.obj Y) W r t)
      rw [h1, h2, h3]
      rw [h4, h5, h6]
      rw [hcanon f X Y W r t]

  · exact moduleScalar_restriction_laws_add δ restrictionMonoidal ρ hcanon hρ
  · -- zero law
    have hEq : ∀ {U : C} {s t : O.obj.obj (op U)} (hst : s = t)
        (y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
        (p : y.torsor.sheaf.obj.obj (op W)),
        ((eqToHom (congrArg (fun a => (moduleScalar δ U a).obj y) hst)).toIso.hom.hom.hom.app
            (op W) (moduleScalarGen δ U s y W p)) =
          moduleScalarGen δ U t y W p := by
      intro U s t hst y W p
      subst hst
      rfl
    have hPb : ∀ {U V : C} (g : V ⟶ U)
        {y z : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U} (u : y ⟶ z)
        (W : Over V)
        (q : ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj
          y).torsor.sheaf.obj.obj (op W)),
        (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).map
            u).toIso.hom.hom.hom.app (op W) q) =
          u.toIso.hom.hom.hom.app (op ((Over.map g).obj W)) q := by
      intro U V g y z u W q
      have h := congrArg (fun η => η.hom.app (op W) q)
        (QuotientObject.pullbackFunctor_map_hom J _ _ ((SheafOfModules.toSheaf O).map δ) g u)
      exact h
    intro c d f x
    let dmap := (SheafOfModules.toSheaf O).map δ
    -- pullback of the zero section of the unit trivialization is the zero section
    have hEta_e0 : ∀ (W : Over d),
        (Functor.OplaxMonoidal.η (QuotientObject.pullbackFunctor J _ _ dmap f)).toIso.hom.hom.hom.app
            (op W)
            ((e c).iso.hom.hom.hom.app (op ((Over.map f).obj W))
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over c)
                (op ((Over.map f).obj W)) (Multiplicative.ofAdd 0))) =
          (e d).iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over d)
              (op W) (Multiplicative.ofAdd 0)) := by
      intro W
      let F := QuotientObject.pullbackFunctor J _ _ dmap f
      let W₀ : Over c := (Over.map f).obj W
      let unitC := 𝟙_ (sliceQuotientObjects J _ _ dmap c)
      let unitD := 𝟙_ (sliceQuotientObjects J _ _ dmap d)
      let e0C : unitC.torsor.sheaf.obj.obj (op W₀) :=
        (e c).iso.hom.hom.hom.app (op W₀)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over c)
            (op W₀) (Multiplicative.ofAdd 0))
      let e0D : unitD.torsor.sheaf.obj.obj (op W) :=
        (e d).iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over d)
            (op W) (Multiplicative.ofAdd 0))
      have hlawsC := contractedProductSliceLaws J ((SheafOfModules.toSheaf O).obj M)
        ((SheafOfModules.toSheaf O).obj N) dmap c
      obtain ⟨⟨-, hbalCPC, -, -, -, -⟩, -, tensorMapC⟩ := hlawsC
      have hlawsD := contractedProductSliceLaws J ((SheafOfModules.toSheaf O).obj M)
        ((SheafOfModules.toSheaf O).obj N) dmap d
      obtain ⟨⟨-, -, -, -, -, -⟩, -, tensorMapD⟩ := hlawsD
      have hε : ((Functor.LaxMonoidal.ε F).toIso.hom.hom.hom.app (op W) e0D) = e0C := by
        let s0 : (unitD ⊗ F.obj unitC).torsor.sheaf.obj.obj (op W) :=
          sliceContractedSection J _ _ dmap d unitD (F.obj unitC) W e0D e0C
        have hLU := Functor.LaxMonoidal.left_unitality (F := F) unitC
        have hLUapp := congrArg (fun φ => φ.toIso.hom.hom.hom.app (op W) s0) hLU
        have hleft : ((λ_ (F.obj unitC)).hom).toIso.hom.hom.hom.app (op W) s0 = e0C := by
          change (λ_ (F.obj unitC)).hom.toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J _ _ dmap d (𝟙_ (sliceQuotientObjects J _ _ dmap d))
              (F.obj unitC) W e0D e0C) = e0C
          exact hunit d (F.obj unitC) W e0C
        let v : (F.obj unitC).torsor.sheaf.obj.obj (op W) :=
          (Functor.LaxMonoidal.ε F).toIso.hom.hom.hom.app (op W) e0D
        have hstep1 :
            (((Functor.LaxMonoidal.ε F) ▷ (F.obj unitC)).toIso.hom.hom.hom.app (op W) s0) =
              sliceContractedSection J _ _ dmap d (F.obj unitC) (F.obj unitC) W v e0C := by
          have h1 : ((Functor.LaxMonoidal.ε F) ▷ (F.obj unitC)) =
              ((Functor.LaxMonoidal.ε F) ⊗ₘ 𝟙 (F.obj unitC)) :=
            (tensorHom_id _ _).symm
          rw [h1]
          rw [tensorMapD (Functor.LaxMonoidal.ε F) (𝟙 (F.obj unitC)) W e0D e0C]
          rfl
        have hstep2 :
            ((Functor.LaxMonoidal.μ F unitC unitC).toIso.hom.hom.hom.app (op W)
              (sliceContractedSection J _ _ dmap d (F.obj unitC) (F.obj unitC) W v e0C)) =
              sliceContractedSection J _ _ dmap c unitC unitC W₀ v e0C := by
          exact hcanon f unitC unitC W v e0C
        have hstep3 :
            (((F.map (λ_ unitC).hom).toIso.hom.hom.hom.app (op W))
              (sliceContractedSection J _ _ dmap c unitC unitC W₀ v e0C)) = v := by
          have hlam : (λ_ unitC).hom.toIso.hom.hom.hom.app (op W₀)
              (sliceContractedSection J _ _ dmap c unitC unitC W₀ v e0C) = v := by
            obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
              (((abelianSheafToGrpSheaf (J.over c)).obj
                (((SheafOfModules.toSheaf O).obj M).over c)).obj.obj (op W₀))
              e0C v
            obtain ⟨a, ha⟩ := (abelianSheafToGrpSheafObjEquiv
              (((SheafOfModules.toSheaf O).obj M).over c) (op W₀)).surjective g
            have hv : abelianSheafToGrpSheafObjEquiv
                (((SheafOfModules.toSheaf O).obj M).over c) (op W₀) a • e0C = v := by
              rw [ha]
              exact hg
            have hbalc :
                sliceContractedSection J _ _ dmap c unitC unitC W₀
                  (abelianSheafToGrpSheafObjEquiv
                    (((SheafOfModules.toSheaf O).obj M).over c) (op W₀) a • e0C) e0C =
                abelianSheafToGrpSheafObjEquiv
                  (((SheafOfModules.toSheaf O).obj M).over c) (op W₀) a •
                  sliceContractedSection J _ _ dmap c unitC unitC W₀ e0C e0C := by
              simpa only [ofAdd_toAdd] using
                (hbalCPC unitC unitC W₀ (Multiplicative.toAdd a) e0C e0C).1
            have hmap := (λ_ unitC).hom.toIso.hom.map_smul (op W₀)
              (abelianSheafToGrpSheafObjEquiv
                (((SheafOfModules.toSheaf O).obj M).over c) (op W₀) a)
              (sliceContractedSection J _ _ dmap c unitC unitC W₀ e0C e0C)
            rw [← hv]
            rw [hbalc]
            rw [hmap]
            rw [hunit c unitC W₀ e0C]
          rw [hPb f (λ_ unitC).hom W
            (sliceContractedSection J _ _ dmap c unitC unitC W₀ v e0C)]
          exact hlam
        have hright :
            ((((Functor.LaxMonoidal.ε F) ▷ (F.obj unitC)) ≫
              Functor.LaxMonoidal.μ F unitC unitC ≫ F.map (λ_ unitC).hom).toIso.hom.hom.hom.app
              (op W) s0) = v := by
          show ((F.map (λ_ unitC).hom).toIso.hom.hom.hom.app (op W))
              (((Functor.LaxMonoidal.μ F unitC unitC).toIso.hom.hom.hom.app (op W))
                ((((Functor.LaxMonoidal.ε F) ▷ (F.obj unitC)).toIso.hom.hom.hom.app (op W)) s0)) = v
          rw [hstep1, hstep2, hstep3]
        exact hright.symm.trans (hLUapp.symm.trans hleft)
      change (Functor.OplaxMonoidal.η F).toIso.hom.hom.hom.app (op W) e0C = e0D
      calc (Functor.OplaxMonoidal.η F).toIso.hom.hom.hom.app (op W) e0C
          = (Functor.OplaxMonoidal.η F).toIso.hom.hom.hom.app (op W)
              ((Functor.LaxMonoidal.ε F).toIso.hom.hom.hom.app (op W) e0D) := by rw [hε]
        _ = ((Functor.LaxMonoidal.ε F) ≫ Functor.OplaxMonoidal.η F).toIso.hom.hom.hom.app
              (op W) e0D := by rfl
        _ = e0D := by
          rw [Functor.Monoidal.ε_η (F := F)]
          rfl
    apply QuotientIso.ext
    apply Iso.ext
    refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
      (I := {W : Over d // Nonempty
        (((QuotientObject.pullbackFunctor J _ _ dmap f).obj x).torsor.sheaf.obj.obj (op W))})
      (Y := fun i => i.val)
      (((QuotientObject.pullbackFunctor J _ _ dmap f).obj x).torsor.coversTop)
      (fun i => moduleScalarGen δ c 0 x ((Over.map f).obj i.val)
        (Classical.choice i.property))
      ?_
    intro i
    let W := i.val
    let p := Classical.choice i.property
    let W₀ : Over c := (Over.map f).obj W
    let F := QuotientObject.pullbackFunctor J _ _ dmap f
    let canonC := sliceContractedSection J _ _ dmap c
    let canonD := sliceContractedSection J _ _ dmap d
    have hzC := moduleScalarZero_hom_gen δ c canonC (e c) (hbal c) (hunit c)
      x W₀ p
    have hzD := moduleScalarZero_hom_gen δ d canonD (e d) (hbal d) (hunit d)
      (F.obj x) W p
    have hρ0 := hρ f 0 x W p
    have hEq0 := hEq (s := O.obj.map f.op (0 : O.obj.obj (op c)))
      (t := (0 : O.obj.obj (op d))) (map_zero (O.obj.map f.op).hom) (F.obj x) W p
    show ((moduleScalarZero δ d canonD (e d) (hbal d) (hunit d)).hom.app
          (F.obj x)).toIso.hom.hom.hom.app (op W)
        (((eqToHom (congrArg (fun a => (moduleScalar δ d a).obj (F.obj x))
          (map_zero (O.obj.map f.op).hom))).toIso.hom.hom.hom.app (op W))
          (((ρ f 0).hom.app x).toIso.hom.hom.hom.app (op W)
            (moduleScalarGen δ c 0 x W₀ p))) =
      (Functor.OplaxMonoidal.η F).toIso.hom.hom.hom.app (op W)
        (((F.map ((moduleScalarZero δ c canonC (e c) (hbal c) (hunit c)).hom.app x)).toIso.hom.hom.hom.app
            (op W)) (moduleScalarGen δ c 0 x W₀ p))
    rw [hρ0, hEq0, hzD]
    rw [hPb f ((moduleScalarZero δ c canonC (e c) (hbal c) (hunit c)).hom.app x) W
      (moduleScalarGen δ c 0 x W₀ p)]
    rw [hzC, hEta_e0 W]

end HodgeAtoms.Stack
