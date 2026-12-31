module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_zero_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}} {M N : SheafOfModules.{w} O}

/-- Restriction of the product comparison for scalar pushforwards. -/
@[blueprint "module_scalar_restriction_laws_mul"]
theorem moduleScalar_restriction_laws_mul (δ : M ⟶ N)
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
    ∀ (c d : C) (f : d ⟶ c) (s t : O.obj.obj (op c))
      (x : (abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map δ)).obj ⟨op c⟩),
    (ρ f (s * t)).hom.app x ≫
        eqToHom (congrArg
          (fun a => (moduleScalar δ d a).obj
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x))
          (map_mul (O.obj.map f.op).hom s t)) ≫
        (moduleScalarMul δ d (O.obj.map f.op s) (O.obj.map f.op t)).hom.app
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x) =
      (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).map
          ((moduleScalarMul δ c s t).hom.app x) ≫
        (ρ f s).hom.app ((moduleScalar δ c t).obj x) ≫
        (moduleScalar δ d (O.obj.map f.op s)).map ((ρ f t).hom.app x) := by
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
  intro c d f s t x
  apply QuotientIso.ext
  apply Iso.ext
  refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
    (I := {W : Over d // Nonempty
      (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
        x).torsor.sheaf.obj.obj (op W))})
    (Y := fun i => i.val)
    (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
      x).torsor.coversTop)
    (fun i => moduleScalarGen δ c (s * t) x ((Over.map f).obj i.val)
      (Classical.choice i.property))
    ?_
  intro i
  show ((moduleScalarMul δ d (O.obj.map f.op s) (O.obj.map f.op t)).hom.app
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
          x)).toIso.hom.hom.hom.app (op i.val)
      ((eqToHom (congrArg
          (fun a => (moduleScalar δ d a).obj
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x))
          (map_mul (O.obj.map f.op).hom s t))).toIso.hom.hom.hom.app (op i.val)
        (((ρ f (s * t)).hom.app x).toIso.hom.hom.hom.app (op i.val)
          (moduleScalarGen δ c (s * t) x ((Over.map f).obj i.val)
            (Classical.choice i.property)))) =
    ((moduleScalar δ d (O.obj.map f.op s)).map ((ρ f t).hom.app x)).toIso.hom.hom.hom.app
        (op i.val)
      (((ρ f s).hom.app ((moduleScalar δ c t).obj x)).toIso.hom.hom.hom.app (op i.val)
        ((((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).map
            ((moduleScalarMul δ c s t).hom.app x)).toIso.hom.hom.hom.app (op i.val)
          (moduleScalarGen δ c (s * t) x ((Over.map f).obj i.val)
            (Classical.choice i.property)))))
  trans ((moduleScalarMul δ d (O.obj.map f.op s) (O.obj.map f.op t)).hom.app
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
          x)).toIso.hom.hom.hom.app (op i.val)
      (moduleScalarGen δ d (O.obj.map f.op s * O.obj.map f.op t)
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x)
        i.val (Classical.choice i.property))
  · exact congrArg (fun u => ((moduleScalarMul δ d (O.obj.map f.op s)
          (O.obj.map f.op t)).hom.app
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
            x)).toIso.hom.hom.hom.app (op i.val) u)
      ((congrArg (fun u => ((eqToHom (congrArg
            (fun a => (moduleScalar δ d a).obj
              ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x))
            (map_mul (O.obj.map f.op).hom s t))).toIso.hom.hom.hom.app (op i.val) u))
        (hρ f (s * t) x i.val _)).trans
        (hEq (s := O.obj.map f.op (s * t)) (t := O.obj.map f.op s * O.obj.map f.op t)
          (map_mul (O.obj.map f.op).hom s t) _ _ _))
  trans (moduleScalarGen δ d (O.obj.map f.op s)
      ((moduleScalar δ d (O.obj.map f.op t)).obj
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x))
      i.val
      (moduleScalarGen δ d (O.obj.map f.op t)
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x)
        i.val (Classical.choice i.property)))
  · exact moduleScalarMul_hom_gen δ d _ _ _ i.val _
  trans (moduleScalarGen δ d (O.obj.map f.op s)
      ((moduleScalar δ d (O.obj.map f.op t)).obj
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x))
      i.val
      (((ρ f t).hom.app x).toIso.hom.hom.hom.app (op i.val)
        (moduleScalarGen δ c t x ((Over.map f).obj i.val)
          (Classical.choice i.property))))
  · exact congrArg (fun u => moduleScalarGen δ d (O.obj.map f.op s)
        ((moduleScalar δ d (O.obj.map f.op t)).obj
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x))
        i.val u)
      (hρ f t x i.val _).symm
  trans (((moduleScalar δ d (O.obj.map f.op s)).map
        ((ρ f t).hom.app x)).toIso.hom.hom.hom.app (op i.val)
      (moduleScalarGen δ d (O.obj.map f.op s)
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
          ((moduleScalar δ c t).obj x)) i.val
        (moduleScalarGen δ c t x ((Over.map f).obj i.val)
          (Classical.choice i.property))))
  · exact (hPush d (O.obj.map f.op s) _ _ ((ρ f t).hom.app x) i.val _).symm
  trans (((moduleScalar δ d (O.obj.map f.op s)).map
        ((ρ f t).hom.app x)).toIso.hom.hom.hom.app (op i.val)
      (((ρ f s).hom.app ((moduleScalar δ c t).obj x)).toIso.hom.hom.hom.app (op i.val)
        (moduleScalarGen δ c s ((moduleScalar δ c t).obj x) ((Over.map f).obj i.val)
          (moduleScalarGen δ c t x ((Over.map f).obj i.val)
            (Classical.choice i.property)))))
  · exact congrArg (fun u => ((moduleScalar δ d (O.obj.map f.op s)).map
        ((ρ f t).hom.app x)).toIso.hom.hom.hom.app (op i.val) u)
      (hρ f s ((moduleScalar δ c t).obj x) i.val _).symm
  trans (((moduleScalar δ d (O.obj.map f.op s)).map
        ((ρ f t).hom.app x)).toIso.hom.hom.hom.app (op i.val)
      (((ρ f s).hom.app ((moduleScalar δ c t).obj x)).toIso.hom.hom.hom.app (op i.val)
        (((moduleScalarMul δ c s t).hom.app x).toIso.hom.hom.hom.app (op ((Over.map f).obj i.val))
          (moduleScalarGen δ c (s * t) x ((Over.map f).obj i.val)
            (Classical.choice i.property)))))
  · exact congrArg (fun u => ((moduleScalar δ d (O.obj.map f.op s)).map
        ((ρ f t).hom.app x)).toIso.hom.hom.hom.app (op i.val) u)
      (congrArg (fun u => ((ρ f s).hom.app ((moduleScalar δ c t).obj x)).toIso.hom.hom.hom.app
          (op i.val) u)
        (moduleScalarMul_hom_gen δ c s t x ((Over.map f).obj i.val) _).symm)
  exact congrArg (fun u => ((moduleScalar δ d (O.obj.map f.op s)).map
      ((ρ f t).hom.app x)).toIso.hom.hom.hom.app (op i.val) u)
    (congrArg (fun u => ((ρ f s).hom.app ((moduleScalar δ c t).obj x)).toIso.hom.hom.hom.app
        (op i.val) u)
      (hPb f ((moduleScalarMul δ c s t).hom.app x) i.val _).symm)

end HodgeAtoms.Stack
