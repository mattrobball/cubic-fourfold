module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_zero_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_monoidal_contracted_product_public.sliceMonoidalContractedProduct

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}} {M N : SheafOfModules.{w} O}

/-- Restriction of the sum comparison for scalar pushforwards, when the tensor comparison of
restriction sends canonical contracted-product classes to canonical classes. -/
@[blueprint "module_scalar_restriction_laws_add"]
theorem moduleScalar_restriction_laws_add (δ : M ⟶ N) :
    letI : ∀ c : C, MonoidalCategory (sliceQuotientObjects J _ _
      ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) c
    letI : ∀ c : C, SymmetricCategory (sliceQuotientObjects J _ _
      ((SheafOfModules.toSheaf O).map δ) c) :=
      fun c => sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map δ) c
    let pullback := fun {U V : C} (g : V ⟶ U) =>
      QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g
    ∀ (restrictionMonoidal : ∀ {U V : C} (g : V ⟶ U), (pullback g).Monoidal)
      (ρ : ∀ {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U)),
        moduleScalar δ U s ⋙ pullback g ≅ pullback g ⋙ moduleScalar δ V (O.obj.map g.op s)),
    letI := @restrictionMonoidal
    (∀ {U V : C} (g : V ⟶ U)
        (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
        (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
      (Functor.LaxMonoidal.μ (pullback g) x y).toIso.hom.hom.hom.app (op W)
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) V
            ((pullback g).obj x) ((pullback g).obj y) W p q) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y
          ((Over.map g).obj W) p q) →
    (∀ {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U))
        (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
      ((ρ g s).hom.app x).toIso.hom.hom.hom.app (op W)
          (moduleScalarGen δ U s x ((Over.map g).obj W) p) =
        moduleScalarGen δ V (O.obj.map g.op s) ((pullback g).obj x) W p) →
    ∀ (c d : C) (f : d ⟶ c) (s t : O.obj.obj (op c))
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
        ((ρ f s).hom.app x ⊗ₘ (ρ f t).hom.app x) := by
  intro _ restrictionMonoidal ρ hμ hρ
  letI : ∀ c : C, MonoidalCategory (sliceQuotientObjects J _ _
      ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) c
  letI : ∀ c : C, SymmetricCategory (sliceQuotientObjects J _ _
      ((SheafOfModules.toSheaf O).map δ) c) :=
    fun c => sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map δ) c
  letI := @restrictionMonoidal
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
  have hδ : ∀ {U V : C} (g : V ⟶ U)
      (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
      (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
      ((Functor.OplaxMonoidal.δ
          (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g)
          x y).toIso.hom.hom.hom.app (op W)
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y
          ((Over.map g).obj W) p q)) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) V
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj x)
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj y)
          W p q := by
    intro U V g x y W p q
    rw [← hμ g x y W p q]
    show (((Functor.LaxMonoidal.μ
          (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g) x y) ≫
        (Functor.OplaxMonoidal.δ
          (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g)
          x y)).toIso.hom.hom.hom.app (op W)
      (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) V
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj x)
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g).obj y)
        W p q)) = _
    rw [← Functor.Monoidal.μIso_hom, ← Functor.Monoidal.μIso_inv, Iso.hom_inv_id]
    rfl
  have hTensor : ∀ {U : C} {x x' y y' : sliceQuotientObjects J _ _
        ((SheafOfModules.toSheaf O).map δ) U}
      (φ : x ⟶ x') (ψ : y ⟶ y') (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      ((φ ⊗ₘ ψ).toIso.hom.hom.hom.app (op W)
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q)) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x' y' W
          (φ.toIso.hom.hom.hom.app (op W) p) (ψ.toIso.hom.hom.hom.app (op W) q) := by
    intro U x x' y y' φ ψ W p q
    have hlaws := contractedProductSliceLaws J ((SheafOfModules.toSheaf O).obj M)
      ((SheafOfModules.toSheaf O).obj N) ((SheafOfModules.toSheaf O).map δ) U
    exact hlaws.2.2 φ ψ W p q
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
    (fun i => moduleScalarGen δ c (s + t) x ((Over.map f).obj i.val)
      (Classical.choice i.property))
    ?_
  intro i
  show ((moduleScalarAdd δ d (O.obj.map f.op s) (O.obj.map f.op t)).hom.app
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
          x)).toIso.hom.hom.hom.app (op i.val)
      ((eqToHom (congrArg
          (fun a => (moduleScalar δ d a).obj
            ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x))
          (map_add (O.obj.map f.op).hom s t))).toIso.hom.hom.hom.app (op i.val)
        (((ρ f (s + t)).hom.app x).toIso.hom.hom.hom.app (op i.val)
          (moduleScalarGen δ c (s + t) x ((Over.map f).obj i.val)
            (Classical.choice i.property)))) =
    (((ρ f s).hom.app x ⊗ₘ (ρ f t).hom.app x).toIso.hom.hom.hom.app (op i.val)
      ((Functor.OplaxMonoidal.δ
          (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f)
          ((moduleScalar δ c s).obj x) ((moduleScalar δ c t).obj x)).toIso.hom.hom.hom.app
        (op i.val)
        ((((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).map
            ((moduleScalarAdd δ c s t).hom.app x)).toIso.hom.hom.hom.app (op i.val)
          (moduleScalarGen δ c (s + t) x ((Over.map f).obj i.val)
            (Classical.choice i.property))))))
  trans ((moduleScalarAdd δ d (O.obj.map f.op s) (O.obj.map f.op t)).hom.app
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
          x)).toIso.hom.hom.hom.app (op i.val)
      (moduleScalarGen δ d (O.obj.map f.op s + O.obj.map f.op t)
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x)
        i.val (Classical.choice i.property))
  · exact congrArg (fun u => ((moduleScalarAdd δ d (O.obj.map f.op s)
          (O.obj.map f.op t)).hom.app
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj
            x)).toIso.hom.hom.hom.app (op i.val) u)
      ((congrArg (fun u => ((eqToHom (congrArg
            (fun a => (moduleScalar δ d a).obj
              ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x))
            (map_add (O.obj.map f.op).hom s t))).toIso.hom.hom.hom.app (op i.val) u))
        (hρ f (s + t) x i.val _)).trans
        (hEq (s := O.obj.map f.op (s + t)) (t := O.obj.map f.op s + O.obj.map f.op t)
          (map_add (O.obj.map f.op).hom s t) _ _ _))
  trans (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) d _ _ i.val
      (moduleScalarGen δ d (O.obj.map f.op s)
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x)
        i.val (Classical.choice i.property))
      (moduleScalarGen δ d (O.obj.map f.op t)
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x)
        i.val (Classical.choice i.property)))
  · exact moduleScalarAdd_hom_gen δ d _ _ _ i.val _
  trans (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) d _ _ i.val
      (((ρ f s).hom.app x).toIso.hom.hom.hom.app (op i.val)
        (moduleScalarGen δ c s x ((Over.map f).obj i.val) (Classical.choice i.property)))
      (moduleScalarGen δ d (O.obj.map f.op t)
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x)
        i.val (Classical.choice i.property)))
  · exact congrArg (fun u => sliceContractedSection J _ _
        ((SheafOfModules.toSheaf O).map δ) d _ _ i.val u
        (moduleScalarGen δ d (O.obj.map f.op t)
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).obj x)
          i.val (Classical.choice i.property)))
      (hρ f s x i.val _).symm
  trans (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) d _ _ i.val
      (((ρ f s).hom.app x).toIso.hom.hom.hom.app (op i.val)
        (moduleScalarGen δ c s x ((Over.map f).obj i.val) (Classical.choice i.property)))
      (((ρ f t).hom.app x).toIso.hom.hom.hom.app (op i.val)
        (moduleScalarGen δ c t x ((Over.map f).obj i.val) (Classical.choice i.property))))
  · exact congrArg (fun u => sliceContractedSection J _ _
        ((SheafOfModules.toSheaf O).map δ) d _ _ i.val
        (((ρ f s).hom.app x).toIso.hom.hom.hom.app (op i.val)
          (moduleScalarGen δ c s x ((Over.map f).obj i.val) (Classical.choice i.property))) u)
      (hρ f t x i.val _).symm
  trans (((ρ f s).hom.app x ⊗ₘ (ρ f t).hom.app x).toIso.hom.hom.hom.app (op i.val)
      (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) d _ _ i.val
        (moduleScalarGen δ c s x ((Over.map f).obj i.val) (Classical.choice i.property))
        (moduleScalarGen δ c t x ((Over.map f).obj i.val) (Classical.choice i.property))))
  · exact (hTensor ((ρ f s).hom.app x) ((ρ f t).hom.app x) i.val _ _).symm
  trans (((ρ f s).hom.app x ⊗ₘ (ρ f t).hom.app x).toIso.hom.hom.hom.app (op i.val)
      ((Functor.OplaxMonoidal.δ
          (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f)
          ((moduleScalar δ c s).obj x) ((moduleScalar δ c t).obj x)).toIso.hom.hom.hom.app
        (op i.val)
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) c _ _ _
          (moduleScalarGen δ c s x ((Over.map f).obj i.val) (Classical.choice i.property))
          (moduleScalarGen δ c t x ((Over.map f).obj i.val) (Classical.choice i.property)))))
  · exact congrArg (fun u => (((ρ f s).hom.app x ⊗ₘ (ρ f t).hom.app x).toIso.hom.hom.hom.app
        (op i.val)) u)
      (hδ f _ _ i.val _ _).symm
  have heq : (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) c _ _
        ((Over.map f).obj i.val)
        (moduleScalarGen δ c s x ((Over.map f).obj i.val) (Classical.choice i.property))
        (moduleScalarGen δ c t x ((Over.map f).obj i.val) (Classical.choice i.property))) =
      (((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) f).map
          ((moduleScalarAdd δ c s t).hom.app x)).toIso.hom.hom.hom.app (op i.val)
        (moduleScalarGen δ c (s + t) x ((Over.map f).obj i.val)
          (Classical.choice i.property))) :=
    (moduleScalarAdd_hom_gen δ c s t x ((Over.map f).obj i.val)
      (Classical.choice i.property)).symm.trans
      (hPb f ((moduleScalarAdd δ c s t).hom.app x) i.val _).symm
  rw [heq]

end HodgeAtoms.Stack
