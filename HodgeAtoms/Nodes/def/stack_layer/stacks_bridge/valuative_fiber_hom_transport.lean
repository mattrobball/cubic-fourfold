module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import StacksFrontier.CategoryTheory.TwoYoneda.PullbackComparison
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_scheme_iso_hom_bijection
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_pullback_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_pullback_naturality
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Fibrewise
import StacksFrontier.CategoryTheory.FibredOneMorphism

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the strict fibres of the restricted total category to the original
pseudofunctor fibres, compatible with the chosen cartesian pullback. This comparison
has no represented points, natural transformations, or valuative uniqueness hypothesis. -/
@[blueprint "valuative_fiber_hom_transport"]
theorem valuative_fiber_hom_transport
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S)
    [(toCatFiberedInGroupoids B S hS 𝒳).val.p.IsPreFibered]
    (R : Type u) [CommRing R] [IsDomain R]
    (U V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (eU : U.left.obj ≅ Spec (CommRingCat.of (FractionRing R)))
    (eV : V.left.obj ≅ Spec (CommRingCat.of R))
    (r : U ⟶ V)
    (hr : r.left.hom = eU.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) ≫ eV.inv)
    (A C : (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber V) :
    let a₀ := (toCatFiberedInGroupoidsToObj B S hS 𝒳).obj A.val
    let c₀ := (toCatFiberedInGroupoidsToObj B S hS 𝒳).obj C.val
    let ha₀ := (toCatFiberedInGroupoids_p_obj_toObj B S hS A.val).symm.trans A.property
    let hc₀ := (toCatFiberedInGroupoids_p_obj_toObj B S hS C.val).symm.trans C.property
    let fa := eV.inv ≫ eqToHom (congrArg
      (fun T : Stacks.AlgebraicGeometry.BigFppfOver B S hS => T.left.obj) ha₀.symm)
    let fc := eV.inv ≫ eqToHom (congrArg
      (fun T : Stacks.AlgebraicGeometry.BigFppfOver B S hS => T.left.obj) hc₀.symm)
    let x := (𝒳.X.toSchPseudofunctor.map fa.op.toLoc).toFunctor.obj a₀.fiber
    let y := (𝒳.X.toSchPseudofunctor.map fc.op.toLoc).toFunctor.obj c₀.fiber
    ∃ (E : (A ⟶ C) ≃ (x ≅ y))
      (EK : (Stacks.CategoryTheory.Functor.pullbackFiber _ A r ⟶ Stacks.CategoryTheory.Functor.pullbackFiber _ C r) ≃
        ((𝒳.X.toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))).op.toLoc).toFunctor.obj x ≅
         (𝒳.X.toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))).op.toLoc).toFunctor.obj y)),
      ∀ φ : A ⟶ C, EK (Stacks.CategoryTheory.Functor.pullbackFiberHom φ r) =
        (𝒳.X.toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))).op.toLoc).toFunctor.mapIso (E φ) := by
  classical
  let p := (toCatFiberedInGroupoids B S hS 𝒳).val.p
  let q := toBigFppfProj B S hS 𝒳
  let T := toCatFiberedInGroupoidsToObj B S hS 𝒳
  have hT : T ⋙ q = p := toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳
  let F (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) := Stacks.CategoryTheory.Functor.Fiber.mapOfComp p q T hT W
  have hF (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) : (F W).Full ∧ (F W).Faithful :=
    (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.full_and_faithful_iff_forall_fiber p q
      (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids
      (toBigFppfProj_isFiberedInGroupoids B S hS 𝒳) T hT).mp
        ⟨inferInstance, inferInstance⟩ W
  have := (hF V).1
  have := (hF V).2
  have := (hF U).1
  have := (hF U).2
  let K := Spec (CommRingCat.of (FractionRing R))
  let i := Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))
  have hr' : eU.inv ≫ r.left.hom = i ≫ eV.inv := by
    dsimp only [i]
    rw [hr]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let L := Stacks.CategoryTheory.Functor.pullbackFiber p A r
  let M := Stacks.CategoryTheory.Functor.pullbackFiber p C r
  let α := Functor.IsPreFibered.pullbackMap A.property r
  let β := Functor.IsPreFibered.pullbackMap C.property r
  have hα : q.IsHomLift r (T.map α) :=
    Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hT r α
  have hβ : q.IsHomLift r (T.map β) :=
    Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hT r β
  let Jα := strictFiberPullbackIso B S hS 𝒳 U V K (Spec (CommRingCat.of R))
    eU.symm eV.symm i r hr' ((F V).obj A) ((F U).obj L) (T.map α) hα
  let Jβ := strictFiberPullbackIso B S hS 𝒳 U V K (Spec (CommRingCat.of R))
    eU.symm eV.symm i r hr' ((F V).obj C) ((F U).obj M) (T.map β) hβ
  let ER := strictFiberSchemeHomEquiv B S hS 𝒳 V (Spec (CommRingCat.of R))
    eV.symm ((F V).obj A) ((F V).obj C)
  let EU := strictFiberSchemeHomEquiv B S hS 𝒳 U K
    eU.symm ((F U).obj L) ((F U).obj M)
  let J : _ ≃ _ :=
    { toFun := fun φ => Jα.symm ≪≫ φ ≪≫ Jβ
      invFun := fun φ => Jα ≪≫ φ ≪≫ Jβ.symm
      left_inv := by intro φ; ext; simp [Category.assoc]
      right_inv := by intro φ; ext; simp [Category.assoc] }
  refine ⟨(Functor.FullyFaithful.ofFullyFaithful (F V)).homEquiv.trans ER,
    ((Functor.FullyFaithful.ofFullyFaithful (F U)).homEquiv.trans EU).trans J, ?_⟩
  intro φ
  have hsq : ((F U).map (Stacks.CategoryTheory.Functor.pullbackFiberHom φ r)).val ≫ T.map β =
      T.map α ≫ ((F V).map φ).val := by
    have hu := Stacks.CategoryTheory.Functor.Fiber.fiberInclusion_map_mapOfComp_map p q T hT U
      (Stacks.CategoryTheory.Functor.pullbackFiberHom φ r)
    have hv := Stacks.CategoryTheory.Functor.Fiber.fiberInclusion_map_mapOfComp_map p q T hT V φ
    exact (congrArg (fun z => z ≫ T.map β) hu).trans
      ((T.map_comp _ _).symm.trans
        ((T.congr_map (Stacks.CategoryTheory.Functor.pullbackFiberHom_fac φ r)).trans
          ((T.map_comp _ _).trans (congrArg (fun z => T.map α ≫ z) hv.symm))))
  have hn := strictFiberPullbackIso_naturality B S hS 𝒳 U V K (Spec (CommRingCat.of R))
    eU.symm eV.symm i r hr' ((F V).obj A) ((F V).obj C) ((F U).obj L) ((F U).obj M)
    (T.map α) (T.map β) hα hβ ((F V).map φ) ((F U).map (Stacks.CategoryTheory.Functor.pullbackFiberHom φ r)) hsq
  change Jα.symm ≪≫ EU ((F U).map (Stacks.CategoryTheory.Functor.pullbackFiberHom φ r)) ≪≫ Jβ =
    (𝒳.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.mapIso (ER ((F V).map φ))
  calc
    _ = Jα.symm ≪≫
        (EU ((F U).map (Stacks.CategoryTheory.Functor.pullbackFiberHom φ r)) ≪≫ Jβ) := by simp only [Iso.trans_assoc]
    _ = Jα.symm ≪≫ (Jα ≪≫
        (𝒳.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.mapIso (ER ((F V).map φ))) :=
      congrArg (fun t => Jα.symm ≪≫ t) hn
    _ = _ := by simp

end HodgeAtoms.Stack.StacksBridge
