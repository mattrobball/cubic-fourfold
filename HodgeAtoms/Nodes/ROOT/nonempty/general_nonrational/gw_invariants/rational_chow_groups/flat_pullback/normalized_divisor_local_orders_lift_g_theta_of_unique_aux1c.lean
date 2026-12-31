module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g_theta_of_unique_aux1b
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory



/-- The composite classifying morphism for composable triples: over the pullback
`P = R0 ×_{A.U} R0` of the two projections, the point of `R.space` whose source and
base are those of the first and second factors and whose isomorphism is the composite.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
noncomputable def aux_gC {K : Type u} [Field K] (U : AuxUniverseCtx K) :
    yoneda.obj (Limits.pullback U.ρ1 U.ρ2) ⟶ U.R.space := by
  classical
  let π1pt : U.R.space.obj (op (Limits.pullback U.ρ1 U.ρ2)) :=
    CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a)
  let π2pt : U.R.space.obj (op (Limits.pullback U.ρ1 U.ρ2)) :=
    CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a)
  have hobj1 : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U)
        (op (Limits.pullback U.ρ1 U.ρ2))) (U.R.objOf π1pt).snd =
      Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ1 := by
    rw [← SpaceRep.toBase_app]
    calc (U.R.toBase.app (op (Limits.pullback U.ρ1 U.ρ2))) π1pt
        = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a ≫ U.R.toBase) := by
          show (U.R.toBase.app (op (Limits.pullback U.ρ1 U.ρ2)))
              (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a)) =
            (U.R.toBase.app (op (Limits.pullback U.ρ1 U.ρ2)))
              ((U.π.a.app (op (Limits.pullback U.ρ1 U.ρ2)))
                (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2))))
          simp only [← yonedaEquiv_comp]
      _ = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ1)) := by
          rw [← U.hρ1map, ← yoneda.map_comp]
      _ = Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ1 := by
          rw [yonedaEquiv_yoneda_map]
  have hobj2 : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U)
        (op (Limits.pullback U.ρ1 U.ρ2))) (U.R.objOf π2pt).fst =
      Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ2 := by
    erw [← SpaceRep.toSource_app]
    calc (U.R.toSource.app (op (Limits.pullback U.ρ1 U.ρ2))) π2pt
        = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a ≫ U.R.toSource) := by
          show (U.R.toSource.app (op (Limits.pullback U.ρ1 U.ρ2)))
              (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a)) =
            (U.R.toSource.app (op (Limits.pullback U.ρ1 U.ρ2)))
              ((U.π.a.app (op (Limits.pullback U.ρ1 U.ρ2)))
                (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2))))
          simp only [← yonedaEquiv_comp]
      _ = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ2)) := by
          rw [← U.hρ2map, ← yoneda.map_comp]
      _ = Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ2 := by
          rw [yonedaEquiv_yoneda_map]
  have hobjEq : (U.R.objOf π1pt).snd = (U.R.objOf π2pt).fst :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U)
      (op (Limits.pullback U.ρ1 U.ρ2))).injective
      (by rw [hobj1, hobj2, Limits.pullback.condition])
  exact CategoryTheory.yonedaEquiv.symm
    (((U.R.bicategoricalEquivalence.inv.app (.mk (op (Limits.pullback U.ρ1 U.ρ2)))).toFunctor.obj
      ⟨(U.R.objOf π1pt).fst, (U.R.objOf π2pt).snd,
        (U.R.objOf π1pt).iso ≪≫
          (U.A.map.app (.mk (op (Limits.pullback U.ρ1 U.ρ2)))).toFunctor.mapIso (eqToIso hobjEq) ≪≫
            (U.R.objOf π2pt).iso⟩).down.as)

/-- The Yoneda-equivalent point of `aux_gC U` in `U.R.space` over `pullback U.ρ1 U.ρ2`
is the inverse bicategorical-equivalence image of the composite two-fibre-product object.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_gC_yonedaEquiv {K : Type u} [Field K] (U : AuxUniverseCtx K)
    (hobjEq : (U.R.objOf (CategoryTheory.yonedaEquiv
        (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a))).snd =
      (U.R.objOf (CategoryTheory.yonedaEquiv
        (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a))).fst) :
    CategoryTheory.yonedaEquiv (aux_gC U) =
      (((U.R.bicategoricalEquivalence.inv.app (.mk (op (Limits.pullback U.ρ1 U.ρ2)))).toFunctor.obj
        ⟨(U.R.objOf (CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a))).fst,
          (U.R.objOf (CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a))).snd,
          (U.R.objOf (CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a))).iso ≪≫
            (U.A.map.app (.mk (op (Limits.pullback U.ρ1 U.ρ2)))).toFunctor.mapIso
              (eqToIso hobjEq) ≪≫
            (U.R.objOf (CategoryTheory.yonedaEquiv
              (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a))).iso⟩).down.as) :=
  Equiv.apply_symm_apply _ _

/-- The `toSource` composite of the composite classifying morphism `aux_gC`: pulling
back along `ξ` and projecting to the source gives the first factor followed by `ρ2`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_gC_toSource {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {X : Scheme.{u}} (ξ : X ⟶ Limits.pullback U.ρ1 U.ρ2) :
    yoneda.map ξ ≫ aux_gC U ≫ U.R.toSource =
      yoneda.map (ξ ≫ Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ2) := by
  classical
  let π1pt : U.R.space.obj (op (Limits.pullback U.ρ1 U.ρ2)) :=
    CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a)
  let π2pt : U.R.space.obj (op (Limits.pullback U.ρ1 U.ρ2)) :=
    CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a)
  have hobj1 : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U)
        (op (Limits.pullback U.ρ1 U.ρ2))) (U.R.objOf π1pt).snd =
      Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ1 := by
    rw [← SpaceRep.toBase_app]
    calc (U.R.toBase.app (op (Limits.pullback U.ρ1 U.ρ2))) π1pt
        = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a ≫ U.R.toBase) := by
          show (U.R.toBase.app (op (Limits.pullback U.ρ1 U.ρ2)))
              (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a)) =
            (U.R.toBase.app (op (Limits.pullback U.ρ1 U.ρ2)))
              ((U.π.a.app (op (Limits.pullback U.ρ1 U.ρ2)))
                (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2))))
          simp only [← yonedaEquiv_comp]
      _ = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ1)) := by
          rw [← U.hρ1map, ← yoneda.map_comp]
      _ = Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ1 := by
          rw [yonedaEquiv_yoneda_map]
  have hobj2 : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U)
        (op (Limits.pullback U.ρ1 U.ρ2))) (U.R.objOf π2pt).fst =
      Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ2 := by
    erw [← SpaceRep.toSource_app]
    calc (U.R.toSource.app (op (Limits.pullback U.ρ1 U.ρ2))) π2pt
        = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a ≫ U.R.toSource) := by
          show (U.R.toSource.app (op (Limits.pullback U.ρ1 U.ρ2)))
              (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a)) =
            (U.R.toSource.app (op (Limits.pullback U.ρ1 U.ρ2)))
              ((U.π.a.app (op (Limits.pullback U.ρ1 U.ρ2)))
                (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2))))
          simp only [← yonedaEquiv_comp]
      _ = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ2)) := by
          rw [← U.hρ2map, ← yoneda.map_comp]
      _ = Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ2 := by
          rw [yonedaEquiv_yoneda_map]
  have hobj1fst : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U)
        (op (Limits.pullback U.ρ1 U.ρ2))) (U.R.objOf π1pt).fst =
      Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ2 := by
    erw [← SpaceRep.toSource_app]
    calc (U.R.toSource.app (op (Limits.pullback U.ρ1 U.ρ2))) π1pt
        = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a ≫ U.R.toSource) := by
          show (U.R.toSource.app (op (Limits.pullback U.ρ1 U.ρ2)))
              (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a)) =
            (U.R.toSource.app (op (Limits.pullback U.ρ1 U.ρ2)))
              ((U.π.a.app (op (Limits.pullback U.ρ1 U.ρ2)))
                (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2))))
          simp only [← yonedaEquiv_comp]
      _ = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ2)) := by
          rw [← U.hρ2map, ← yoneda.map_comp]
      _ = Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ2 := by
          rw [yonedaEquiv_yoneda_map]
  have hobjEq : (U.R.objOf π1pt).snd = (U.R.objOf π2pt).fst :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U)
      (op (Limits.pullback U.ρ1 U.ρ2))).injective
      (by rw [hobj1, hobj2, Limits.pullback.condition])
  set fibC : (TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).obj
      (.mk (op (Limits.pullback U.ρ1 U.ρ2))) :=
    ⟨(U.R.objOf π1pt).fst, (U.R.objOf π2pt).snd,
      (U.R.objOf π1pt).iso ≪≫
        (U.A.map.app (.mk (op (Limits.pullback U.ρ1 U.ρ2)))).toFunctor.mapIso (eqToIso hobjEq) ≪≫
          (U.R.objOf π2pt).iso⟩ with hfibC
  have hgCpt : CategoryTheory.yonedaEquiv (aux_gC U) =
      (((U.R.bicategoricalEquivalence.inv.app (.mk (op (Limits.pullback U.ρ1 U.ρ2)))).toFunctor.obj
        fibC).down.as) :=
    Equiv.apply_symm_apply _ _
  have hgCξ : ((aux_gC U).app (op X)) ξ =
      (U.R.space.map ξ.op) (CategoryTheory.yonedaEquiv (aux_gC U)) := by
    have hnat0 := (aux_gC U).naturality ξ.op
    have hnat := CategoryTheory.ConcreteCategory.congr_hom hnat0
      (CategoryTheory.yonedaEquiv (yoneda.map (𝟙 (Limits.pullback U.ρ1 U.ρ2))))
    simp only [CategoryTheory.types_comp_apply, ← yonedaEquiv_comp,
      CategoryTheory.yoneda.map_id, Category.id_comp] at hnat
    change (aux_gC U).app (op X) (ξ ≫ 𝟙 _) = _ at hnat
    simp only [Category.comp_id] at hnat
    exact hnat
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map,
    CategoryTheory.NatTrans.comp_app, CategoryTheory.types_comp_apply,
    SpaceRep.toSource_app, hgCξ]
  have hfst1 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op X)
        (((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.obj (U.R.objOf π1pt).fst) =
      ξ ≫ Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ2 := by
    calc Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op X)
          (((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.obj (U.R.objOf π1pt).fst)
        = ξ ≫ Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U)
            (op (Limits.pullback U.ρ1 U.ρ2)) (U.R.objOf π1pt).fst :=
        Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj U.A.U) ξ.op.toLoc _
      _ = ξ ≫ Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ2 := by
          rw [hobj1fst]
  rw [← hfst1]
  refine congrArg _ ?_
  haveI : (U.R.equiv (op X)).IsEquivalence := U.R.isEquivalence (op X)
  let E := (U.R.equiv (op X)).asEquivalence
  have hcounit : (U.R.bicategoricalEquivalence.hom.app
        (.mk (op (Limits.pullback U.ρ1 U.ρ2)))).toFunctor.obj
        (ULift.up (Discrete.mk (CategoryTheory.yonedaEquiv (aux_gC U)))) ≅ fibC := by
    rw [hgCpt]
    have hpR' : ULift.up (Discrete.mk
        (((U.R.bicategoricalEquivalence.inv.app (.mk (op (Limits.pullback U.ρ1 U.ρ2)))).toFunctor.obj
          fibC).down.as)) =
        ((U.R.bicategoricalEquivalence.inv.app (.mk (op (Limits.pullback U.ρ1 U.ρ2)))).toFunctor.obj
          fibC) := by
      cases ((U.R.bicategoricalEquivalence.inv.app (.mk (op (Limits.pullback U.ρ1 U.ρ2)))).toFunctor.obj
        fibC) with | up d => cases d with | mk x => rfl
    rw [hpR']
    exact (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      U.R.bicategoricalEquivalence.counit (.mk (op (Limits.pullback U.ρ1 U.ρ2))))).app fibC ≪≫
      (eqToIso (Functor.id_obj fibC))
  have hiso : E.functor.obj (ULift.up (Discrete.mk
        (ConcreteCategory.hom (U.R.space.map ξ.op) (CategoryTheory.yonedaEquiv (aux_gC U))))) ≅
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).map ξ.op.toLoc).toFunctor.obj
        fibC :=
    (Cat.Hom.toNatIso (U.R.bicategoricalEquivalence.hom.naturality ξ.op.toLoc)).app
        (ULift.up (Discrete.mk (CategoryTheory.yonedaEquiv (aux_gC U)))) ≪≫
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).map ξ.op.toLoc).toFunctor.mapIso
        hcounit
  have hfst :
      (E.functor.obj (ULift.up (Discrete.mk
        (ConcreteCategory.hom (U.R.space.map ξ.op) (CategoryTheory.yonedaEquiv (aux_gC U)))))).fst ≅
        ((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.obj
          (U.R.objOf π1pt).fst :=
    (CategoryTheory.Limits.CategoricalPullback.π₁
        (U.A.map.app (.mk (op X))).toFunctor
        (U.A.map.app (.mk (op X))).toFunctor).mapIso hiso ≪≫
      (eqToIso (show
        (CategoryTheory.Limits.CategoricalPullback.π₁
            (U.A.map.app (.mk (op X))).toFunctor
            (U.A.map.app (.mk (op X))).toFunctor).obj
          (((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).map ξ.op.toLoc).toFunctor.obj
            fibC) =
          ((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.obj
            (U.R.objOf π1pt).fst from rfl))
  haveI : CategoryTheory.IsDiscrete
      ((schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op X))) := by
    rw [schemeStack]
    infer_instance
  exact IsDiscrete.eq_of_hom hfst.hom

/-- The `toBase` composite of the composite classifying morphism `aux_gC`: pulling
back along `ξ` and projecting to the base gives the second factor followed by `ρ1`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_gC_toBase {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {X : Scheme.{u}} (ξ : X ⟶ Limits.pullback U.ρ1 U.ρ2) :
    yoneda.map ξ ≫ aux_gC U ≫ U.R.toBase =
      yoneda.map (ξ ≫ Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ1) := by
  classical
  let π1pt : U.R.space.obj (op (Limits.pullback U.ρ1 U.ρ2)) :=
    CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a)
  let π2pt : U.R.space.obj (op (Limits.pullback U.ρ1 U.ρ2)) :=
    CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a)
  have hobj1 : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U)
        (op (Limits.pullback U.ρ1 U.ρ2))) (U.R.objOf π1pt).snd =
      Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ1 := by
    rw [← SpaceRep.toBase_app]
    calc (U.R.toBase.app (op (Limits.pullback U.ρ1 U.ρ2))) π1pt
        = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a ≫ U.R.toBase) := by
          show (U.R.toBase.app (op (Limits.pullback U.ρ1 U.ρ2)))
              (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a)) =
            (U.R.toBase.app (op (Limits.pullback U.ρ1 U.ρ2)))
              ((U.π.a.app (op (Limits.pullback U.ρ1 U.ρ2)))
                (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2))))
          simp only [← yonedaEquiv_comp]
      _ = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ1)) := by
          rw [← U.hρ1map, ← yoneda.map_comp]
      _ = Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ1 := by
          rw [yonedaEquiv_yoneda_map]
  have hobj2 : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U)
        (op (Limits.pullback U.ρ1 U.ρ2))) (U.R.objOf π2pt).fst =
      Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ2 := by
    erw [← SpaceRep.toSource_app]
    calc (U.R.toSource.app (op (Limits.pullback U.ρ1 U.ρ2))) π2pt
        = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a ≫ U.R.toSource) := by
          show (U.R.toSource.app (op (Limits.pullback U.ρ1 U.ρ2)))
              (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a)) =
            (U.R.toSource.app (op (Limits.pullback U.ρ1 U.ρ2)))
              ((U.π.a.app (op (Limits.pullback U.ρ1 U.ρ2)))
                (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2))))
          simp only [← yonedaEquiv_comp]
      _ = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ2)) := by
          rw [← U.hρ2map, ← yoneda.map_comp]
      _ = Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ2 := by
          rw [yonedaEquiv_yoneda_map]
  have hobj2snd : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U)
        (op (Limits.pullback U.ρ1 U.ρ2))) (U.R.objOf π2pt).snd =
      Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ1 := by
    rw [← SpaceRep.toBase_app]
    calc (U.R.toBase.app (op (Limits.pullback U.ρ1 U.ρ2))) π2pt
        = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a ≫ U.R.toBase) := by
          show (U.R.toBase.app (op (Limits.pullback U.ρ1 U.ρ2)))
              (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a)) =
            (U.R.toBase.app (op (Limits.pullback U.ρ1 U.ρ2)))
              ((U.π.a.app (op (Limits.pullback U.ρ1 U.ρ2)))
                (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2))))
          simp only [← yonedaEquiv_comp]
      _ = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ1)) := by
          rw [← U.hρ1map, ← yoneda.map_comp]
      _ = Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ1 := by
          rw [yonedaEquiv_yoneda_map]
  have hobjEq : (U.R.objOf π1pt).snd = (U.R.objOf π2pt).fst :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U)
      (op (Limits.pullback U.ρ1 U.ρ2))).injective
      (by rw [hobj1, hobj2, Limits.pullback.condition])
  set fibC : (TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).obj
      (.mk (op (Limits.pullback U.ρ1 U.ρ2))) :=
    ⟨(U.R.objOf π1pt).fst, (U.R.objOf π2pt).snd,
      (U.R.objOf π1pt).iso ≪≫
        (U.A.map.app (.mk (op (Limits.pullback U.ρ1 U.ρ2)))).toFunctor.mapIso (eqToIso hobjEq) ≪≫
          (U.R.objOf π2pt).iso⟩ with hfibC
  have hgCpt : CategoryTheory.yonedaEquiv (aux_gC U) =
      (((U.R.bicategoricalEquivalence.inv.app (.mk (op (Limits.pullback U.ρ1 U.ρ2)))).toFunctor.obj
        fibC).down.as) :=
    Equiv.apply_symm_apply _ _
  have hgCξ : ((aux_gC U).app (op X)) ξ =
      (U.R.space.map ξ.op) (CategoryTheory.yonedaEquiv (aux_gC U)) := by
    have hnat0 := (aux_gC U).naturality ξ.op
    have hnat := CategoryTheory.ConcreteCategory.congr_hom hnat0
      (CategoryTheory.yonedaEquiv (yoneda.map (𝟙 (Limits.pullback U.ρ1 U.ρ2))))
    simp only [CategoryTheory.types_comp_apply, ← yonedaEquiv_comp,
      CategoryTheory.yoneda.map_id, Category.id_comp] at hnat
    change (aux_gC U).app (op X) (ξ ≫ 𝟙 _) = _ at hnat
    simp only [Category.comp_id] at hnat
    exact hnat
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map,
    CategoryTheory.NatTrans.comp_app, CategoryTheory.types_comp_apply,
    SpaceRep.toBase_app, hgCξ]
  have hsnd1 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op X)
        (((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.obj (U.R.objOf π2pt).snd) =
      ξ ≫ Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ1 := by
    calc Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op X)
          (((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.obj (U.R.objOf π2pt).snd)
        = ξ ≫ Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U)
            (op (Limits.pullback U.ρ1 U.ρ2)) (U.R.objOf π2pt).snd :=
        Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj U.A.U) ξ.op.toLoc _
      _ = ξ ≫ Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ1 := by
          rw [hobj2snd]
  rw [← hsnd1]
  refine congrArg _ ?_
  haveI : (U.R.equiv (op X)).IsEquivalence := U.R.isEquivalence (op X)
  let E := (U.R.equiv (op X)).asEquivalence
  have hcounit : (U.R.bicategoricalEquivalence.hom.app
        (.mk (op (Limits.pullback U.ρ1 U.ρ2)))).toFunctor.obj
        (ULift.up (Discrete.mk (CategoryTheory.yonedaEquiv (aux_gC U)))) ≅ fibC := by
    rw [hgCpt]
    have hpR' : ULift.up (Discrete.mk
        (((U.R.bicategoricalEquivalence.inv.app (.mk (op (Limits.pullback U.ρ1 U.ρ2)))).toFunctor.obj
          fibC).down.as)) =
        ((U.R.bicategoricalEquivalence.inv.app (.mk (op (Limits.pullback U.ρ1 U.ρ2)))).toFunctor.obj
          fibC) := by
      cases ((U.R.bicategoricalEquivalence.inv.app (.mk (op (Limits.pullback U.ρ1 U.ρ2)))).toFunctor.obj
        fibC) with | up d => cases d with | mk x => rfl
    rw [hpR']
    exact (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      U.R.bicategoricalEquivalence.counit (.mk (op (Limits.pullback U.ρ1 U.ρ2))))).app fibC ≪≫
      (eqToIso (Functor.id_obj fibC))
  have hiso : E.functor.obj (ULift.up (Discrete.mk
        (ConcreteCategory.hom (U.R.space.map ξ.op) (CategoryTheory.yonedaEquiv (aux_gC U))))) ≅
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).map ξ.op.toLoc).toFunctor.obj
        fibC :=
    (Cat.Hom.toNatIso (U.R.bicategoricalEquivalence.hom.naturality ξ.op.toLoc)).app
        (ULift.up (Discrete.mk (CategoryTheory.yonedaEquiv (aux_gC U)))) ≪≫
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).map ξ.op.toLoc).toFunctor.mapIso
        hcounit
  have hsnd :
      (E.functor.obj (ULift.up (Discrete.mk
        (ConcreteCategory.hom (U.R.space.map ξ.op) (CategoryTheory.yonedaEquiv (aux_gC U)))))).snd ≅
        ((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.obj
          (U.R.objOf π2pt).snd :=
    (CategoryTheory.Limits.CategoricalPullback.π₂
        (U.A.map.app (.mk (op X))).toFunctor
        (U.A.map.app (.mk (op X))).toFunctor).mapIso hiso ≪≫
      (eqToIso (show
        (CategoryTheory.Limits.CategoricalPullback.π₂
            (U.A.map.app (.mk (op X))).toFunctor
            (U.A.map.app (.mk (op X))).toFunctor).obj
          (((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).map ξ.op.toLoc).toFunctor.obj
            fibC) =
          ((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.obj
            (U.R.objOf π2pt).snd from rfl))
  haveI : CategoryTheory.IsDiscrete
      ((schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op X))) := by
    rw [schemeStack]
    infer_instance
  exact IsDiscrete.eq_of_hom hsnd.hom

set_option backward.isDefEq.respectTransparency false in
/-- The `αU` fibre at the `ρ1`-composite point expressed through the `ηR0` fibre and
the `β` fibre at a classifying point.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_alphaU_eta_beta {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (ρ : S ⟶ U.π.U) :
    ((U.αU.hom.as.app (.mk (op S))).toNatTrans.app
        (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op S))).toFunctor.obj (aux_ptφ ρ))) =
      ((U.ν.nu.left.app (.mk (op S))).toFunctor.map
        (((ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left.app (.mk (op S))).toFunctor.map
          ((U.ηR0.hom.as.app (.mk (op S))).toNatTrans.app (aux_ptφ ρ)))) ≫
      ((U.αU.hom.as.app (.mk (op S))).toNatTrans.app
        (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op S))).toFunctor.obj (aux_ptφ ρ))) ≫
      (((U.N.nu.left ≫ U.fZ.left).app (.mk (op S))).toFunctor.map
        ((U.β.hom.as.app (.mk (op S))).toNatTrans.app (aux_ptφ ρ))) := by
  have h := aux_eta_kappa_fib2' U ρ
  simp only [CategoryTheory.Iso.app_inv, Cat.Hom.toNatIso_inv,
    Pseudofunctor.StrongTrans.isoApp_inv] at h
  have h2 : ((U.ν.nu.left.app (.mk (op S))).toFunctor.map
        (((ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left.app (.mk (op S))).toFunctor.map
          ((U.ηR0.hom.as.app (.mk (op S))).toNatTrans.app (aux_ptφ ρ)))) ≫
      (((U.ν.nu.left.app (.mk (op S))).toFunctor.map
        (((ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left.app (.mk (op S))).toFunctor.map
          ((U.ηR0.inv.as.app (.mk (op S))).toNatTrans.app (aux_ptφ ρ)))) ≫
        ((U.αU.hom.as.app (.mk (op S))).toNatTrans.app
          (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op S))).toFunctor.obj (aux_ptφ ρ)))) =
    ((U.αU.hom.as.app (.mk (op S))).toNatTrans.app
      (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op S))).toFunctor.obj (aux_ptφ ρ))) := by
    simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Iso.app_hom, ← Cat.Hom.toNatIso_hom,
      ← Pseudofunctor.StrongTrans.isoApp_hom, ← CategoryTheory.Iso.app_inv,
      ← Cat.Hom.toNatIso_inv, ← Pseudofunctor.StrongTrans.isoApp_inv,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← h2, h] <;> simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Composite of the `β` fibres at the two factors of a pullback point of
`R0 ×_{A.U} R0` is the `β` fibre at the composite classifying point: both sides
decompose through the isomorphism component of the two-fibre-product point, which
for the composite point is the composite isomorphism (the counit identification
of `aux_gC`), and the middle discrete fibres agree.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_beta_comp_fibre {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {X : Scheme.{u}} (ξ : X ⟶ Limits.pullback U.ρ1 U.ρ2) (φC : X ⟶ U.π.U)
    (hφC : yoneda.map φC ≫ U.π.a = yoneda.map ξ ≫ aux_gC U)
    (h2 : φC ≫ U.ρ2 = (ξ ≫ Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.ρ2)
    (h1 : φC ≫ U.ρ1 = (ξ ≫ Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.ρ1)
    (hMid : (ξ ≫ Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.ρ1 =
      (ξ ≫ Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.ρ2) :
    ((U.A.map.app (.mk (op X))).toFunctor.map
        (eqToHom ((aux_ssm_obj_pt_gen U.ρ2 φC).trans
          ((congrArg aux_ptφ h2).trans
            (aux_ssm_obj_pt_gen U.ρ2 (ξ ≫ Limits.pullback.fst U.ρ1 U.ρ2)).symm)))) ≫
      ((U.β.hom.as.app (.mk (op X))).toNatTrans.app
        (aux_ptφ (ξ ≫ Limits.pullback.fst U.ρ1 U.ρ2))) ≫
      ((U.A.map.app (.mk (op X))).toFunctor.map
        (eqToHom ((aux_ssm_obj_pt_gen U.ρ1 (ξ ≫ Limits.pullback.fst U.ρ1 U.ρ2)).trans
          ((congrArg aux_ptφ hMid).trans
            (aux_ssm_obj_pt_gen U.ρ2 (ξ ≫ Limits.pullback.snd U.ρ1 U.ρ2)).symm)))) ≫
      ((U.β.hom.as.app (.mk (op X))).toNatTrans.app
        (aux_ptφ (ξ ≫ Limits.pullback.snd U.ρ1 U.ρ2))) ≫
      ((U.A.map.app (.mk (op X))).toFunctor.map
        (eqToHom ((aux_ssm_obj_pt_gen U.ρ1 φC).trans
          ((congrArg aux_ptφ h1).trans
            (aux_ssm_obj_pt_gen U.ρ1 (ξ ≫ Limits.pullback.snd U.ρ1 U.ρ2)).symm)).symm)) =
      ((U.β.hom.as.app (.mk (op X))).toNatTrans.app (aux_ptφ φC)) := by
  classical
  let P := Limits.pullback U.ρ1 U.ρ2
  let φ₁ : X ⟶ U.π.U := ξ ≫ Limits.pullback.fst U.ρ1 U.ρ2
  let φ₂ : X ⟶ U.π.U := ξ ≫ Limits.pullback.snd U.ρ1 U.ρ2
  let π1pt : U.R.space.obj (op P) :=
    CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a)
  let π2pt : U.R.space.obj (op P) :=
    CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a)
  have hobj1 : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op P))
        (U.R.objOf π1pt).snd =
      Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ1 := by
    rw [← SpaceRep.toBase_app]
    calc (U.R.toBase.app (op P)) π1pt
        = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a ≫ U.R.toBase) := by
          show (U.R.toBase.app (op P))
              (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a)) =
            (U.R.toBase.app (op P))
              ((U.π.a.app (op P))
                (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2))))
          simp only [← yonedaEquiv_comp]
      _ = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ1)) := by
          rw [← U.hρ1map, ← yoneda.map_comp]
      _ = Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ1 := by
          rw [yonedaEquiv_yoneda_map]
  have hobj2 : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op P))
        (U.R.objOf π2pt).fst =
      Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ2 := by
    erw [← SpaceRep.toSource_app]
    calc (U.R.toSource.app (op P)) π2pt
        = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a ≫ U.R.toSource) := by
          show (U.R.toSource.app (op P))
              (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a)) =
            (U.R.toSource.app (op P))
              ((U.π.a.app (op P))
                (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2))))
          simp only [← yonedaEquiv_comp]
      _ = CategoryTheory.yonedaEquiv
            (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ2)) := by
          rw [← U.hρ2map, ← yoneda.map_comp]
      _ = Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ2 := by
          rw [yonedaEquiv_yoneda_map]
  have hobjEq : (U.R.objOf π1pt).snd = (U.R.objOf π2pt).fst :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op P)).injective
      (by rw [hobj1, hobj2, Limits.pullback.condition])
  set fibC : (TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).obj (.mk (op P)) :=
    ⟨(U.R.objOf π1pt).fst, (U.R.objOf π2pt).snd,
      (U.R.objOf π1pt).iso ≪≫
        (U.A.map.app (.mk (op P))).toFunctor.mapIso (eqToIso hobjEq) ≪≫
          (U.R.objOf π2pt).iso⟩ with hfibC
  have hgCpt : CategoryTheory.yonedaEquiv (aux_gC U) =
      (((U.R.bicategoricalEquivalence.inv.app (.mk (op P))).toFunctor.obj fibC).down.as) :=
    Equiv.apply_symm_apply _ _
  -- Helper: evaluating `U.m` on `aux_ptφ χ` equals `U.R.bicategoricalEquivalence.hom` on `yonedaEquiv (χ ≫ π.a)`.
  have hm_eval : ∀ χ : X ⟶ U.π.U,
      (U.m.app (.mk (op X))).toFunctor.obj (aux_ptφ χ) =
        (U.R.bicategoricalEquivalence.hom.app (.mk (op X))).toFunctor.obj
          (ULift.up (Discrete.mk (CategoryTheory.yonedaEquiv (yoneda.map χ ≫ U.π.a)))) := by
    intro χ
    have hpt : aux_ptφ χ =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.π.U) (op X)).symm χ := by
      simp only [aux_ptφ_def]
      simpa using (schemeStackMap_app_obj_point χ (ψ := 𝟙 X) (b := op X)).trans
        (by rw [Category.id_comp])
    have hspace :
        ((HodgeAtoms.Stack.ofPresheafHom U.π.a).app (.mk (op X))).toFunctor.obj (aux_ptφ χ) =
          (Pseudofunctor.ofPresheaf.objEquiv (P := U.R.space) (op X)).symm
            (CategoryTheory.yonedaEquiv (yoneda.map χ ≫ U.π.a)) := by
      refine (Equiv.eq_symm_apply _).mpr ?_
      rw [hpt, Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj,
        Equiv.apply_symm_apply, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    rw [U.hm]
    exact congrArg _ hspace
  -- Helper: pullback along `ξ` of a presheaf point `yonedaEquiv f`.
  have hpull : ∀ (f : yoneda.obj P ⟶ U.R.space),
      CategoryTheory.yonedaEquiv (yoneda.map ξ ≫ f) =
        (U.R.space.map ξ.op) (CategoryTheory.yonedaEquiv f) := by
    intro f
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    have hnat0 := f.naturality ξ.op
    have hnat := CategoryTheory.ConcreteCategory.congr_hom hnat0
      (CategoryTheory.yonedaEquiv (yoneda.map (𝟙 P)))
    simp only [CategoryTheory.types_comp_apply, ← yonedaEquiv_comp,
      CategoryTheory.yoneda.map_id, Category.id_comp] at hnat
    change f.app (op X) (ξ ≫ 𝟙 P) = _ at hnat
    simp only [Category.comp_id] at hnat
    exact hnat
  -- Helper: naturality iso relating `U.m(aux_ptφ χ)` to `map ξ.op (R.equiv.obj (yonedaEquiv f))`.
  have hnat_pull : ∀ (f : yoneda.obj P ⟶ U.R.space) (χ : X ⟶ U.π.U)
      (hχ : yoneda.map χ ≫ U.π.a = yoneda.map ξ ≫ f),
      (U.m.app (.mk (op X))).toFunctor.obj (aux_ptφ χ) ≅
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).map ξ.op.toLoc).toFunctor.obj
          ((U.R.bicategoricalEquivalence.hom.app (.mk (op P))).toFunctor.obj
            (ULift.up (Discrete.mk (CategoryTheory.yonedaEquiv f)))) := by
    intro f χ hχ
    have heqPt : ULift.up (Discrete.mk (CategoryTheory.yonedaEquiv (yoneda.map χ ≫ U.π.a))) =
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} U.R.space).map ξ.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (CategoryTheory.yonedaEquiv f))) := by
      rw [hχ, hpull f]
      rfl
    exact eqToIso ((hm_eval χ).trans (congrArg
      ((U.R.bicategoricalEquivalence.hom.app (.mk (op X))).toFunctor.obj) heqPt)) ≪≫
      (Cat.Hom.toNatIso (U.R.bicategoricalEquivalence.hom.naturality ξ.op.toLoc)).app
        (ULift.up (Discrete.mk (CategoryTheory.yonedaEquiv f)))
  -- Instantiate for φ₁, φ₂, and φC.
  have hφ1eq : yoneda.map φ₁ ≫ U.π.a =
      yoneda.map ξ ≫ (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a) := by
    simp only [φ₁, yoneda.map_comp, Category.assoc]
  have hφ2eq : yoneda.map φ₂ ≫ U.π.a =
      yoneda.map ξ ≫ (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a) := by
    simp only [φ₂, yoneda.map_comp, Category.assoc]
  have hz1_obj : (U.R.bicategoricalEquivalence.hom.app (.mk (op P))).toFunctor.obj
        (ULift.up (Discrete.mk π1pt)) = U.R.objOf π1pt := by
    rw [SpaceRep.bicategoricalEquivalence_hom_app_obj, SpaceRep.objOf_eq]
  have hz2_obj : (U.R.bicategoricalEquivalence.hom.app (.mk (op P))).toFunctor.obj
        (ULift.up (Discrete.mk π2pt)) = U.R.objOf π2pt := by
    rw [SpaceRep.bicategoricalEquivalence_hom_app_obj, SpaceRep.objOf_eq]
  have hcounit : (U.R.bicategoricalEquivalence.hom.app (.mk (op P))).toFunctor.obj
        (ULift.up (Discrete.mk (CategoryTheory.yonedaEquiv (aux_gC U)))) ≅ fibC := by
    rw [hgCpt]
    have hpR' : ULift.up (Discrete.mk
        (((U.R.bicategoricalEquivalence.inv.app (.mk (op P))).toFunctor.obj fibC).down.as)) =
        ((U.R.bicategoricalEquivalence.inv.app (.mk (op P))).toFunctor.obj fibC) := by
      cases ((U.R.bicategoricalEquivalence.inv.app (.mk (op P))).toFunctor.obj fibC) with
      | up d => cases d with | mk x => rfl
    rw [hpR']
    exact (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      U.R.bicategoricalEquivalence.counit (.mk (op P)))).app fibC ≪≫
      eqToIso (Functor.id_obj fibC)
  let mξ := ((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).map ξ.op.toLoc).toFunctor
  let hiso1 : (U.m.app (.mk (op X))).toFunctor.obj (aux_ptφ φ₁) ≅
      mξ.obj (U.R.objOf π1pt) :=
    hnat_pull (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a) φ₁ hφ1eq ≪≫
      mξ.mapIso (eqToIso hz1_obj)
  let hiso2 : (U.m.app (.mk (op X))).toFunctor.obj (aux_ptφ φ₂) ≅
      mξ.obj (U.R.objOf π2pt) :=
    hnat_pull (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a) φ₂ hφ2eq ≪≫
      mξ.mapIso (eqToIso hz2_obj)
  let hisoC : (U.m.app (.mk (op X))).toFunctor.obj (aux_ptφ φC) ≅ mξ.obj fibC :=
    hnat_pull (aux_gC U) φC hφC ≪≫ mξ.mapIso hcounit
  -- Helper: extract `z.iso.hom` from a 2-fibre-product isomorphism `e : z ≅ w`.
  have hiso_eq : ∀ {z w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).obj (.mk (op X))}
      (e : z ≅ w),
      z.iso.hom = (U.A.map.app (.mk (op X))).toFunctor.map e.hom.fst ≫
        w.iso.hom ≫ (U.A.map.app (.mk (op X))).toFunctor.map e.inv.snd := by
    intro z w e
    have hw := e.hom.w
    have hcomp_snd : e.hom.snd ≫ e.inv.snd = 𝟙 z.snd := by
      have := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd e.hom_inv_id
      exact this
    calc z.iso.hom
        = z.iso.hom ≫ (U.A.map.app (.mk (op X))).toFunctor.map (𝟙 z.snd) := by
          rw [CategoryTheory.Functor.map_id, Category.comp_id]
      _ = z.iso.hom ≫ (U.A.map.app (.mk (op X))).toFunctor.map (e.hom.snd ≫ e.inv.snd) := by
          rw [hcomp_snd]
      _ = (z.iso.hom ≫ (U.A.map.app (.mk (op X))).toFunctor.map e.hom.snd) ≫
            (U.A.map.app (.mk (op X))).toFunctor.map e.inv.snd := by
          rw [CategoryTheory.Functor.map_comp, Category.assoc]
      _ = ((U.A.map.app (.mk (op X))).toFunctor.map e.hom.fst ≫ w.iso.hom) ≫
            (U.A.map.app (.mk (op X))).toFunctor.map e.inv.snd := by
          rw [← hw]
      _ = (U.A.map.app (.mk (op X))).toFunctor.map e.hom.fst ≫
            w.iso.hom ≫ (U.A.map.app (.mk (op X))).toFunctor.map e.inv.snd := by
          rw [Category.assoc]
  -- Compute `(mξ.obj fibC).iso.hom` as the composite of `(mξ.obj (R.objOf π1pt)).iso.hom` and
  -- `(mξ.obj (R.objOf π2pt)).iso.hom` via `A.map(map ξ (eqToHom hobjEq))`.
  have hfibC_iso : (mξ.obj fibC).iso.hom =
      (mξ.obj (U.R.objOf π1pt)).iso.hom ≫
        (U.A.map.app (.mk (op X))).toFunctor.map
          (((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.map (eqToHom hobjEq)) ≫
        (mξ.obj (U.R.objOf π2pt)).iso.hom := by
    have hnatA := (U.A.map.naturality ξ.op.toLoc).hom.toNatTrans.naturality (eqToHom hobjEq)
    simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map,
      CategoryTheory.Functor.comp_obj] at hnatA
    have hnatA' :
        (U.A.map.naturality ξ.op.toLoc).inv.toNatTrans.app (U.R.objOf π1pt).snd ≫
          (U.A.map.app (.mk (op X))).toFunctor.map
            (((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.map (eqToHom hobjEq)) ≫
          (U.A.map.naturality ξ.op.toLoc).hom.toNatTrans.app (U.R.objOf π2pt).fst =
        (U.N.source.X.toSchPseudofunctor.map ξ.op.toLoc).toFunctor.map
          ((U.A.map.app (.mk (op P))).toFunctor.map (eqToHom hobjEq)) := by
      rw [hnatA]
      simp only [← Category.assoc]
      have hinv : (U.A.map.naturality ξ.op.toLoc).inv.toNatTrans.app (U.R.objOf π1pt).snd ≫
          (U.A.map.naturality ξ.op.toLoc).hom.toNatTrans.app (U.R.objOf π1pt).snd = 𝟙 _ := by
        exact Cat.Hom.inv_hom_id_toNatTrans_app (U.A.map.naturality ξ.op.toLoc) (U.R.objOf π1pt).snd
      rw [hinv, Category.id_comp]
    change (TauCeti.Stack.twoFiberProduct.mapIso U.A.map U.A.map ξ.op fibC).hom =
      (TauCeti.Stack.twoFiberProduct.mapIso U.A.map U.A.map ξ.op (U.R.objOf π1pt)).hom ≫
        (U.A.map.app (.mk (op X))).toFunctor.map
          (((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.map (eqToHom hobjEq)) ≫
        (TauCeti.Stack.twoFiberProduct.mapIso U.A.map U.A.map ξ.op (U.R.objOf π2pt)).hom
    simp only [TauCeti.Stack.twoFiberProduct.mapIso_hom, fibC, Iso.trans_hom,
      CategoryTheory.Functor.mapIso_hom, eqToIso.hom, CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← hnatA']
    simp only [Category.assoc]
  -- Now rewrite both sides with `aux_beta_fibre_hom`, `hiso_eq`, and `hfibC_iso`, and collapse
  -- discrete scheme-stack fibre morphisms by `Subsingleton.elim`.
  have hβ_simp : ∀ χ : X ⟶ U.π.U,
      ((U.β.hom.as.app (.mk (op X))).toNatTrans.app (aux_ptφ χ)) =
        (U.A.map.app (.mk (op X))).toFunctor.map
            ((U.e1.inv.as.app (.mk (op X))).toNatTrans.app (aux_ptφ χ)) ≫
          ((U.m.app (.mk (op X))).toFunctor.obj (aux_ptφ χ)).iso.hom ≫
          (U.A.map.app (.mk (op X))).toFunctor.map
            ((U.e2.hom.as.app (.mk (op X))).toNatTrans.app (aux_ptφ χ)) := by
    intro χ
    rw [aux_beta_fibre_hom U χ]
    erw [show eqToHom (aux_fstObj_comp_eq U χ) = 𝟙 _ from rfl, Category.id_comp]
    erw [show eqToHom (Eq.refl _ : (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.A.map U.A.map) ≫ U.A.map).app (.mk (op X))).toFunctor.obj ((U.m.app (.mk (op X))).toFunctor.obj (aux_ptφ χ)) = _) = 𝟙 _ from rfl, Category.id_comp]
    rfl
  rw [hβ_simp φ₁, hβ_simp φ₂, hβ_simp φC,
    hiso_eq hiso1, hiso_eq hiso2, hiso_eq hisoC, hfibC_iso]
  have : CategoryTheory.IsDiscrete
      ((schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op X))) := by
    rw [schemeStack]
    infer_instance
  -- Group the left, middle, and right `A.map` factors explicitly.
  have hL1 : (U.A.map.app (.mk (op X))).toFunctor.map
        (eqToHom ((aux_ssm_obj_pt_gen U.ρ2 φC).trans
          ((congrArg aux_ptφ h2).trans (aux_ssm_obj_pt_gen U.ρ2 φ₁).symm))) ≫
      (U.A.map.app (.mk (op X))).toFunctor.map
        ((U.e1.inv.as.app (.mk (op X))).toNatTrans.app (aux_ptφ φ₁)) ≫
      (U.A.map.app (.mk (op X))).toFunctor.map hiso1.hom.fst =
    (U.A.map.app (.mk (op X))).toFunctor.map
        ((U.e1.inv.as.app (.mk (op X))).toNatTrans.app (aux_ptφ φC)) ≫
      (U.A.map.app (.mk (op X))).toFunctor.map hisoC.hom.fst := by
    simp only [← CategoryTheory.Functor.map_comp]
    exact congrArg ((U.A.map.app (.mk (op X))).toFunctor.map) (Subsingleton.elim _ _)
  have hL2 : (U.A.map.app (.mk (op X))).toFunctor.map hiso1.inv.snd ≫
        (U.A.map.app (.mk (op X))).toFunctor.map
          ((U.e2.hom.as.app (.mk (op X))).toNatTrans.app (aux_ptφ φ₁)) ≫
        (U.A.map.app (.mk (op X))).toFunctor.map
          (eqToHom ((aux_ssm_obj_pt_gen U.ρ1 φ₁).trans
            ((congrArg aux_ptφ hMid).trans (aux_ssm_obj_pt_gen U.ρ2 φ₂).symm))) ≫
        (U.A.map.app (.mk (op X))).toFunctor.map
          ((U.e1.inv.as.app (.mk (op X))).toNatTrans.app (aux_ptφ φ₂)) ≫
        (U.A.map.app (.mk (op X))).toFunctor.map hiso2.hom.fst =
      (U.A.map.app (.mk (op X))).toFunctor.map
        (((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.map (eqToHom hobjEq)) := by
    simp only [← CategoryTheory.Functor.map_comp]
    exact congrArg ((U.A.map.app (.mk (op X))).toFunctor.map) (Subsingleton.elim _ _)
  have hL3 : (U.A.map.app (.mk (op X))).toFunctor.map hiso2.inv.snd ≫
        (U.A.map.app (.mk (op X))).toFunctor.map
          ((U.e2.hom.as.app (.mk (op X))).toNatTrans.app (aux_ptφ φ₂)) ≫
        (U.A.map.app (.mk (op X))).toFunctor.map
          (eqToHom ((aux_ssm_obj_pt_gen U.ρ1 φC).trans
            ((congrArg aux_ptφ h1).trans (aux_ssm_obj_pt_gen U.ρ1 φ₂).symm)).symm) =
      (U.A.map.app (.mk (op X))).toFunctor.map hisoC.inv.snd ≫
        (U.A.map.app (.mk (op X))).toFunctor.map
          ((U.e2.hom.as.app (.mk (op X))).toNatTrans.app (aux_ptφ φC)) := by
    simp only [← CategoryTheory.Functor.map_comp]
    exact congrArg ((U.A.map.app (.mk (op X))).toFunctor.map) (Subsingleton.elim _ _)
  simp only [Category.assoc]
  rw [reassoc_of% hL1, reassoc_of% hL2, hL3]

end HodgeAtoms.Stack
