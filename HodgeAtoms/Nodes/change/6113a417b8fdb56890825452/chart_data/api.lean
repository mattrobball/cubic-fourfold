module

public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data
import all HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.span_range_d
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.fiber.api
import HodgeAtoms.Nodes.def.stack_layer.global_functions_map.api
import StacksFrontier.AlgebraicGeometry.DeRham.LineBundle.LaurentChartDictionary
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.BundleTwistVanishing

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open PresheafOfModulesOfCommRing

universe u

namespace HodgeAtoms.Stack

/-- Unfolding equation for `ordinaryChartDerivationValue`. -/
theorem ordinaryChartDerivationValue_def {A : AlgSpace.{u}} {V W : Scheme.{u}}
    (eV : A ≅ AlgSpace.ofScheme.obj V) (p : V ⟶ W)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor)
      (fun B : SchemeChartEtaleObjectData (ofAlgSpace A).toSchPseudofunctor => B.object))
    (hk : Etale (schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom eV.hom.hom)))
    (a : globalFunctions T.object.V.obj) :
    ordinaryChartDerivationValue eV p T hk a =
      let k := schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom eV.hom.hom)
      letI : Etale k := hk
      let e := (schemeDifferentialPair_etaleComparison p (k ≫ p) k (𝟙 W)
        (Category.comp_id _).symm).exists.choose
      let a' := representedGlobalSectionsEvaluation T.U (globalFunctionsMap T.chart.inv.hom a)
      ULift.up ((e.inv.app ⊤) ((schemeDifferentialPair (k ≫ p)).2.d a')) := by
  rfl

/-- On an affine chart over an affine target, the ordinary chart derivation values span the
underlying module of the chart realization. -/
theorem ordinaryChartDerivationValue_span_range_d_eq_top
    {A : AlgSpace.{u}} {V W : Scheme.{u}} (eV : A ≅ AlgSpace.ofScheme.obj V)
    (p : V ⟶ W)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor)
      (fun B : SchemeChartEtaleObjectData (ofAlgSpace A).toSchPseudofunctor => B.object))
    (hk : Etale (schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom eV.hom.hom)))
    [IsAffine T.U] [IsAffine W] :
    letI : Module (globalFunctions T.object.V.obj)
      ((etaleModuleRealization A V eV.hom (schemeDifferentialPair p).1
        (schemeDifferentialPair_isQuasicoherent p)).val.obj (op T)) :=
      ((etaleModuleRealization A V eV.hom (schemeDifferentialPair p).1
        (schemeDifferentialPair_isQuasicoherent p)).val.obj (op T)).isModule
    Submodule.span (globalFunctions T.object.V.obj)
      (Set.range fun a : globalFunctions T.object.V.obj =>
        ordinaryChartDerivationValue eV p T hk a) = ⊤ := by
  let k := schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom eV.hom.hom)
  let q := k ≫ p
  letI : Etale k := hk
  letI : Module Γ(T.U, ⊤) (Γ((schemeDifferentialPair q).1, ⊤)) :=
    Scheme.Modules.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensCarrierAbPresheaf
      (M := (schemeDifferentialPair q).1) (U := ⊤)
  let e := (schemeDifferentialPair_etaleComparison p q k
    (𝟙 W) (Category.comp_id _).symm).exists.choose
  let M := etaleModuleRealization A V eV.hom (schemeDifferentialPair p).1
    (schemeDifferentialPair_isQuasicoherent p)
  letI : Module (globalFunctions T.object.V.obj) (M.val.obj (op T)) :=
    (M.val.obj (op T)).isModule
  let θ₀ : globalFunctions T.object.V.obj →+* Γ(T.U, ⊤) :=
    (representedGlobalSectionsEvaluation T.U).toRingHom.comp
      (globalFunctionsMap T.chart.inv.hom)
  let θ₁ : Γ(T.U, ⊤) →+* globalFunctions T.object.V.obj :=
    (globalFunctionsMap T.chart.hom.hom).comp
      (representedGlobalSectionsEvaluation T.U).symm.toRingHom
  have hchart₁ : T.chart.hom.hom ≫ T.chart.inv.hom = 𝟙 _ :=
    congrArg InducedCategory.Hom.hom T.chart.hom_inv_id
  have hchart₂ : T.chart.inv.hom ≫ T.chart.hom.hom = 𝟙 _ :=
    congrArg InducedCategory.Hom.hom T.chart.inv_hom_id
  have hθ₁ : ∀ a, θ₁ (θ₀ a) = a := by
    intro a
    change globalFunctionsMap T.chart.hom.hom
      ((representedGlobalSectionsEvaluation T.U).symm
        (representedGlobalSectionsEvaluation T.U (globalFunctionsMap T.chart.inv.hom a))) = a
    have heval := (representedGlobalSectionsEvaluation T.U).symm_apply_apply
      (globalFunctionsMap T.chart.inv.hom a)
    rw [heval]
    calc
      globalFunctionsMap T.chart.hom.hom (globalFunctionsMap T.chart.inv.hom a) =
          globalFunctionsMap (T.chart.hom.hom ≫ T.chart.inv.hom) a :=
        globalFunctionsMap_comp_apply T.chart.hom.hom T.chart.inv.hom a
      _ = a := by rw [hchart₁, globalFunctionsMap_id_apply]
  have hθ₂ : ∀ a, θ₀ (θ₁ a) = a := by
    intro a
    change representedGlobalSectionsEvaluation T.U
      (globalFunctionsMap T.chart.inv.hom
        (globalFunctionsMap T.chart.hom.hom
          ((representedGlobalSectionsEvaluation T.U).symm a))) = a
    calc
      representedGlobalSectionsEvaluation T.U
          (globalFunctionsMap T.chart.inv.hom
            (globalFunctionsMap T.chart.hom.hom
              ((representedGlobalSectionsEvaluation T.U).symm a))) =
          representedGlobalSectionsEvaluation T.U
            (globalFunctionsMap (T.chart.inv.hom ≫ T.chart.hom.hom)
              ((representedGlobalSectionsEvaluation T.U).symm a)) :=
        congrArg (representedGlobalSectionsEvaluation T.U)
          (globalFunctionsMap_comp_apply T.chart.inv.hom T.chart.hom.hom
            ((representedGlobalSectionsEvaluation T.U).symm a))
      _ = representedGlobalSectionsEvaluation T.U
          ((representedGlobalSectionsEvaluation T.U).symm a) := by
        rw [hchart₂]
        exact congrArg (representedGlobalSectionsEvaluation T.U)
          (globalFunctionsMap_id_apply ((representedGlobalSectionsEvaluation T.U).symm a))
      _ = a := (representedGlobalSectionsEvaluation T.U).apply_symm_apply a
  have hθ : Function.Bijective θ₀ := by
    constructor
    · intro a b hab
      have h := congrArg θ₁ hab
      rw [hθ₁ a, hθ₁ b] at h
      exact h
    · intro a
      exact ⟨θ₁ a, hθ₂ a⟩
  let θ : globalFunctions T.object.V.obj ≃+* Γ(T.U, ⊤) := RingEquiv.ofBijective θ₀ hθ
  let L := Stacks.AlgebraicGeometry.Scheme.Modules.sectionsLinearEquivOfIso e.symm ⊤
  let F : Γ((schemeDifferentialPair q).1, ⊤) →
      M.val.obj (op T) := fun x => ULift.up (L x)
  have hspan := schemeDifferentialPair_span_range_d_eq_top q
  have hzero : F 0 = 0 := by
    apply ULift.ext
    exact L.map_zero
  have hadd : ∀ x y, F (x + y) = F x + F y := by
    intro x y
    apply ULift.ext
    exact L.map_add x y
  have hsmul : ∀ r x, F (r • x) = θ.symm r • F x := by
    intro r x
    letI : Module (globalFunctions T.object.V.obj)
        (Γ((Scheme.Modules.pullback k).obj (schemeDifferentialPair p).1, ⊤)) :=
      (chartRealizationFibre A V eV.hom (schemeDifferentialPair p).1
        (schemeDifferentialPair_isQuasicoherent p) (op T)).isModule
    apply ULift.ext
    change L (r • x) = θ.symm r • L x
    rw [L.map_smul]
    have hchart := chartRealizationFibre_smul A V eV.hom (schemeDifferentialPair p).1
      (schemeDifferentialPair_isQuasicoherent p) (op T) (θ.symm r) (L x)
    have hr : representedGlobalSectionsEvaluation T.U
        (globalFunctionsMap T.chart.inv.hom (θ.symm r)) = r := by
      change θ (θ.symm r) = r
      exact θ.apply_symm_apply r
    rw [hr] at hchart
    exact hchart.symm
  have hsurj : Function.Surjective F := by
    intro y
    refine ⟨L.symm y.down, ?_⟩
    apply ULift.ext
    exact L.apply_symm_apply _
  have htransfer :
      Submodule.span (globalFunctions T.object.V.obj)
        (Set.range fun x => F ((schemeDifferentialPair q).2.d x)) = ⊤ :=
    Stacks.AlgebraicGeometry.ProjectiveBundleVanishing.span_range_eq_top_of_semilinear_surjective
      θ.symm F hzero hadd hsmul hsurj (schemeDifferentialPair q).2.d hspan
  have hgen : ∀ a : globalFunctions T.object.V.obj,
      ordinaryChartDerivationValue eV p T hk a =
          F ((schemeDifferentialPair q).2.d (θ a)) := by
    intro a
    rw [ordinaryChartDerivationValue_def]
    change ULift.up ((e.inv.app ⊤) ((schemeDifferentialPair q).2.d (θ₀ a))) =
      ULift.up (L ((schemeDifferentialPair q).2.d (θ₀ a)))
    exact congrArg ULift.up
      (Stacks.AlgebraicGeometry.Scheme.Modules.sectionsLinearEquivOfIso_apply
        e.symm ⊤ _).symm
  have hrange :
      Set.range (fun a : globalFunctions T.object.V.obj =>
        ordinaryChartDerivationValue eV p T hk a) =
      Set.range (fun x => F ((schemeDifferentialPair q).2.d x)) := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨θ a, (hgen a).symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨θ.symm x, ?_⟩
      change ordinaryChartDerivationValue eV p T hk (θ.symm x) =
        F ((schemeDifferentialPair q).2.d x)
      rw [hgen, θ.apply_symm_apply]
  rw [hrange]
  exact htransfer

end HodgeAtoms.Stack
