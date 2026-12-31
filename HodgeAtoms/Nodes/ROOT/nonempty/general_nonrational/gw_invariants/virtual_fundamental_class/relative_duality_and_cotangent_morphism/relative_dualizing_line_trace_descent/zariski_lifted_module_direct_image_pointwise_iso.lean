module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

private lemma sheaf_pushforward_mu_app_eq_pair
    {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    [Limits.PreservesFiniteProducts (F.sheafPushforwardContinuous (Type (u + 1)) J K)]
    (X : Sheaf K (Type (u + 1))) (U : Cᵒᵖ)
    (x y : X.obj.obj (F.op.obj U)) :
    let R := F.sheafPushforwardContinuous (Type (u + 1)) J K
    letI : BraidedCategory (Sheaf J (Type (u + 1))) :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : BraidedCategory (Sheaf K (Type (u + 1))) :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : R.Braided := Functor.Braided.ofChosenFiniteProducts R
    (Functor.LaxMonoidal.μ R X X).hom.app U (x, y) = (x, y) := by
  let R := F.sheafPushforwardContinuous (Type (u + 1)) J K
  let : BraidedCategory (Sheaf J (Type (u + 1))) :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : BraidedCategory (Sheaf K (Type (u + 1))) :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : R.Braided := Functor.Braided.ofChosenFiniteProducts R
  have h1 : Functor.LaxMonoidal.μ R X X ≫ R.map (CartesianMonoidalCategory.fst X X) =
      CartesianMonoidalCategory.fst (R.obj X) (R.obj X) := by
    simp
  have h2 : Functor.LaxMonoidal.μ R X X ≫ R.map (CartesianMonoidalCategory.snd X X) =
      CartesianMonoidalCategory.snd (R.obj X) (R.obj X) := by
    simp
  have hfst := ConcreteCategory.congr_hom (CC := fun A => A)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h1) U) (x, y)
  have hsnd := ConcreteCategory.congr_hom (CC := fun A => A)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h2) U) (x, y)
  exact Prod.ext hfst hsnd

/-- On each lifted open, the two direct-image module section types are equivalent by the
identity on their common native section type. -/
@[blueprint "zariski_lifted_module_direct_image_pointwise_iso"]
theorem zariskiLiftedModuleDirectImage_pointwise_iso {X S : Scheme.{u}} (f : X ⟶ S) :
    ∀ (M : X.Modules) (U : (AsSmall.{u+1} S.Opens)ᵒᵖ),
      ∃ e : ((forget₂ (ModuleCat ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} S).1).obj.obj U)) Ab).obj
          (((nativeZariskiSheafLift X ⋙
              moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).obj M).val.obj U)) ≃+
        ((forget₂ (ModuleCat ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} S).1).obj.obj U)) Ab).obj
          (((Scheme.Modules.pushforward f ⋙ nativeZariskiSheafLift S).obj M).val.obj U)),
        ∀ x, HEq (e x) x := by
  intro M U
  let eCarrier :
      (((nativeZariskiSheafLift X ⋙
          moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).obj M).val.obj U) ≃
        (((Scheme.Modules.pushforward f ⋙ nativeZariskiSheafLift S).obj M).val.obj U) :=
    Equiv.refl _
  have he : ∀ x, HEq (eCarrier x) x := by
    intro x
    exact HEq.rfl
  let e :
      ((forget₂ (ModuleCat ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} S).1).obj.obj U)) Ab).obj
        (((nativeZariskiSheafLift X ⋙
            moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).obj M).val.obj U)) ≃+
        ((forget₂ (ModuleCat ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} S).1).obj.obj U)) Ab).obj
          (((Scheme.Modules.pushforward f ⋙ nativeZariskiSheafLift S).obj M).val.obj U)) :=
    { toEquiv := eCarrier
      map_add' := fun x y => by
        let φ := zariskiLiftedRingedToposMorphism.{u, u + 1} f
        let XM := (SheafOfModules.toSheaf _ ⋙
          sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj ((nativeZariskiSheafLift X).obj M)
        let eS : S.Opens ≌ AsSmall.{u + 1} S.Opens := AsSmall.equiv
        let eX : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
        let JS := Opens.grothendieckTopology S
        let JX := Opens.grothendieckTopology X
        let J := eS.inverse.inducedTopology JS
        let K := eX.inverse.inducedTopology JX
        let G := Opens.map f.base ⋙ eX.functor
        have : G.IsContinuous JS K := Functor.isContinuous_comp _ _ JS JX K
        let F := eS.inverse ⋙ G
        have : F.IsContinuous J K := Functor.isContinuous_comp _ _ J JS K
        let : Limits.PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
          φ.geometric.adj.rightAdjoint_preservesLimits
        let : Limits.PreservesFiniteProducts φ.geometric.R := inferInstance
        let : BraidedCategory (Sheaf J (Type (u + 1))) :=
          BraidedCategory.ofCartesianMonoidalCategory
        let : BraidedCategory (Sheaf K (Type (u + 1))) :=
          BraidedCategory.ofCartesianMonoidalCategory
        let : φ.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts φ.geometric.R
        have hpair : (Functor.LaxMonoidal.μ φ.geometric.R XM XM).hom.app U (x, y) = (x, y) :=
          sheaf_pushforward_mu_app_eq_pair F XM U x y
        change (moduleSheafAdditiveObject (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
            ((nativeZariskiSheafLift X).obj M)).add.hom.app _
            ((Functor.LaxMonoidal.μ φ.geometric.R XM XM).hom.app U (x, y)) = _
        rw [hpair]
        rfl }
  exact ⟨e, he⟩

end HodgeAtoms.SchemeEtaleZariski
