module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image

@[expose] public section

open CategoryTheory

universe w

/-- For every morphism of ringed topoi, the existing module direct image functor is additive. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1"]
lemma Child1
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S) :
    (Sheaf.moduleDirectImage φ).Additive := by
  let : MonoidalCategory (Sheaf J (Type w)) :=
    SemiCartesianMonoidalCategory.toMonoidalCategory
  let : MonoidalCategory (Sheaf K (Type w)) :=
    SemiCartesianMonoidalCategory.toMonoidalCategory
  let f := φ.geometric
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : Limits.PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  let : Limits.PreservesFiniteProducts f.R := inferInstance
  let : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
  let under := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})
  refine ⟨fun {M N} g₁ g₂ => ?_⟩
  let XN := under.obj N
  let : AddGrpObj XN := Sheaf.moduleSheafAdditiveObject S N
  let : AddGrpObj (f.R.obj XN) := f.R.addGrpObjObj
  have hUnder : under.map (g₁ + g₂) =
      CartesianMonoidalCategory.lift (under.map g₁) (under.map g₂) ≫
        AddMonObj.add (X := XN) := by
    apply InducedCategory.hom_ext
    ext W z
    rfl
  have hPush : f.R.map (under.map (g₁ + g₂)) =
      CartesianMonoidalCategory.lift (f.R.map (under.map g₁)) (f.R.map (under.map g₂)) ≫
        AddMonObj.add (X := f.R.obj XN) := by
    rw [hUnder, Functor.map_comp, ← Functor.Monoidal.lift_μ_assoc]
    rfl
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have happ := ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hPush) V) x
  exact happ
