module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.abelian_chart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.abelian_chart_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictEtaleCohomologyToSchemeCharts
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictEtaleCohomologyToSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.inverse_image_cohomology

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

universe u

/-- The fixed-source cohomology class agrees with the cohomological pullback along the
comparison of constant integer sheaves, the module-to-abelian comparison, the coefficient
comparison, and the restriction to the scheme-chart site. -/
theorem dmCohomClassInFixedSource_abelian
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (v : StackInGroupoids.Hom (ofAlgSpace X) P)
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T)
    {F : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
      AddCommGrpCat.{u + 1}}
    (e : (SheafOfModules.toSheaf
        (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
          Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat)).obj
      (dmTensorCoefficientOnSchemeCharts hY hT hP f π X v A J) ≅ F) :
    let hX := algebraicSpace_isDeligneMumford X
    let RP := structureSheafCommRing P.toSchPseudofunctor
    let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism v hP hX
    let fφ := φ.geometric
    let g : Stacks.MorphismOfTopoi
        (Sheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor) (Type (u + 1)))
        (Sheaf (etaleTopology P.toSchPseudofunctor) (Type (u + 1))) :=
      ⟨fφ.R, fφ.L, fφ.adj, fφ.preservesFiniteLimits⟩
    let Z := AddCommGrpCat.of (ULift.{u + 1} ℤ)
    let ZP := (constantSheaf (etaleTopology P.toSchPseudofunctor)
      AddCommGrpCat.{u + 1}).obj Z
    let ZX := (constantSheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
      AddCommGrpCat.{u + 1}).obj Z
    let G := Stacks.CategoryTheory.Sites.abelianInverseImage g
    letI : G.Additive := G.additive_of_preserves_binary_products
    let U := SheafOfModules.toSheaf (ringCatSheaf RP)
    let V := SheafOfModules.toSheaf (ringCatSheaf RX)
    let VX := sheafCompose (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
      (forget AddCommGrpCat.{u + 1})
    let sP := (constantZGenerator_exists
      (etaleTopology P.toSchPseudofunctor)).choose
    let sX := (constantZGenerator_exists
      (etaleTopology (ofAlgSpace X).toSchPseudofunctor)).choose
    let M := dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J
    letI : HasExt.{u + 1} (Sheaf (etaleTopology P.toSchPseudofunctor)
      AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    letI : HasExt.{u + 1} (Sheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
      AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    letI := schemeChartsDense X
    let R : Sheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
        AddCommGrpCat.{u + 1} ⥤
        Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
        AddCommGrpCat.{u + 1} :=
      (inducedFunctor (fun Q : SchemeChartEtaleObjectData
          (ofAlgSpace X).toSchPseudofunctor => Q.object)).sheafPushforwardContinuous
        AddCommGrpCat.{u + 1}
        (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
        (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
    letI : R.Additive := R.additive_of_preserves_binary_products
    let kX := (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility
      (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
      (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
      (inducedFunctor (fun Q : SchemeChartEtaleObjectData
        (ofAlgSpace X).toSchPseudofunctor => Q.object))
      AddCommGrpCat.{u + 1}).hom.app ((Functor.const _).obj Z)
    letI : HasExt.{u + 1} (Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
      AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    ∀ (t : 𝟙_ (Sheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
        (Type (u + 1))) ⟶
        g.inverseImage.obj (𝟙_ (Sheaf (etaleTopology P.toSchPseudofunctor)
          (Type (u + 1))))),
      ∃ (k : ZX ⟶ G.obj ZP)
        (b : U ⋙ G ⟶ modulePullback RP RX φ ⋙ V),
        sX ≫ VX.map k = t ≫ g.inverseImage.map sP ∧
        (∀ M', VX.map (b.app M') = modulePullbackUnitUnderlyingMap φ M') ∧
        ∀ (n : ℕ) (x : dmCohomGroup hY hT hP f π A J n),
          dmCohomClassInFixedSource hY hT hP f π X v A J e n x =
            Sheaf.H.map (R.map (b.app M) ≫ e.hom) n
              (Sheaf.H.pullback (G ⋙ R) (kX ≫ R.map k) (U.obj M) n
                (moduleSheafCohomologyComparison (ringCatSheaf RP) M n
                  ((etaleDerivedTensorUnitIso P).inv ≫ x))) := by
  refine fun t => Exists.elim (dmCohomGroupToSchemeCharts_abelian hY hT hP f π X v A J t)
    fun k h1 => Exists.elim h1 fun b h2 => ⟨k, b, h2.1, h2.2.1, fun n x => ?_⟩
  let hX := algebraicSpace_isDeligneMumford X
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism v hP hX
  let fφ := φ.geometric
  let g : Stacks.MorphismOfTopoi
      (Sheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor) (Type (u + 1)))
      (Sheaf (etaleTopology P.toSchPseudofunctor) (Type (u + 1))) :=
    ⟨fφ.R, fφ.L, fφ.adj, fφ.preservesFiniteLimits⟩
  let G := Stacks.CategoryTheory.Sites.abelianInverseImage g
  let _ : G.Additive := G.additive_of_preserves_binary_products
  let _ := schemeChartsDense X
  let R := (inducedFunctor (fun Q : SchemeChartEtaleObjectData
      (ofAlgSpace X).toSchPseudofunctor => Q.object)).sheafPushforwardContinuous
    AddCommGrpCat.{u + 1}
    (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
    (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
  let _ : R.Additive := R.additive_of_preserves_binary_products
  let Z := AddCommGrpCat.of (ULift.{u + 1} ℤ)
  let kX := (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility
    (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
    (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
    (inducedFunctor (fun Q : SchemeChartEtaleObjectData
      (ofAlgSpace X).toSchPseudofunctor => Q.object))
    AddCommGrpCat.{u + 1}).hom.app ((Functor.const _).obj Z)
  let M := dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J
  exact sheafCohomology_pullback_postcomp G R n k kX (b.app M) e.hom id
    (moduleSheafCohomologyComparison (ringCatSheaf RP) M n
      ((etaleDerivedTensorUnitIso P).inv ≫ x)) _ _
    (congrArg (Sheaf.H.map e.hom n) (h2.2.2 n x)) rfl

end HodgeAtoms.Stack
