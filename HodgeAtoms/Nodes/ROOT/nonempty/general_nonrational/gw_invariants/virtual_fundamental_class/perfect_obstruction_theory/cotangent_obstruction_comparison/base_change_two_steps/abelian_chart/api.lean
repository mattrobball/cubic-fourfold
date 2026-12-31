module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictEtaleCohomologyToSchemeCharts
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictEtaleCohomologyToSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.inverse_image_cohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso.api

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

universe u

/-- On the étale site of an algebraic space, the comparison
`dmCohomGroupToSchemeCharts` of a class is computed by pulling the class back along
a chosen comparison from the constant integers and by the chosen comparison of
underlying abelian sheaves, then restricting the result to the scheme-chart site. -/
theorem dmCohomGroupToSchemeCharts_abelian
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (v : StackInGroupoids.Hom (ofAlgSpace X) P)
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T) :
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
    ∀ (t : 𝟙_ (Sheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
        (Type (u + 1))) ⟶
        g.inverseImage.obj (𝟙_ (Sheaf (etaleTopology P.toSchPseudofunctor)
          (Type (u + 1))))),
      ∃ (k : ZX ⟶ G.obj ZP)
        (b : U ⋙ G ⟶ modulePullback RP RX φ ⋙ V),
        sX ≫ VX.map k = t ≫ g.inverseImage.map sP ∧
        (∀ M', VX.map (b.app M') = modulePullbackUnitUnderlyingMap φ M') ∧
        ∀ (n : ℕ) (x : dmCohomGroup hY hT hP f π A J n),
          dmCohomGroupToSchemeCharts hY hT hP f π X v A J n x =
            restrictEtaleCohomologyToSchemeCharts X _ n
              (Sheaf.H.map (b.app M) n
                (Sheaf.H.pullback G k (U.obj M) n
                  (moduleSheafCohomologyComparison (ringCatSheaf RP) M n
                    ((etaleDerivedTensorUnitIso P).inv ≫ x)))) := by
  intro hX RP RX φ fφ g Z ZP ZX G U V VX sP sX M t
  let : G.Additive := G.additive_of_preserves_binary_products
  obtain ⟨k, b, hk, hb, hformula⟩ :=
    moduleSheafCohomologyComparison_inverseImage (R := RP) (S := RX) (φ := φ) t
  refine ⟨k, b, hk, hb, ?_⟩
  intro n x
  dsimp only [dmCohomGroupToSchemeCharts]
  rw [etaleDerivedTensorUnitIso_eq P, etaleDerivedTensorUnitIso_eq (ofAlgSpace X)]
  exact congrArg (fun z => restrictEtaleCohomologyToSchemeCharts X _ n z)
    (hformula M n x)

end HodgeAtoms.Stack
