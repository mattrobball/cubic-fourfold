module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.abelian_chart.api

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

universe u w

theorem sheafCohomology_pullback_postcomp
    {C D E : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {L : GrothendieckTopology E}
    [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
    [HasSheafify L AddCommGrpCat.{w}]
    [HasExt.{w} (Sheaf J AddCommGrpCat.{w})] [HasExt.{w} (Sheaf K AddCommGrpCat.{w})]
    [HasExt.{w} (Sheaf L AddCommGrpCat.{w})]
    (F : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w})
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf L AddCommGrpCat.{w})
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {N : Sheaf J AddCommGrpCat.{w}} {M : Sheaf K AddCommGrpCat.{w}}
    {P : Sheaf L AddCommGrpCat.{w}} {T : Type*} (n : ℕ)
    (a : (constantSheaf K AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶
      F.obj ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ))))
    (b : (constantSheaf L AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶
      G.obj ((constantSheaf K AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ))))
    (i : F.obj N ⟶ M) (j : G.obj M ⟶ P)
    (res : Sheaf.H P n → T) (z : Sheaf.H N n) (y : Sheaf.H M n) (x : T)
    (hx : x = res (Sheaf.H.map j n (Sheaf.H.pullback G b M n y)))
    (hy : y = Sheaf.H.map i n (Sheaf.H.pullback F a N n z)) :
    x = res (Sheaf.H.map (G.map i ≫ j) n
      (Sheaf.H.pullback (F ⋙ G) (b ≫ G.map a) N n z)) := by
  rw [hx, hy, Sheaf.H.pullback_naturality, Sheaf.H.pullback_comp_apply, Sheaf.H.map_comp_apply]

/-- Compute restriction to scheme charts for a class whose abelian comparison
is already given by a pullback with a coefficient map. -/
theorem dmCohomGroupToSchemeCharts_of_pullback
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (v : StackInGroupoids.Hom (ofAlgSpace X) P)
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T)
    {C : Type (u+1)} [Category.{u+1} C] {I : GrothendieckTopology C}
    [HasSheafify I AddCommGrpCat.{u+1}] [HasExt.{u+1} (Sheaf I AddCommGrpCat.{u+1})]
    (F : Sheaf I AddCommGrpCat.{u+1} ⥤
      Sheaf (etaleTopology P.toSchPseudofunctor) AddCommGrpCat.{u+1})
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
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
        ∀ (a : ZP ⟶ F.obj ((constantSheaf I AddCommGrpCat.{u+1}).obj Z))
          (N : Sheaf I AddCommGrpCat.{u+1}) (i : F.obj N ⟶ U.obj M)
          (n : ℕ) (z : Sheaf.H N n) (x : dmCohomGroup hY hT hP f π A J n),
          moduleSheafCohomologyComparison (ringCatSheaf RP) M n
            ((etaleDerivedTensorUnitIso P).inv ≫ x) =
              Sheaf.H.map i n (Sheaf.H.pullback F a N n z) →
          dmCohomGroupToSchemeCharts hY hT hP f π X v A J n x =
            restrictEtaleCohomologyToSchemeCharts X _ n
              (Sheaf.H.map (G.map i ≫ b.app M) n
                (Sheaf.H.pullback (F ⋙ G) (k ≫ G.map a) N n z)) := by
  intro hX RP RX φ fφ g Z ZP ZX G U V VX sP sX M t
  let : G.Additive := G.additive_of_preserves_binary_products
  obtain ⟨k, b, hk, hb, hr⟩ := dmCohomGroupToSchemeCharts_abelian hY hT hP f π X v A J t
  refine ⟨k, b, hk, hb, fun a N i n z x hx => ?_⟩
  exact sheafCohomology_pullback_postcomp F G n a k i (b.app M)
    (restrictEtaleCohomologyToSchemeCharts X _ n) z _ _ (hr n x) hx

end HodgeAtoms.Stack
