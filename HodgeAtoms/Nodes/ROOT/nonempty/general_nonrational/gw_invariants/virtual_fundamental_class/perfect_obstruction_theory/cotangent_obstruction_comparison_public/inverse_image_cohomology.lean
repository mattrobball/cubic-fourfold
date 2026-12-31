module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.cohomology_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.comparison_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.epsilon_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.epsilon_mate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.constant_z_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.module_pullback_abelian

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- Derived pullback of a class from the tensor unit agrees on abelian
cohomology with inverse image and the scalar-extension comparison. The
two comparison maps are specified on underlying sheaves of sets. -/
@[blueprint "HodgeAtoms.Stack.moduleSheafCohomologyComparison_inverseImage"]
theorem moduleSheafCohomologyComparison_inverseImage
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    letI := derived_monoidal_structure R
    letI := derived_monoidal_structure S
    letI : HasExt.{w} (Sheaf J AddCommGrpCat.{w}) := hasExt_of_enoughInjectives _
    letI : HasExt.{w} (Sheaf K AddCommGrpCat.{w}) := hasExt_of_enoughInjectives _
    let Q₀ := (DerivedCategory.quotientCompQhIso
      (SheafOfModules.{w} (ringCatSheaf R))).app
      (HomologicalComplex.tensorUnit (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let Q₁ := (DerivedCategory.quotientCompQhIso
      (SheafOfModules.{w} (ringCatSheaf S))).app
      (HomologicalComplex.tensorUnit (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
    let L := ringedToposTotalLeftPullback R S φ
    let F := modulePullback R S φ
    let ε := (pullback_symmetric_monoidal R S φ).toLaxMonoidal.ε
    let f := φ.geometric
    let g : Stacks.MorphismOfTopoi (Sheaf K (Type w)) (Sheaf J (Type w)) :=
      ⟨f.R, f.L, f.adj, f.preservesFiniteLimits⟩
    let Z := AddCommGrpCat.of (ULift.{w} ℤ)
    let ZJ := (constantSheaf J AddCommGrpCat.{w}).obj Z
    let ZK := (constantSheaf K AddCommGrpCat.{w}).obj Z
    let G := Stacks.CategoryTheory.Sites.abelianInverseImage g
    letI : G.Additive := G.additive_of_preserves_binary_products
    let U := SheafOfModules.toSheaf (ringCatSheaf R)
    let V := SheafOfModules.toSheaf (ringCatSheaf S)
    let VK := sheafCompose K (forget AddCommGrpCat.{w})
    let sJ := (constantZGenerator_exists J).choose
    let sK := (constantZGenerator_exists K).choose
    ∀ t : 𝟙_ (Sheaf K (Type w)) ⟶ g.inverseImage.obj (𝟙_ (Sheaf J (Type w))),
    ∃ (k : ZK ⟶ G.obj ZJ) (b : U ⋙ G ⟶ F ⋙ V),
      sK ≫ VK.map k = t ≫ g.inverseImage.map sJ ∧
      (∀ M, VK.map (b.app M) = modulePullbackUnitUnderlyingMap φ M) ∧
      ∀ (M : SheafOfModules.{w} (ringCatSheaf R)) (n : ℕ)
        (x : 𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) ⟶
          (DerivedCategory.singleFunctor _ (-(n : ℤ))).obj M),
      moduleSheafCohomologyComparison (ringCatSheaf S) (F.obj M) n
        (Q₁.inv ≫ ε ≫ L.map x ≫ ringedToposSinglePullbackComparison φ (-(n : ℤ)) M) =
      Sheaf.H.map (b.app M) n (Sheaf.H.pullback G k (U.obj M) n
        (moduleSheafCohomologyComparison (ringCatSheaf R) M n (Q₀.inv ≫ x))) := by
  let := derived_monoidal_structure R
  let := derived_monoidal_structure S
  let := (pullback_symmetric_monoidal R S φ).toMonoidal
  let : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  intro Q₀ Q₁ L F ε f g Z ZJ ZK G U V VK sJ sK t
  let : G.Additive := G.additive_of_preserves_binary_products
  obtain ⟨k, hk, _⟩ := abelianInverseImage_constantZ_comp g t
  obtain ⟨b, hb⟩ := modulePullback_abelianComparison φ
  refine ⟨k, b, hk, hb, ?_⟩
  intro M n x
  let e := Functor.Monoidal.εIso (modulePullback R S φ)
  let l := Q₁.symm ≪≫ Functor.Monoidal.εIso (ringedToposTotalLeftPullback R S φ) ≪≫ L.mapIso Q₀
  have hu := modulePullback_abelianComparison_with_sections φ e
    (modulePullback_εIso_mate R S φ) t k b hk hb
  have h := moduleSheafCohomologyComparison_pullback R S φ G k b e l
    (totalLeftPullback_ε_single R S φ) hu M n (Q₀.inv ≫ x)
  have heq : l.hom ≫ L.map (Q₀.inv ≫ x) = Q₁.inv ≫ ε ≫ L.map x := by
    change (Q₁.inv ≫ ε ≫ L.map Q₀.hom) ≫ _ = _
    rw [Category.assoc, Category.assoc, ← L.map_comp, Iso.hom_inv_id_assoc]
  rw [← Category.assoc l.hom, heq, Category.assoc, Category.assoc ε] at h
  exact h

end HodgeAtoms.Stack
