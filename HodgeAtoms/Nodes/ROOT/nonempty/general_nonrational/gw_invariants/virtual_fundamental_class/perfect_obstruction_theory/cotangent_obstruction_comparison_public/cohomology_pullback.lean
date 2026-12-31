module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.moduleSheafCohomologyComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.ringed_single_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.single_class_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.exact_ext_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.comparison_generator.api
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf CategoryTheory.Functor
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

open CategoryTheory.Abelian
universe w

/-- Change of ringed topos for the sheaf class of a derived module morphism.
The unit comparison is tested only on the integral section one. -/
@[blueprint "HodgeAtoms.Stack.moduleSheafCohomologyComparison_pullback"]
theorem moduleSheafCohomologyComparison_pullback
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (G : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w})
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    letI : HasExt.{w} (Sheaf J AddCommGrpCat.{w}) := hasExt_of_enoughInjectives _
    letI : HasExt.{w} (Sheaf K AddCommGrpCat.{w}) := hasExt_of_enoughInjectives _
    let X := SheafOfModules.unit (ringCatSheaf R)
    let Y := SheafOfModules.unit (ringCatSheaf S)
    let F := modulePullback R S φ
    let L := ringedToposTotalLeftPullback R S φ
    let U := SheafOfModules.toSheaf (ringCatSheaf R)
    let V := SheafOfModules.toSheaf (ringCatSheaf S)
    let Z := AddCommGrpCat.of (ULift.{w} ℤ)
    let A := (constantSheaf J AddCommGrpCat.{w}).obj Z
    let B := (constantSheaf K AddCommGrpCat.{w}).obj Z
    ∀ (k : B ⟶ G.obj A) (b : U ⋙ G ⟶ F ⋙ V)
      (e : Y ≅ F.obj X)
      (l : (DerivedCategory.singleFunctor _ 0).obj Y ≅
        L.obj ((DerivedCategory.singleFunctor _ 0).obj X)),
      l.hom ≫ ringedToposSinglePullbackComparison φ 0 X =
        (DerivedCategory.singleFunctor _ 0).map e.hom →
      (∀ (a : A ⟶ U.obj X) (d : B ⟶ V.obj Y),
        (∀ W, (((sheafificationAdjunction J AddCommGrpCat.{w}).homEquiv
          ((Functor.const Cᵒᵖ).obj Z) _ a).app W) (ULift.up 1) = (1 : (ringCatSheaf R).obj.obj W)) →
        (∀ W, (((sheafificationAdjunction K AddCommGrpCat.{w}).homEquiv
          ((Functor.const Dᵒᵖ).obj Z) _ d).app W) (ULift.up 1) = (1 : (ringCatSheaf S).obj.obj W)) →
        k ≫ G.map a ≫ b.app X = d ≫ V.map e.hom) →
      ∀ (M : SheafOfModules.{w} (ringCatSheaf R)) (n : ℕ)
        (x : (DerivedCategory.singleFunctor _ 0).obj X ⟶
          (DerivedCategory.singleFunctor _ (-(n : ℤ))).obj M),
      moduleSheafCohomologyComparison (ringCatSheaf S) (F.obj M) n
        (l.hom ≫ L.map x ≫ ringedToposSinglePullbackComparison φ (-(n : ℤ)) M) =
      Sheaf.H.map (b.app M) n (Sheaf.H.pullback G k (U.obj M) n
        (moduleSheafCohomologyComparison (ringCatSheaf R) M n x)) := by
  let : HasExt.{w} (Sheaf J AddCommGrpCat.{w}) := hasExt_of_enoughInjectives _
  let : HasExt.{w} (Sheaf K AddCommGrpCat.{w}) := hasExt_of_enoughInjectives _
  let : HasDerivedCategory.{w+1} (Sheaf J AddCommGrpCat.{w}) := HasDerivedCategory.standard _
  let : HasDerivedCategory.{w+1} (Sheaf K AddCommGrpCat.{w}) := HasDerivedCategory.standard _
  intro X Y F L U V Z A B k b e l hl hu M n x
  obtain ⟨a, ha, hR⟩ := moduleSheafCohomologyComparison_generator (ringCatSheaf R)
  obtain ⟨d, hd, hS⟩ := moduleSheafCohomologyComparison_generator (ringCatSheaf S)
  obtain ⟨θ, hθ⟩ := ringedToposComparison_on_singles R S φ U V G b
  have ht := singleComparison_class_transfer U V G F b k a d e (hu a d ha hd)
    L l (ringedToposSinglePullbackComparison φ) hl θ hθ (-(n : ℤ)) M x
  rw [hS, hR, Sheaf.H.map_apply, Sheaf.H.pullback_apply]
  apply Ext.homEquiv.injective
  rw [Equiv.apply_symm_apply, ht]
  symm
  have h := mapExactFunctor_single_component G k (b.app M) n
    ((DerivedCategory.singleFunctor _ 0).map a ≫
      (U.mapDerivedCategorySingleFunctor 0).inv.app X ≫ U.mapDerivedCategory.map x ≫
      (U.mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app M)

  simp only [Category.assoc] at h ⊢
  exact h

end HodgeAtoms.Stack
