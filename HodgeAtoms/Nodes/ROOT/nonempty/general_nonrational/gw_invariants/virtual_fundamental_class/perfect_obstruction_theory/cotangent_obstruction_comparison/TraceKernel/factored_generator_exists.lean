module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.inverse_factorization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.factored_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso

public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R A : Sheaf J CommRingCat.{u + 1}} {S T A' P : Sheaf K CommRingCat.{u + 1}}

open RingedToposMorphism in
/-- The isomorphism with the expected map of base rings can be chosen to act as
the identity on sections of inverse images of sheaves of sets. -/
theorem traceKernel_inverse_factorization_point
    (p : RingedToposMorphism R T)
    (c : (ringedInverseImage p.geometric).obj R ⟶ S)
    (β : S ⟶ T) (hβ : c ≫ β = p.structureMap)
    (a : (ringedInverseImage p.geometric).obj A ⟶ A') (b : A' ⟶ P) :
    let f : RingedToposMorphism R S := ⟨p.geometric, c⟩
    let g := ringedToposMorphismOfRingMap β
    ∃ σ : RingedToposMorphism.Iso p (f.comp g),
      a ≫ b = (inverseImageTwoMorphismComparison σ.toGeometricIso).hom.app A ≫
        (inverseImageCompositionComparison f.geometric g.geometric).hom.app A ≫
        (ringedInverseImage g.geometric).map a ≫
          (inverseImageIdentityComparison K).hom.app A' ≫ b ∧
      ∀ (Y : Sheaf J (Type (u + 1))) (U : D) (t : (p.geometric.L.obj Y).obj.obj (op U)),
        (σ.toGeometricIso.alpha.hom.app Y).hom.app (op U) t = t :=
  ⟨RingedToposMorphism.Iso.mk (geometricIsoFromInverseImage (f := p.geometric)
      (g := GeometricMorphism.comp p.geometric (GeometricMorphism.id K))
      (CategoryTheory.Functor.rightUnitor p.geometric.L).symm)
      ((traceKernel_inverse_right_map p.geometric c β).trans hβ),
    (traceKernel_inverse_right_map p.geometric a b).symm, fun _ _ _ => rfl⟩

open RingedToposMorphism in
/-- A morphism of ringed topoi whose structure map factors through `c` is
isomorphic to the morphism given by `c` followed by a change of structure sheaf.
The isomorphism can be chosen so that it induces the expected map of base rings
and so that the comparison of pullbacks preserves the pulled back sections. -/
theorem traceKernel_factored_generator
    (p : RingedToposMorphism R T)
    (c : (ringedInverseImage p.geometric).obj R ⟶ S)
    (β : S ⟶ T) (hβ : c ≫ β = p.structureMap)
    (a : (ringedInverseImage p.geometric).obj A ⟶ A') (b : A' ⟶ P) :
    let f : RingedToposMorphism R S := ⟨p.geometric, c⟩
    let g := ringedToposMorphismOfRingMap β
    ∃ σ : RingedToposMorphism.Iso p (f.comp g),
      a ≫ b = (inverseImageTwoMorphismComparison σ.toGeometricIso).hom.app A ≫
        (inverseImageCompositionComparison f.geometric g.geometric).hom.app A ≫
        (ringedInverseImage g.geometric).map a ≫
          (inverseImageIdentityComparison K).hom.app A' ≫ b ∧
      ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf R)) {V : C} {U : D}
        (t : (p.geometric.L.obj
          ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
        (x : M.val.obj (op V)),
        ((((modulePullbackDirectImageAdjunction S T g).homEquiv _ _)
          ((modulePullbackTwoIso σ).app M ≪≫ (modulePullbackCompIso f g).app M).inv).val.app
            (op U)).hom (modulePullbackPointValue f M t x) =
          modulePullbackPointValue p M t x := by
  dsimp only
  obtain ⟨σ, h₁, h₂⟩ := traceKernel_inverse_factorization_point p c β hβ a b
  exact ⟨σ, h₁, fun M {_ _} t x =>
    traceKernel_factored_generator_of_point p ⟨p.geometric, c⟩ β σ M t t (h₂ _ _ t) x⟩

end HodgeAtoms.Stack
