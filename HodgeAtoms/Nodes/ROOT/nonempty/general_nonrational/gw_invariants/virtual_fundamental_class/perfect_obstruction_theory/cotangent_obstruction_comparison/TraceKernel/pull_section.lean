module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.derived_pullback_unit_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

public section

namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option synthInstance.maxSize 512
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "S₀[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

/-- Pulling a degree-zero derived section back along a stack morphism and applying the single comparison gives the single of its ordinary module pullback, normalized by the tensor units. -/
theorem dmTraceKernel_pull_section
    {P X : StackInGroupoids.{0}} (hP : IsDeligneMumford P) (hX : IsDeligneMumford X)
    (r : StackInGroupoids.Hom X P) {M : DifferentialStackModules P}
    (σ : 𝟙_ (DifferentialStackModules P) ⟶ M) :
    let g := inducedEtaleRingedToposMorphism r hP hX
    let L := dmStackDerivedPullback r hP hX
    let F := modulePullback (Ret[P]) (Ret[X]) g
    letI := modulePullbackMonoidal (Ret[P]) (Ret[X]) g
    letI : L.Braided := pullback_symmetric_monoidal _ _ g
    (etaleDerivedTensorUnitIso X).inv ≫ ε L ≫
        L.map ((etaleDerivedTensorUnitIso P).hom ≫ (S₀[P]).map σ) ≫
        ringedToposSinglePullbackComparison g 0 M =
      (S₀[X]).map (ε F ≫ F.map σ) := by
  intro g L F
  letI := modulePullbackMonoidal (Ret[P]) (Ret[X]) g
  letI : L.Braided := pullback_symmetric_monoidal _ _ g
  have hu : ε L ≫ L.map (etaleDerivedTensorUnitIso P).hom ≫
      ringedToposSinglePullbackComparison g 0 (𝟙_ (DifferentialStackModules P)) ≫
      (S₀[X]).map (η F) = (etaleDerivedTensorUnitIso X).hom := by
    rw [etaleDerivedTensorUnitIso_eq, etaleDerivedTensorUnitIso_eq]
    exact totalPullback_unit_singleComparison g
  have hn : L.map ((S₀[P]).map σ) ≫ ringedToposSinglePullbackComparison g 0 M =
      ringedToposSinglePullbackComparison g 0 (𝟙_ (DifferentialStackModules P)) ≫
        (S₀[X]).map (F.map σ) := ringedToposSinglePullbackComparison_naturality g 0 σ
  rw [L.map_comp, Category.assoc, hn]
  apply (cancel_epi (etaleDerivedTensorUnitIso X).hom).mp
  rw [Iso.hom_inv_id_assoc, ← hu, (S₀[X]).map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc ((S₀[X]).map (η F)) ((S₀[X]).map (ε F)),
    ← (S₀[X]).map_comp, Functor.Monoidal.η_ε, (S₀[X]).map_id, Category.id_comp]

universe w
/-- Taking the value of a degree-zero cohomology class on a site object commutes with a Boolean choice of sign. -/
theorem dmTraceKernel_signed_ΓRes
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{w}] [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]
    [HasExt.{w} (Sheaf J AddCommGrpCat.{w})]
    (F : Sheaf J AddCommGrpCat.{w}) (V : Cᵒᵖ) (D : Sheaf.H F 0)
    (v : F.obj.obj V) (sign : Bool) :
    let read (x : Sheaf.H F 0) := F.ΓRes V (AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((constantSheafΓAdj J AddCommGrpCat.{w}).homEquiv _ F (Abelian.Ext.addEquiv₀ x)))
    read D = v → read (if sign then -D else D) = if sign then -v else v := by
  intro read h
  cases sign
  · exact h
  · let E := (constantSheafΓAdj J AddCommGrpCat.{w}).homAddEquiv
      (AddCommGrpCat.of (ULift.{w} ℤ)) F
    change F.ΓRes V (AddCommGrpCat.uliftZMultiplesAddEquiv _
      (E (Abelian.Ext.addEquiv₀ (-D)))) = -v
    rw [map_neg, map_neg, map_neg, map_neg]
    exact congrArg Neg.neg h

end HodgeAtoms.Stack
