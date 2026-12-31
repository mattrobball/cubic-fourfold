module

public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_presentation_independence
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.cone_equiv

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Compatible theories along a flat, pure-relative-dimension-zero fibrewise equivalence
have corresponding virtual classes: the class of the descended theory on `X'` is the
reindexed flat pullback of the class on `X`. -/
theorem behrendFantechiVirtualClass_eq_flatPullback_of_compatible
    {K : Type} [Field K] {X X' B : StackOver (Spec (CommRingCat.of K))}
    {b : ℤ} {r₁ r₀ s₁ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B)
    (g : StackOver.Hom X' X) (hg : g.left.IsFiberwiseEquiv)
    (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left 0)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      p'.left ≫ (𝟙 B.X : StackInGroupoids.Hom B.X B.X))
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (E' : RelativePerfectObstructionTheory p'.left hX'.1 hB.1)
    (compatible : E.IsBaseChangeCompatible E' g.left (𝟙 B.X) e)
    (w : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (w' : BehrendFantechiConeWitness (E := E') hX' hB p' s₁ s₀)
    (hd : b + (r₀ : ℤ) - r₁ = b + (s₀ : ℤ) - s₁) :
    behrendFantechiVirtualClass hX' hB p' E' w' =
      rationalChowReindex (X := X'.X) hd (rationalChowReindex (X := X'.X) (Int.add_zero _)
        (rationalChowFlatPullback hX' hX g flat 0 pure _
          (behrendFantechiVirtualClass hX hB p E w))) := by
  obtain ⟨F, v, ⟨cF, hF⟩, hv⟩ :=
    behrendFantechiVirtualClass_equiv hX hX' hB p p' g hg flat pure e E w
  obtain ⟨cE, hE⟩ := compatible
  rw [hv]
  refine (behrendFantechiVirtualClass_presentationIndependence hX' hB p' F E' v w'
    (cF.symm ≪≫ cE) ?_ (by omega)).symm
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hE, Iso.inv_comp_eq,
    ← Category.assoc, hF, Category.assoc]
  exact congrArg (_ ≫ ·) (relativeDmCotangentDescent_comp_identitySquareIso hX.1 hX'.1 hB.1 hB.1
    p.left p'.left g.left (𝟙 _) e E.presentation F.presentation E'.presentation).symm

end HodgeAtoms.Stack

