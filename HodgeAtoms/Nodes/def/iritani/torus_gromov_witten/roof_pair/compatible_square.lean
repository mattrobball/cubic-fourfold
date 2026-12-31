module

public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_presentation_independence
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.bf_cone_flat_base_change_witness
import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Flat base change of the virtual class only requires equality of the
virtual ranks of the two global presentations. -/
theorem behrendFantechiVirtualClass_eq_flatPullback_of_compatible_square
    {K : Type} [Field K]
    {X X' B B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ s₁ s₀ s : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B')
    (g : StackOver.Hom X' X) (i : StackOver.Hom B' B)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ i.left)
    (square : TwoCartesianSquare p.left i.left)
    (apex : square.apex = X'.X.toSchPseudofunctor)
    (first : HEq square.fst g.left) (second : HEq square.snd p'.left)
    (comm : HEq square.comm e)
    (baseFlat : IsRepresentableWith (HoldsViaSome @Flat) i.left)
    (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left s)
    (degree : b + s = b')
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (E' : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
    (compatible : E.IsBaseChangeCompatible E' g.left i.left e)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀) (hE' : BehrendFantechiConeWitness (E := E') hX' hB' p' s₁ s₀)
    (hd : (r₀ : ℤ) - r₁ = (s₀ : ℤ) - s₁) :
    rationalChowReindex (X := X'.X) (show b + (r₀ : ℤ) - r₁ + s = b' + s₀ - s₁ by omega)
      (rationalChowFlatPullback hX' hX g flat s pure _ (behrendFantechiVirtualClass hX hB p E hE)) =
      behrendFantechiVirtualClass hX' hB' p' E' hE' := by
  obtain ⟨_, F, w, _, _, compat, -⟩ :=
    bfConeFlatBaseChangeWitness hX hX' hB hB' p p' g i e square apex first second comm
      baseFlat E hE.geometry E'.presentation
  have hv := behrendFantechiVirtualClass_flatBaseChange hX hX' hB hB' p p' g i e
    square apex first second comm baseFlat flat pure degree E F compat hE w
  obtain ⟨cF, hF⟩ := compat
  obtain ⟨cE, hEeq⟩ := compatible
  rw [← rationalChowReindex_trans (X := X'.X)
    (show b + (r₀ : ℤ) - r₁ + s = b' + r₀ - r₁ by omega)
    (show b' + (r₀ : ℤ) - r₁ = b' + s₀ - s₁ by omega), hv]
  refine behrendFantechiVirtualClass_presentationIndependence hX' hB' p' F E' w hE'
    (cF.symm ≪≫ cE) ?_ hd
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hEeq, Iso.inv_comp_eq,
    ← Category.assoc, hF, Category.assoc]
  exact congrArg (_ ≫ ·) (relativeDmCotangentDescent_comp_identitySquareIso hX.1 hX'.1 hB.1 hB'.1
    p.left p'.left g.left i.left e E.presentation F.presentation E'.presentation).symm

end HodgeAtoms.Stack
