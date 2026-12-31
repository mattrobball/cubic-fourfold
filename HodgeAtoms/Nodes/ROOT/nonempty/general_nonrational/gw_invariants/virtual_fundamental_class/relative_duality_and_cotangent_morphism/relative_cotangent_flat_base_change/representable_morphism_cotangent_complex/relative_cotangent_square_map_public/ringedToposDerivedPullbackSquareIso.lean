module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open scoped Pseudofunctor.StrongTrans Bicategory

universe w u

section RingedSquare

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

set_option maxHeartbeats 1600000 in
include e in
/-- Transport successive derived pullbacks around an invertibly commuting square. -/
def ringedToposDerivedPullbackSquareIso :
    ringedToposTotalLeftPullback R R' h ⋙ ringedToposTotalLeftPullback R' S' f' ≅
      ringedToposTotalLeftPullback R S f ⋙ ringedToposTotalLeftPullback S S' g := by
  have hf := ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := R) (S := S) f
  have hf' := ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := R') (S := S') f'
  have hh := ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := R) (S := R') h
  have hg := ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := S) (S := S') g
  have hfg := ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := R) (S := S') (f.comp g)
  have hhf' := ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := R) (S := S') (h.comp f')
  letI := hf.choose
  letI := hf'.choose
  letI := hh.choose
  letI := hg.choose
  letI := hfg.choose
  letI := hhf'.choose
  letI := hf.choose_spec
  letI := hf'.choose_spec
  letI := hh.choose_spec
  letI := hg.choose_spec
  letI := hfg.choose_spec
  letI := hhf'.choose_spec
  exact (totalPullbackCompositionComparison h f').symm ≪≫
    (totalPullbackTwoMorphismComparison e).symm ≪≫ totalPullbackCompositionComparison f g

end RingedSquare

section DerivedMate

variable {C C' D D' E E' : Type w}
  [SmallCategory C] [SmallCategory C'] [SmallCategory D] [SmallCategory D']
  [SmallCategory E] [SmallCategory E']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
  {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
  {M : GrothendieckTopology E} {M' : GrothendieckTopology E'}
  {R : Sheaf J CommRingCat.{w}} {R' : Sheaf J' CommRingCat.{w}}
  {B : Sheaf K CommRingCat.{w}} {B' : Sheaf K' CommRingCat.{w}}
  {T : Sheaf M CommRingCat.{w}} {T' : Sheaf M' CommRingCat.{w}}
  (ε : RingedToposMorphism R B) (ε' : RingedToposMorphism R' B')
  (η : RingedToposMorphism R R') (p : RingedToposMorphism B B')
  (q : RingedToposMorphism T T')
  (F : RingedToposMorphism T B) (F' : RingedToposMorphism T' B')
  (e : RingedToposMorphism.Iso (ε.comp p) (η.comp ε'))
  (d : RingedToposMorphism.Iso (F.comp p) (q.comp F'))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]

set_option maxHeartbeats 1800000 in
include e d q in
/-- The comparison after derived direct image, obtained from the two commutative
squares of ringed topoi by composing with the counit and taking an adjoint mate. -/
def ringedToposCotangentDescendedMap :
    (ringedToposTotalLeftPullback R R' η).obj
      ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F)) ⟶
        (unboundedTotalDirectImage ε').obj (ringedToposCotangentComplex.{w} F') :=
  let A := (derivedPullbackDirectImageAdjunction.{w} R B ε).derivedAdj
  let A' := (derivedPullbackDirectImageAdjunction.{w} R' B' ε').derivedAdj
  let L := (unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F)
  let K := ringedToposCotangentComplex.{w} F
  let K' := ringedToposCotangentComplex.{w} F'
  let θ := ringedToposDerivedPullbackSquareIso.{w} ε ε' η p e
  let γ := ringedToposCotangentBaseChange.{w} F F' q p d
  (A'.homEquiv ((ringedToposTotalLeftPullback R R' η).obj L) K')
    (θ.hom.app L ≫ (ringedToposTotalLeftPullback B B' p).map (A.counit.app K) ≫ γ)



end DerivedMate

section StackSquare



end StackSquare

end HodgeAtoms.Stack
