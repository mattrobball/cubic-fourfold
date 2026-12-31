module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePresheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_presheaf_of_tensor.big_site_tensor_comparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_presheaf_of_tensor.etale_restrict_tensor_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.SectionwiseLocallyQuasiIso
import StacksFrontier.CategoryTheory.Sites.Cohomology.LocalQuasiIso

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- After sheafification, the étale restriction presheaf of the tensor product of two Cartesian
finite locally free modules on a stack is isomorphic to the sheafification of the sectionwise
tensor product of their étale restriction presheaves. The isomorphism is stated over any sheaf
of rings `S` on the small étale site whose underlying presheaf of rings is isomorphic to the
ring-valued structure presheaf, after transporting scalars along that isomorphism and
sheafifying along the identity of `S`: sheafification commutes with transport of scalars along
an isomorphism, so this is the same comparison over the structure presheaf itself. (Before
sheafification the comparison is false in general: sections over a nonaffine étale object do
not commute with tensor products.) -/
@[blueprint "etale_presheaf_of_tensor"]
theorem stackFiniteLocallyFree_etalePresheaf_tensor {Y : StackInGroupoids.{u}}
    (M N : StackFiniteLocallyFreeModule Y)
    {S : Sheaf (etaleTopology Y.toSchPseudofunctor) RingCat.{u + 1}}
    (γ : S.obj ≅ structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat.{u + 1}) :
    Nonempty ((PresheafOfModules.sheafification (𝟙 S.obj)).obj
        ((PresheafOfModules.restrictScalars γ.hom).obj
          (stackFiniteLocallyFree_etalePresheaf (stackFiniteLocallyFree_tensor M N).carrier)) ≅
      (PresheafOfModules.sheafification (𝟙 S.obj)).obj
        ((PresheafOfModules.restrictScalars γ.hom).obj
          (MonoidalCategory.tensorObj (stackFiniteLocallyFree_etalePresheaf M.carrier)
            (stackFiniteLocallyFree_etalePresheaf N.carrier)))) := by
  obtain ⟨c, hc⟩ := stackFiniteLocallyFree_bigSiteTensorComparison M N
  obtain ⟨d, hd⟩ := etaleRestrict_tensorComparison c hc
  let d' := (PresheafOfModules.restrictScalars γ.hom).map d
  let f := (PresheafOfModules.toPresheaf S.obj).map d'
  have hcover : Stacks.Sites.CoversByProperty
      (fun U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor => IsAffineEtaleObject U)
      (etaleTopology Y.toSchPseudofunctor) :=
    affineEtale_coversByProperty Y.toSchPseudofunctor
  have hf (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (hU : IsAffineEtaleObject U) : IsIso (f.app (op U)) := by
    have := hd U hU
    change IsIso (((ModuleCat.restrictScalars (γ.hom.app (op U)).hom) ⋙
      forget₂ _ AddCommGrpCat).map (d.app (op U)))
    infer_instance
  have : IsIso ((PresheafOfModules.sheafification (𝟙 S.obj)).map d') :=
    Stacks.Root.PresheafOfModules.isIso_sheafification_map_of_isLocallyBijective (𝟙 S.obj) d'
      (Stacks.Sites.isLocallyInjective_of_isIso_app hcover f hf)
      (Stacks.Sites.isLocallySurjective_of_isIso_app hcover f hf)
  exact ⟨(asIso ((PresheafOfModules.sheafification (𝟙 S.obj)).map d')).symm⟩

end HodgeAtoms.Stack
