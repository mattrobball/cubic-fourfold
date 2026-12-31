module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence
import StacksFrontier.CategoryTheory.Sites.Glueing.AbsoluteGlueingAnySite
import StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous
import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoverDenseSheafifyLocal

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Representability over each slice gives the sheaf property on a sieve of tests. -/
theorem contact_slice_sheaf
    {X : StackInGroupoids.{0}}
    (P : ObjectProperty X.toSchPseudofunctor.CoGrothendieck)
    (stable : ∀ ⦃x y⦄, (x ⟶ y) → P y → P x)
    (r : ℕ)
    (N : PresheafOfModules.{0} (P.ι.op ⋙ (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj))
    (chart : ∀ (y : X.toSchPseudofunctor.CoGrothendieck) (hy : P y),
      ∃ L : FiniteLocallyFreeSheaf y.base, (∀ s, L.rank s = r) ∧
        Nonempty ((PresheafOfModules.pushforward₀
          (P.lift (Over.forget y) (fun z => stable z.hom hy)) _).obj N ≅
          (PresheafOfModules.pushforward₀ (Over.post
            (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := y)) _).obj
              L.obj.bigPresheaf)) :
    Presheaf.IsSheaf (P.ι.inducedTopology
      ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology)) N.presheaf := by
  let B := Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor
  let K := B.restrictedTopology Scheme.fppfTopology
  let J := P.ι.inducedTopology K
  have : ∀ T : Scheme.{0}, IsGroupoid (X.toSchPseudofunctor.obj ⟨op T⟩) := X.isGroupoid
  have : B.IsContinuous K Scheme.fppfTopology :=
    cotangentForget_isContinuous_restricted X.toSchPseudofunctor _
  have : P.ι.IsContinuous J K := by unfold J; infer_instance
  intro E
  apply Stacks.CategoryTheory.SiteGlueing.isSheaf_of_isSheaf_over
  intro V
  obtain ⟨L, _, ⟨i⟩⟩ := chart V.obj V.property
  have : SheafOfModules.IsQuasicoherent L.obj :=
    Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree L.obj L.property
  have hL := Scheme.Modules.isSheaf_bigPresheaf_of_le L.obj Scheme.fppfTopology_le_fpqcTopology
  let F := P.lift (Over.forget V.obj) (fun z => stable z.hom V.property)
  have : (Over.post B (X := V.obj)).IsContinuous (K.over V.obj)
      (Scheme.fppfTopology.over V.obj.base) :=
    Stacks.CategoryTheory.Functor.isContinuous_overPost K Scheme.fppfTopology B V.obj
  have hF : Presheaf.IsSheaf (K.over V.obj) (F.op ⋙ N.presheaf) := by
    rw [← Stacks.PresheafOfModules.presheaf_pushforward₀Obj]
    apply (Presheaf.isSheaf_of_iso_iff ((PresheafOfModules.toPresheaf _).mapIso i)).mpr
    change Presheaf.IsSheaf _ ((PresheafOfModules.pushforward₀ (Over.post B (X := V.obj)) _).obj
      L.obj.bigPresheaf).presheaf
    rw [Stacks.PresheafOfModules.presheaf_pushforward₀Obj]
    exact (Over.post B (X := V.obj)).op_comp_isSheaf (K.over V.obj)
      (Scheme.fppfTopology.over V.obj.base) ⟨_, hL⟩
  have := Stacks.CategoryTheory.Functor.isContinuous_overPost J K P.ι V
  exact (Over.post P.ι (X := V)).op_comp_isSheaf (J.over V) (K.over (P.ι.obj V))
    ⟨_, hF⟩ E

end HodgeAtoms
