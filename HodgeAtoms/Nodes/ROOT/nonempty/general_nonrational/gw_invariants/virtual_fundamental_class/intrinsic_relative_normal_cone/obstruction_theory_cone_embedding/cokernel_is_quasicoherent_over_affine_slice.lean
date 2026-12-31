module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presented_modules_closure
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.presented_kernel_sections_lift

/-!
# Quasi-coherence of cokernels on affine étale charts

Step 2 of the plan for `obstruction_theory_cone_embedding_map_data` (board message #103861)
needs: on an affine étale chart, a sheaf of modules that is the cokernel of a map between
quasi-coherent sheaves is quasi-coherent. This is the statement-independent form, proved for
an affine étale object of a Deligne--Mumford stack; the ambient map versus its restriction to a
slice of the chart is irrelevant here.
-/

public section

open CategoryTheory Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms.Stack

universe u

/-- On the slice of an affine object of the small étale site of a Deligne--Mumford stack, the
cokernel of a morphism between quasi-coherent sheaves of modules is quasi-coherent. -/
theorem cokernelIsQuasicoherent_of_quasicoherent_over_affineSlice
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hU : IsAffineEtaleObject U)
    {P Q : SheafOfModules.{u + 1} ((structureSheaf X.toSchPseudofunctor).over U)}
    (f : P ⟶ Q)
    (hP : P.IsQuasicoherent) (hQ : Q.IsQuasicoherent) :
    (cokernel f).IsQuasicoherent := by
  obtain ⟨A, hA, ⟨e⟩⟩ := (isAffineEtaleObject_iff U).mp hU
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  haveI : HasBinaryProducts (Over U) :=
    CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
  have hker : ∀ {P Q : SheafOfModules.{u + 1}
        ((structureSheaf X.toSchPseudofunctor).over U)}
      (f : P ⟶ Q), Nonempty P.Presentation → Nonempty Q.Presentation →
      Nonempty (kernel f).Presentation := by
    intro P Q f hP hQ
    exact affineSlice_qcoh_presentation X hX U hU _
      (affineSlice_kernel_qcoh X hX U hU f hP hQ)
  have hlift : ∀ {P Q : SheafOfModules.{u + 1}
        ((structureSheaf X.toSchPseudofunctor).over U)}
      (p : P ⟶ Q) [Epi p],
      Nonempty (kernel p).Presentation → ∀ s : Q.sections, ∃ t,
        SheafOfModules.sectionsMap p t = s := by
    intro P Q p _ hp s
    exact presentedKernelSectionsLift X.toSchPseudofunctor U A hA e p hp s
  obtain ⟨pres⟩ := nonempty_presentation_cokernel hker hlift f
    (affineSlice_qcoh_presentation X hX U hU _ hP)
    (affineSlice_qcoh_presentation X hX U hU _ hQ)
  exact pres.isQuasicoherent

end HodgeAtoms.Stack
