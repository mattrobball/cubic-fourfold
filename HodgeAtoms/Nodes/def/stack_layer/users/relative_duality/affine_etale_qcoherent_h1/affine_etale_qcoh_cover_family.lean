module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_presentation_over_of_hom

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Cover step: a quasi-coherent module on the slice over an affine étale object admits an
étale covering of the terminal object by affine objects over each of which its restriction is
globally presented. -/
@[blueprint "def.stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_qcoh_cover_family"]
theorem affineEtaleQcohCoverFamily (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X)
    (F : SheafOfModules.{u + 1} ((structureSheaf X).over U))
    (hF : F.IsQuasicoherent) :
    ∃ (I : Type (u + 1)) (W : I → Over U) (j : ∀ i, W i ⟶ Over.mk (𝟙 U)),
      Sieve.ofArrows W j ∈ ((etaleTopology X).over U) (Over.mk (𝟙 U)) ∧
        (∀ i, IsAffineEtaleObject (W i).left) ∧
        ∀ i, Nonempty (F.over (W i)).Presentation := by
  haveI : HasSheafify ((etaleTopology X).over U) AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1} _
  haveI : ((etaleTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u + 1} _
  haveI : ∀ W : Over U, HasSheafify (((etaleTopology X).over U).over W) AddCommGrpCat.{u + 1} :=
    fun W => Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1} _
  haveI : ∀ W : Over U, (((etaleTopology X).over U).over W).WEqualsLocallyBijective
      AddCommGrpCat.{u + 1} :=
    fun W => Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u + 1} _
  let J' := (etaleTopology X).over U
  obtain ⟨q⟩ := hF.nonempty_quasicoherentData
  let I := Σ (Z : Over U) (i : q.I), {g : Z ⟶ q.X i // IsAffineEtaleObject Z.left}
  let W : I → Over U := fun x => x.1
  let j : ∀ x : I, W x ⟶ Over.mk (𝟙 U) := fun x => Over.homMk x.1.hom
  refine ⟨I, W, j, ?_, fun x => x.2.2.2,
    fun x => affineEtalePresentationOverOfHom F x.2.2.1 (q.presentation x.2.1)⟩
  refine J'.transitive (q.coversTop (Over.mk (𝟙 U))) _ ?_
  rintro Y f ⟨i, ⟨gi⟩⟩
  refine J'.superset_covering ?_
    ((etaleTopology X).overEquiv_symm_mem_over Y _
    (affineEtale_coversByProperty X Y.left))
  rintro Z' k hk
  rw [Sieve.overEquiv_symm_iff] at hk
  obtain ⟨Z'', h, a, ha, hk⟩ := hk
  let x : I := ⟨Over.mk (a ≫ Y.hom), i, ⟨Over.homMk a ≫ gi, ha⟩⟩
  let h' : Z' ⟶ W x := Over.homMk h (by
    simp only [W, x, Over.mk_hom, ← Category.assoc, hk, Over.w])
  have e : k ≫ f = h' ≫ j x := Over.mkIdTerminal.hom_ext _ _
  change Sieve.ofArrows W j (k ≫ f)
  rw [e]
  exact Sieve.downward_closed _ (Sieve.ofArrows_mk W j x) h'

end HodgeAtoms.Stack
