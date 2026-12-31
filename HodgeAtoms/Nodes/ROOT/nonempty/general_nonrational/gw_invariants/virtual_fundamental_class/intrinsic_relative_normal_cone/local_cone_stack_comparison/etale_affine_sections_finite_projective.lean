module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_affine_open_sections_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_affine_free_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_affine_sections_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import StacksFrontier.Algebra.Module.FinitePresentation.PiDescent
import StacksFrontier.RingTheory.Flat.FaithfullyFlat.Descent
import StacksFrontier.RingTheory.LocalProperties.Projective
import StacksFrontier.RingTheory.Localization.PiOfSubmonoids

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The sections of the Zariski direct image of a finite locally free etale module over an
affine open are a finitely generated projective module over the ring of sections of the
structure sheaf. -/
@[blueprint "etale_affine_sections_finite_projective"]
theorem etaleAffineSectionsFiniteProjective
    {P : Scheme.{u}}
    {H : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))}
    (hH : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)) H)
    (U : P.Opens) (hU : IsAffineOpen U) :
    Module.Finite ↑(P.ringCatSheaf.obj.obj (op U))
        ↑((schemeEtaleZariskiModulePresheaf P H).obj (op U)) ∧
      Module.Projective ↑(P.ringCatSheaf.obj.obj (op U))
        ↑((schemeEtaleZariskiModulePresheaf P H).obj (op U)) := by
  obtain ⟨V, hV, e, ⟨E⟩⟩ := etaleAffineOpenSectionsComparison H U hU
  have hP := schemeStack_isDeligneMumford P
  obtain ⟨n, W, f, hff, hW⟩ := etaleAffineFreeRefinement hP hH V hV
  let O := (structureSheafCommRing (schemeStack P).toSchPseudofunctor).obj
  let A := O.obj (op V)
  let B : Fin n → Type (u + 1) := fun i => O.obj (op (W i))
  let N : Fin n → Type (u + 1) := fun i => H.val.obj (op (W i))
  let : ∀ i, CommRing (B i) := fun i => inferInstanceAs (CommRing (O.obj (op (W i))))
  let : ∀ i, AddCommGroup (N i) := fun i =>
    inferInstanceAs (AddCommGroup (H.val.obj (op (W i))))
  let : ∀ i, Module (B i) (N i) := fun i =>
    inferInstanceAs (Module (O.obj (op (W i))) (H.val.obj (op (W i))))
  let : ∀ i, Algebra A (B i) := fun i => (O.map (f i).op).hom.toAlgebra
  let : ∀ i, Module A (N i) := fun i => Module.compHom _ (O.map (f i).op).hom
  have : ∀ i, IsScalarTower A (B i) (N i) := fun i =>
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.FaithfullyFlat A (∀ i, B i) :=
    RingHom.faithfullyFlat_algebraMap_iff.mp hff
  -- Restriction to the finite family realizes base change to the product ring.
  have : H.IsFinitePresentation := hH.2
  let g : ∀ i, H.val.obj (op V) →ₗ[A] N i := fun i => (H.val.map (f i).op).hom
  have hg : ∀ i, IsBaseChange (B i) (g i) := fun i =>
    etaleAffineSectionsBaseChange hP (H := H) inferInstance hV (hW i).1 (f i)
  have hbase := Stacks.isBaseChange_pi_of_forall_isBaseChange (B := B) g hg
  -- The ranks on different members of the cover may differ.
  have : ∀ i, Module.Finite (B i) (N i) := fun i => (hW i).2.1
  have : ∀ i, Module.Free (B i) (N i) := fun i => (hW i).2.2
  have : ∀ i, Module.Projective (B i) (N i) := fun i =>
    Module.Projective.of_basis (Module.Free.chooseBasis (B i) (N i))
  have : ∀ i, Module.FinitePresentation (B i) (N i) := fun i =>
    Module.finitePresentation_of_projective (B i) (N i)
  have := Stacks.Module.FinitePresentation.pi_of_forall B N
  have := Stacks.Module.Projective.pi B N
  have := Stacks.Module.FinitePresentation.of_isBaseChange_of_faithfullyFlat (LinearMap.pi g) hbase
  have := Stacks.Module.Projective.of_finite_of_isBaseChange_of_faithfullyFlat (LinearMap.pi g) hbase
  have : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  have : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv_symm e
  exact ⟨Module.Finite.of_surjective E.toLinearMap E.surjective, Module.Projective.of_equiv E⟩

end HodgeAtoms.Stack
