module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«change».«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit
import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.HomComplexVanishingDifferential

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v

set_option backward.isDefEq.respectTransparency false

/-- An endomorphism of a sheaf of modules whose restriction to every member of a covering
family is zero is zero. -/
theorem endomorphism_eq_zero_of_overFunctor_zero_on_cover
    {X : StackInGroupoids.{u}}
    (H : DifferentialStackModules X)
    {I : Type v}
    (W : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hCovW : (etaleTopology X.toSchPseudofunctor).CoversTop W)
    (P : H ⟶ H)
    (hmap : ∀ i, (SheafOfModules.overFunctor
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (W i)).map P = 0) :
    P = 0 := by
  let R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let J := etaleTopology X.toSchPseudofunctor
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro Q
  induction Q with | op Q =>
  apply ConcreteCategory.hom_ext
  intro s
  have hK_sheaf : Presieve.IsSheaf J (H.val.presheaf ⋙ forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget J H.val.presheaf (forget AddCommGrpCat)).mp H.isSheaf)
  have hsep := hK_sheaf.isSeparated (Sieve.ofObjects W Q) (hCovW Q)
  apply hsep.ext (t₁ := P.val.app (op Q) s) (t₂ := 0)
  intro Z f hf
  obtain ⟨i, ⟨u⟩⟩ := hf
  have hnat : H.val.map f.op (P.val.app (op Q) s) =
      P.val.app (op Z) (H.val.map f.op s) :=
    (ConcreteCategory.congr_hom (P.val.naturality f.op) s).symm
  change H.val.map f.op (P.val.app (op Q) s) = H.val.map f.op 0
  rw [hnat, map_zero]
  have hz : ((SheafOfModules.overFunctor R (W i)).map P).val.app
      (op (Over.mk u)) (H.val.map f.op s) = 0 := by
    rw [hmap i]
    exact Stacks.SheafOfModules.zero_val_app_apply _ _
  rw [Stacks.SheafOfModules.overFunctor_map_val_app_apply] at hz
  exact hz

end HodgeAtoms
