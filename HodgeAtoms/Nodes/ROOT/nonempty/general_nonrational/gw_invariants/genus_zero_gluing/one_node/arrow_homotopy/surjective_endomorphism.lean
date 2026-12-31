module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.module_chart
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Criterion
import Mathlib.RingTheory.OrzechProperty
import Oka.Algebra.Category.ModuleCat.Sheaf.Generators
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A surjective endomorphism of a quasi-coherent module of finite type on a Deligne–Mumford stack
is an isomorphism. -/
theorem isIso_of_epi_finiteType_of_isDeligneMumford {Z : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z)
    (M : DifferentialStackModules Z)
    (hq : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) M)
    (hf : M.IsFiniteType) (f : M ⟶ M) [Epi f] : IsIso f := by
  classical
  -- Where the sections of `M` are a finite module, the surjective map given by `f` is injective.
  have hinj : ∀ V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor, IsAffineEtaleObject V →
      Module.Finite ((structureSheafCommRing Z.toSchPseudofunctor).obj.obj (Opposite.op V))
        (M.val.obj (Opposite.op V)) → Function.Injective (f.val.app (Opposite.op V)).hom := by
    intro V hV hfin
    exact OrzechProperty.injective_of_surjective_endomorphism
      (R := (structureSheafCommRing Z.toSchPseudofunctor).obj.obj (Opposite.op V))
      (M := M.val.obj (Opposite.op V)) (f.val.app (Opposite.op V)).hom
      (affineSections_surjective_of_epi hZ hq hq f V hV)
  -- These objects cover, so the kernel is zero.
  have hkerι : kernel.ι f = 0 := by
    apply SheafOfModules.Hom.ext
    ext W s
    apply M.isSheaf.isSeparated W.unop _ (coversByProperty_affineSections_finite hZ hq hf W.unop)
      ((kernel.ι f).val.app (Opposite.op W.unop) s) 0
    rintro U a ⟨V, u, v, ⟨hV, hfin⟩, rfl⟩
    have hnat : (kernel.ι f).val.app (Opposite.op V) ((kernel f).val.map v.op s) =
        M.val.map v.op ((kernel.ι f).val.app (Opposite.op W.unop) s) :=
      PresheafOfModules.naturality_apply (kernel.ι f).val v.op s
    have h0 : f.val.app (Opposite.op V)
        ((kernel.ι f).val.app (Opposite.op V) ((kernel f).val.map v.op s)) = 0 :=
      SheafOfModules.val_app_apply_eq_zero_of_mem_kernel f (Opposite.op V) _
    have h1 : M.val.map v.op ((kernel.ι f).val.app (Opposite.op W.unop) s) = 0 := by
      rw [← hnat]
      exact hinj V hV hfin (h0.trans (map_zero _).symm)
    have h2 : M.val.presheaf.map v.op ((kernel.ι f).val.app (Opposite.op W.unop) s) = 0 := h1
    simp only [CategoryTheory.op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    rw [h2]
    simp only [map_zero]
  have : Mono f := Abelian.mono_of_kernel_ι_eq_zero f hkerι
  exact isIso_of_mono_of_epi f

end HodgeAtoms.Stack
