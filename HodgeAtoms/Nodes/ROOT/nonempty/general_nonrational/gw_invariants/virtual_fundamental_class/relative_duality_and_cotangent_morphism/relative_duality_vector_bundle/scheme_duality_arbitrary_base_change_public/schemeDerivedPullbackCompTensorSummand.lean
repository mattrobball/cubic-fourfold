module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.schemeDerivedPullbackOplaxMonoidal
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.GradedObject.Bifunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.flat_kflat_monoidal_closure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.sourceData
import StacksFrontier.CategoryTheory.Sites.Cohomology.TensorComplex.MorphismsOnASlice

public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512

/-- The tensor comparison chosen on flat-term K-flat complexes for a scheme morphism is, on
each summand of the tensor complex, the comparison of the module pullback. This is the
defining property of `schemeDerivedPullbackOplaxMonoidal`, in the form used by
`schemeDerivedPullbackComp_tensor_cochain`. -/
theorem schemeDerivedPullbackOplax_summand {X Y : Scheme.{u}} (f : X ⟶ Y) :
    let CS := (SchemeFlatCochain.sourceData Y.sheaf).flatKFlat
    let CS' := (SchemeFlatCochain.sourceData X.sheaf).flatKFlat
    let AY := SheafOfModules.{u} (ringCatSheaf Y.sheaf)
    let AX := SheafOfModules.{u} (ringCatSheaf X.sheaf)
    let Pg : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
      (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)
    letI : MonoidalCategory (CochainComplex AY ℤ) :=
      (SchemeFlatCochain.sourceData Y.sheaf).monoidal
    letI : MonoidalCategory (CochainComplex AX ℤ) :=
      (SchemeFlatCochain.sourceData X.sheaf).monoidal
    letI : MonoidalPreadditive AY := TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
    letI : MonoidalPreadditive AX := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
    letI : (MonoidalCategory.curriedTensor AY).Additive := inferInstance
    letI : (MonoidalCategory.curriedTensor AX).Additive := inferInstance
    letI : ∀ A : AY, ((MonoidalCategory.curriedTensor AY).obj A).Additive := fun _ => inferInstance
    letI : ∀ A : AX, ((MonoidalCategory.curriedTensor AX).obj A).Additive := fun _ => inferInstance
    letI : CS.IsMonoidal := flat_kflat_monoidal_closure Y.sheaf
    letI : CS'.IsMonoidal := flat_kflat_monoidal_closure X.sheaf
    letI : (Scheme.Modules.pullback f).OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal f
    let spec := (schemeDerivedPullbackOplaxMonoidal f).choose_spec
    let hg := spec.choose
    let Gg := CS'.lift (CS.ι ⋙ Pg) hg
    letI : Gg.OplaxMonoidal := spec.choose_spec.choose
    ∀ (K M : CS.FullSubcategory) (p q n : ℤ) (hpq : p + q = n),
        (Scheme.Modules.pullback f).map (HomologicalComplex.ιTensorObj K.obj M.obj p q n hpq) ≫
            (Functor.OplaxMonoidal.δ Gg K M).hom.f n =
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (K.obj.X p) (M.obj.X q) ≫
            HomologicalComplex.ιTensorObj (Gg.obj K).obj (Gg.obj M).obj p q n hpq :=
  (schemeDerivedPullbackOplaxMonoidal f).choose_spec.choose_spec.choose_spec.1

end HodgeAtoms
