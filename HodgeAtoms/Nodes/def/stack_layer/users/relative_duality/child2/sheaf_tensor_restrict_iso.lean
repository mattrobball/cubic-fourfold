module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Monoidal.Category
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import StacksFrontier.CategoryTheory.Sites.Modules.RestrictScalarsSheafification
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.LocallyQuasicoherentTensor

public noncomputable section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R R' : Sheaf J CommRingCat.{u}}

/-- Restriction of scalars along an isomorphism of sheaves of rings commutes with the tensor
product of sheaves of modules. -/
@[blueprint "def.stack_layer.users.relative_duality.child2.sheaf_tensor_restrict_iso"]
def sheafRestrictTensorIso (E : ringCatSheaf R' ≅ ringCatSheaf R)
    (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    (SheafOfModules.restrictScalars.{u} E.hom).obj (M ⊗ N) ≅
      (SheafOfModules.restrictScalars.{u} E.hom).obj M ⊗
        (SheafOfModules.restrictScalars.{u} E.hom).obj N := by
  refine (SheafOfModules.fullyFaithfulForget (ringCatSheaf R')).preimageIso ?_
  exact (PresheafOfModules.restrictScalars E.hom.hom).mapIso
        ((SheafOfModules.forget (ringCatSheaf R)).mapIso
          (SheafOfModules.tensorUnderlyingIso M N)) ≪≫
      ((SheafOfModules.forget (ringCatSheaf R')).mapIso
        (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
          (M.val ⊗ N.val))) ≪≫
      ((SheafOfModules.forget (ringCatSheaf R')).mapIso
        ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).mapIso
          (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
            ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N.val).symm)) ≪≫
      ((SheafOfModules.forget (ringCatSheaf R')).mapIso
        (SheafOfModules.tensorUnderlyingIso
          ((SheafOfModules.restrictScalars.{u} E.hom).obj M)
          ((SheafOfModules.restrictScalars.{u} E.hom).obj N))).symm

/-- Naturality of `sheafRestrictTensorIso` in the first variable. -/
theorem sheafRestrictTensorIso_natural_left (E : ringCatSheaf R' ≅ ringCatSheaf R)
    {M M' : SheafOfModules.{u} (ringCatSheaf R)} (f : M ⟶ M')
    (N : SheafOfModules.{u} (ringCatSheaf R)) :
    (sheafRestrictTensorIso E M N).hom ≫
        tensorHom ((SheafOfModules.restrictScalars.{u} E.hom).map f) (𝟙 _) =
      (SheafOfModules.restrictScalars.{u} E.hom).map (tensorHom f (𝟙 _)) ≫
        (sheafRestrictTensorIso E M' N).hom := by
  set F := SheafOfModules.restrictScalars.{u} E.hom with hF
  have hhom : ∀ (X Y : SheafOfModules.{u} (ringCatSheaf R)),
      (sheafRestrictTensorIso E X Y).hom =
        F.map (SheafOfModules.tensorUnderlyingIso X Y).hom ≫
          (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
            (X.val ⊗ Y.val)).hom ≫
          (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
            (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
              ((sheafToPresheaf J RingCat.{u}).mapIso E) X.val Y.val).inv ≫
          (SheafOfModules.tensorUnderlyingIso (F.obj X) (F.obj Y)).inv := by
    intro X Y
    apply (SheafOfModules.fullyFaithfulForget (ringCatSheaf R')).map_injective
    simp only [sheafRestrictTensorIso, Functor.FullyFaithful.preimageIso_hom, Functor.map_comp,
      Functor.mapIso_hom]
    rfl
  -- factor naturalities
  have s1 : F.map (tensorHom f (𝟙 N)) ≫ F.map (SheafOfModules.tensorUnderlyingIso M' N).hom =
      F.map (SheafOfModules.tensorUnderlyingIso M N).hom ≫
        F.map ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
          (tensorHom f.val (𝟙 N.val))) := by
    rw [← F.map_comp, ← F.map_comp, SheafOfModules.tensorUnderlyingIso_naturality,
      SheafOfModules.id_val]
  have s2 : F.map ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
          (tensorHom f.val (𝟙 N.val))) ≫
        (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
          (M'.val ⊗ N.val)).hom =
      (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
          (M.val ⊗ N.val)).hom ≫
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
          ((PresheafOfModules.restrictScalars E.hom.hom).map (tensorHom f.val (𝟙 N.val))) := by
    rfl
  have ht : tensorHom ((PresheafOfModules.restrictScalars E.hom.hom).map f.val)
        (𝟙 ((PresheafOfModules.restrictScalars E.hom.hom).obj N.val)) ≫
        (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
          ((sheafToPresheaf J RingCat.{u}).mapIso E) M'.val N.val).hom =
      (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
          ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N.val).hom ≫
        (PresheafOfModules.restrictScalars E.hom.hom).map (tensorHom f.val (𝟙 N.val)) := by
    apply PresheafOfModules.hom_ext
    intro X
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    rfl
  have s3 : (PresheafOfModules.restrictScalars E.hom.hom).map (tensorHom f.val (𝟙 N.val)) ≫
        (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
          ((sheafToPresheaf J RingCat.{u}).mapIso E) M'.val N.val).inv =
      (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
          ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N.val).inv ≫
        tensorHom ((PresheafOfModules.restrictScalars E.hom.hom).map f.val)
          (𝟙 ((PresheafOfModules.restrictScalars E.hom.hom).obj N.val)) := by
    rw [Iso.comp_inv_eq, Category.assoc, ht, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have s4 : (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
        (tensorHom ((PresheafOfModules.restrictScalars E.hom.hom).map f.val)
          (𝟙 ((PresheafOfModules.restrictScalars E.hom.hom).obj N.val))) ≫
        (SheafOfModules.tensorUnderlyingIso (F.obj M') (F.obj N)).inv =
      (SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N)).inv ≫
        tensorHom (F.map f) (𝟙 (F.obj N)) := by
    have h := SheafOfModules.tensorUnderlyingIso_naturality (F.map f) (𝟙 (F.obj N))
    rw [SheafOfModules.id_val] at h
    have h2 : (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
          (tensorHom ((F.map f).val) (𝟙 ((F.obj N).val))) ≫
          (SheafOfModules.tensorUnderlyingIso (F.obj M') (F.obj N)).inv =
        (SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N)).inv ≫
          tensorHom (F.map f) (𝟙 (F.obj N)) := by
      rw [Iso.comp_inv_eq, Category.assoc, h, ← Category.assoc, Iso.inv_hom_id,
        Category.id_comp]
    exact h2
  calc (sheafRestrictTensorIso E M N).hom ≫ tensorHom (F.map f) (𝟙 (F.obj N))
      = F.map (SheafOfModules.tensorUnderlyingIso M N).hom ≫
          (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
            (M.val ⊗ N.val)).hom ≫
          (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
            (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
              ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N.val).inv ≫
          ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
            (tensorHom ((PresheafOfModules.restrictScalars E.hom.hom).map f.val)
              (𝟙 ((PresheafOfModules.restrictScalars E.hom.hom).obj N.val))) ≫
            (SheafOfModules.tensorUnderlyingIso (F.obj M') (F.obj N)).inv) := by
        rw [hhom M N,
          Category.assoc (F.map (SheafOfModules.tensorUnderlyingIso M N).hom)
            ((Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
                (M.val ⊗ N.val)).hom ≫
              (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
                (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                  ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N.val).inv ≫
              (SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N)).inv)
            (tensorHom (F.map f) (𝟙 (F.obj N))),
          Category.assoc
            (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
              (M.val ⊗ N.val)).hom
            ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
                (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                  ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N.val).inv ≫
              (SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N)).inv)
            (tensorHom (F.map f) (𝟙 (F.obj N))),
          Category.assoc
            ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
              (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N.val).inv)
            ((SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N)).inv)
            (tensorHom (F.map f) (𝟙 (F.obj N)))]
        exact congrArg (fun w => F.map (SheafOfModules.tensorUnderlyingIso M N).hom ≫
          (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
            (M.val ⊗ N.val)).hom ≫
          (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
            (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
              ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N.val).inv ≫ w) s4.symm
    _ = F.map (SheafOfModules.tensorUnderlyingIso M N).hom ≫
          (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
            (M.val ⊗ N.val)).hom ≫
          (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
            ((PresheafOfModules.restrictScalars E.hom.hom).map (tensorHom f.val (𝟙 N.val))) ≫
          ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
            (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
              ((sheafToPresheaf J RingCat.{u}).mapIso E) M'.val N.val).inv ≫
            (SheafOfModules.tensorUnderlyingIso (F.obj M') (F.obj N)).inv) := by
        rw [← Category.assoc
            ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
              (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N.val).inv)
            ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
              (tensorHom ((PresheafOfModules.restrictScalars E.hom.hom).map f.val)
                (𝟙 ((PresheafOfModules.restrictScalars E.hom.hom).obj N.val))))
            ((SheafOfModules.tensorUnderlyingIso (F.obj M') (F.obj N)).inv),
          ← (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map_comp, ← s3,
          (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map_comp,
          Category.assoc
            ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
              ((PresheafOfModules.restrictScalars E.hom.hom).map (tensorHom f.val (𝟙 N.val))))
            ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
              (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                ((sheafToPresheaf J RingCat.{u}).mapIso E) M'.val N.val).inv)
            ((SheafOfModules.tensorUnderlyingIso (F.obj M') (F.obj N)).inv)]
    _ = F.map (SheafOfModules.tensorUnderlyingIso M N).hom ≫
          F.map ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
            (tensorHom f.val (𝟙 N.val))) ≫
          ((Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
              (M'.val ⊗ N.val)).hom ≫
            (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
              (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                ((sheafToPresheaf J RingCat.{u}).mapIso E) M'.val N.val).inv ≫
            (SheafOfModules.tensorUnderlyingIso (F.obj M') (F.obj N)).inv) := by
        rw [← Category.assoc
            (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
              (M.val ⊗ N.val)).hom
            ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
              ((PresheafOfModules.restrictScalars E.hom.hom).map (tensorHom f.val (𝟙 N.val))))
            ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
                (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                  ((sheafToPresheaf J RingCat.{u}).mapIso E) M'.val N.val).inv ≫
              (SheafOfModules.tensorUnderlyingIso (F.obj M') (F.obj N)).inv),
          ← s2,
          Category.assoc
            (F.map ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
              (tensorHom f.val (𝟙 N.val))))
            (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
              (M'.val ⊗ N.val)).hom
            ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
                (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                  ((sheafToPresheaf J RingCat.{u}).mapIso E) M'.val N.val).inv ≫
              (SheafOfModules.tensorUnderlyingIso (F.obj M') (F.obj N)).inv)]
    _ = F.map (tensorHom f (𝟙 N)) ≫
          (F.map (SheafOfModules.tensorUnderlyingIso M' N).hom ≫
            (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
              (M'.val ⊗ N.val)).hom ≫
            (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
              (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                ((sheafToPresheaf J RingCat.{u}).mapIso E) M'.val N.val).inv ≫
            (SheafOfModules.tensorUnderlyingIso (F.obj M') (F.obj N)).inv) := by
        rw [← Category.assoc
            (F.map (SheafOfModules.tensorUnderlyingIso M N).hom)
            (F.map ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
              (tensorHom f.val (𝟙 N.val))))
            ((Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
                (M'.val ⊗ N.val)).hom ≫
              (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
                (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                  ((sheafToPresheaf J RingCat.{u}).mapIso E) M'.val N.val).inv ≫
              (SheafOfModules.tensorUnderlyingIso (F.obj M') (F.obj N)).inv),
          ← s1,
          Category.assoc
            (F.map (tensorHom f (𝟙 N)))
            (F.map (SheafOfModules.tensorUnderlyingIso M' N).hom)
            ((Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
                (M'.val ⊗ N.val)).hom ≫
              (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
                (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                  ((sheafToPresheaf J RingCat.{u}).mapIso E) M'.val N.val).inv ≫
              (SheafOfModules.tensorUnderlyingIso (F.obj M') (F.obj N)).inv)]
    _ = F.map (tensorHom f (𝟙 N)) ≫ (sheafRestrictTensorIso E M' N).hom := by
        rw [hhom M' N]

/-- Naturality of `sheafRestrictTensorIso` in the second variable. -/
theorem sheafRestrictTensorIso_natural_right (E : ringCatSheaf R' ≅ ringCatSheaf R)
    (M : SheafOfModules.{u} (ringCatSheaf R))
    {N N' : SheafOfModules.{u} (ringCatSheaf R)} (g : N ⟶ N') :
    (sheafRestrictTensorIso E M N).hom ≫
        tensorHom (𝟙 _) ((SheafOfModules.restrictScalars.{u} E.hom).map g) =
      (SheafOfModules.restrictScalars.{u} E.hom).map (tensorHom (𝟙 _) g) ≫
        (sheafRestrictTensorIso E M N').hom := by
  set F := SheafOfModules.restrictScalars.{u} E.hom with hF
  have hhom : ∀ (X Y : SheafOfModules.{u} (ringCatSheaf R)),
      (sheafRestrictTensorIso E X Y).hom =
        F.map (SheafOfModules.tensorUnderlyingIso X Y).hom ≫
          (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
            (X.val ⊗ Y.val)).hom ≫
          (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
            (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
              ((sheafToPresheaf J RingCat.{u}).mapIso E) X.val Y.val).inv ≫
          (SheafOfModules.tensorUnderlyingIso (F.obj X) (F.obj Y)).inv := by
    intro X Y
    apply (SheafOfModules.fullyFaithfulForget (ringCatSheaf R')).map_injective
    simp only [sheafRestrictTensorIso, Functor.FullyFaithful.preimageIso_hom, Functor.map_comp,
      Functor.mapIso_hom]
    rfl
  have s1 : F.map (tensorHom (𝟙 M) g) ≫ F.map (SheafOfModules.tensorUnderlyingIso M N').hom =
      F.map (SheafOfModules.tensorUnderlyingIso M N).hom ≫
        F.map ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
          (tensorHom (𝟙 M.val) g.val)) := by
    rw [← F.map_comp, ← F.map_comp, SheafOfModules.tensorUnderlyingIso_naturality,
      SheafOfModules.id_val]
  have s2 : F.map ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
          (tensorHom (𝟙 M.val) g.val)) ≫
        (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
          (M.val ⊗ N'.val)).hom =
      (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
          (M.val ⊗ N.val)).hom ≫
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
          ((PresheafOfModules.restrictScalars E.hom.hom).map (tensorHom (𝟙 M.val) g.val)) := by
    rfl
  have ht : tensorHom (𝟙 ((PresheafOfModules.restrictScalars E.hom.hom).obj M.val))
        ((PresheafOfModules.restrictScalars E.hom.hom).map g.val) ≫
        (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
          ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N'.val).hom =
      (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
          ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N.val).hom ≫
        (PresheafOfModules.restrictScalars E.hom.hom).map (tensorHom (𝟙 M.val) g.val) := by
    apply PresheafOfModules.hom_ext
    intro X
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    rfl
  have s3 : (PresheafOfModules.restrictScalars E.hom.hom).map (tensorHom (𝟙 M.val) g.val) ≫
        (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
          ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N'.val).inv =
      (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
          ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N.val).inv ≫
        tensorHom (𝟙 ((PresheafOfModules.restrictScalars E.hom.hom).obj M.val))
          ((PresheafOfModules.restrictScalars E.hom.hom).map g.val) := by
    rw [Iso.comp_inv_eq, Category.assoc, ht, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have s4 : (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
        (tensorHom (𝟙 ((PresheafOfModules.restrictScalars E.hom.hom).obj M.val))
          ((PresheafOfModules.restrictScalars E.hom.hom).map g.val)) ≫
        (SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N')).inv =
      (SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N)).inv ≫
        tensorHom (𝟙 (F.obj M)) (F.map g) := by
    have h := SheafOfModules.tensorUnderlyingIso_naturality (𝟙 (F.obj M)) (F.map g)
    rw [SheafOfModules.id_val] at h
    have h2 : (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
          (tensorHom (𝟙 ((F.obj M).val)) ((F.map g).val)) ≫
          (SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N')).inv =
        (SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N)).inv ≫
          tensorHom (𝟙 (F.obj M)) (F.map g) := by
      rw [Iso.comp_inv_eq, Category.assoc, h, ← Category.assoc, Iso.inv_hom_id,
        Category.id_comp]
    exact h2
  calc (sheafRestrictTensorIso E M N).hom ≫ tensorHom (𝟙 (F.obj M)) (F.map g)
      = F.map (SheafOfModules.tensorUnderlyingIso M N).hom ≫
          (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
            (M.val ⊗ N.val)).hom ≫
          (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
            (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
              ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N.val).inv ≫
          ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
            (tensorHom (𝟙 ((PresheafOfModules.restrictScalars E.hom.hom).obj M.val))
              ((PresheafOfModules.restrictScalars E.hom.hom).map g.val)) ≫
            (SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N')).inv) := by
        rw [hhom M N,
          Category.assoc (F.map (SheafOfModules.tensorUnderlyingIso M N).hom)
            ((Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
                (M.val ⊗ N.val)).hom ≫
              (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
                (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                  ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N.val).inv ≫
              (SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N)).inv)
            (tensorHom (𝟙 (F.obj M)) (F.map g)),
          Category.assoc
            (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
              (M.val ⊗ N.val)).hom
            ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
                (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                  ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N.val).inv ≫
              (SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N)).inv)
            (tensorHom (𝟙 (F.obj M)) (F.map g)),
          Category.assoc
            ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
              (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N.val).inv)
            ((SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N)).inv)
            (tensorHom (𝟙 (F.obj M)) (F.map g))]
        exact congrArg (fun w => F.map (SheafOfModules.tensorUnderlyingIso M N).hom ≫
          (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
            (M.val ⊗ N.val)).hom ≫
          (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
            (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
              ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N.val).inv ≫ w) s4.symm
    _ = F.map (SheafOfModules.tensorUnderlyingIso M N).hom ≫
          (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
            (M.val ⊗ N.val)).hom ≫
          (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
            ((PresheafOfModules.restrictScalars E.hom.hom).map (tensorHom (𝟙 M.val) g.val)) ≫
          ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
            (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
              ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N'.val).inv ≫
            (SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N')).inv) := by
        rw [← Category.assoc
            ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
              (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N.val).inv)
            ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
              (tensorHom (𝟙 ((PresheafOfModules.restrictScalars E.hom.hom).obj M.val))
                ((PresheafOfModules.restrictScalars E.hom.hom).map g.val)))
            ((SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N')).inv),
          ← (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map_comp, ← s3,
          (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map_comp,
          Category.assoc
            ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
              ((PresheafOfModules.restrictScalars E.hom.hom).map (tensorHom (𝟙 M.val) g.val)))
            ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
              (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N'.val).inv)
            ((SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N')).inv)]
    _ = F.map (SheafOfModules.tensorUnderlyingIso M N).hom ≫
          F.map ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
            (tensorHom (𝟙 M.val) g.val)) ≫
          ((Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
              (M.val ⊗ N'.val)).hom ≫
            (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
              (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N'.val).inv ≫
            (SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N')).inv) := by
        rw [← Category.assoc
            (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
              (M.val ⊗ N.val)).hom
            ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
              ((PresheafOfModules.restrictScalars E.hom.hom).map (tensorHom (𝟙 M.val) g.val)))
            ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
                (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                  ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N'.val).inv ≫
              (SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N')).inv),
          ← s2,
          Category.assoc
            (F.map ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
              (tensorHom (𝟙 M.val) g.val)))
            (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
              (M.val ⊗ N'.val)).hom
            ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
                (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                  ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N'.val).inv ≫
              (SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N')).inv)]
    _ = F.map (tensorHom (𝟙 M) g) ≫
          (F.map (SheafOfModules.tensorUnderlyingIso M N').hom ≫
            (Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
              (M.val ⊗ N'.val)).hom ≫
            (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
              (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N'.val).inv ≫
            (SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N')).inv) := by
        rw [← Category.assoc
            (F.map (SheafOfModules.tensorUnderlyingIso M N).hom)
            (F.map ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
              (tensorHom (𝟙 M.val) g.val)))
            ((Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
                (M.val ⊗ N'.val)).hom ≫
              (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
                (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                  ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N'.val).inv ≫
              (SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N')).inv),
          ← s1,
          Category.assoc
            (F.map (tensorHom (𝟙 M) g))
            (F.map (SheafOfModules.tensorUnderlyingIso M N').hom)
            ((Stacks.AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso E.hom
                (M.val ⊗ N'.val)).hom ≫
              (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).map
                (Stacks.PresheafOfModules.restrictScalarsTensorObjIso R'.obj R.obj
                  ((sheafToPresheaf J RingCat.{u}).mapIso E) M.val N'.val).inv ≫
              (SheafOfModules.tensorUnderlyingIso (F.obj M) (F.obj N')).inv)]
    _ = F.map (tensorHom (𝟙 M) g) ≫ (sheafRestrictTensorIso E M N').hom := by
        rw [hhom M N']

end
