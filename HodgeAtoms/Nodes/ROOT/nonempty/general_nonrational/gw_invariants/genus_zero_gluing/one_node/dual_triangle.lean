module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isTriangulated_of_complex_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_sheaf_dual_complex_model
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped CategoryTheory.Pretriangulated.Opposite

namespace HodgeAtoms

universe u w

/-- A contravariant triangulated functor sends a distinguished triangle to the dual one. -/
private theorem exists_dual_triangle {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] (F : Cᵒᵖ ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (T : Triangle C) (hT : T ∈ distTriang C) :
    ∃ δ : F.obj (op T.obj₁) ⟶ (F.obj (op T.obj₃))⟦(1 : ℤ)⟧,
      Triangle.mk (F.map T.mor₂.op) (F.map T.mor₁.op) δ ∈ distTriang D :=
  ⟨_, F.map_distinguished _ (op_distinguished T hT)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The derived internal Hom into a fixed object turns a distinguished triangle into a distinguished
triangle, and is additive. -/
theorem derivedSheaf_dual_triangle
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (Z : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :
    letI := derived_monoidal_structure R
    letI := derivedSheafMonoidalClosedData R
    (MonoidalClosed.internalHom.flip.obj Z).Additive ∧
    ∀ (T : Triangle (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))),
      T ∈ distTriang _ →
      ∃ δ : (ihom T.obj₁).obj Z ⟶ ((ihom T.obj₃).obj Z)⟦(1 : ℤ)⟧,
        Triangle.mk ((MonoidalClosed.internalHom.flip.obj Z).map T.mor₂.op)
          ((MonoidalClosed.internalHom.flip.obj Z).map T.mor₁.op) δ ∈ distTriang _ := by
  classical
  let A := SheafOfModules.{u} (ringCatSheaf R)
  letI := derived_monoidal_structure R
  letI := derivedSheafMonoidalClosedData R
  let dual := (MonoidalClosed.internalHom (C := DerivedCategory A)).flip.obj Z
  have h : ∃ _ : dual.CommShift ℤ, dual.IsTriangulated := by
    let Q := DerivedCategory.Q (C := A)
    let W := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
    haveI : Q.EssSurj := Localization.essSurj Q W
    obtain ⟨I, i, hi, hI⟩ :=
      TauCeti.HasKInjectiveResolutions.exists_quasiIso_isKInjective (C := A) (Q.objPreimage Z)
    haveI : QuasiIso i := hi
    haveI : CochainComplex.IsKInjective I := hI
    haveI : IsIso (Q.map i) := Localization.inverts Q W i hi
    obtain ⟨e⟩ := derivedSheafDual_complex_model (R := R) I Z
      ((Q.objObjPreimageIso Z).symm ≪≫ asIso (Q.map i))
    exact exists_commShift_isTriangulated_of_complex_model I dual e
  obtain ⟨_, _⟩ := h
  exact ⟨inferInstanceAs dual.Additive, fun T hT => exists_dual_triangle dual T hT⟩

end HodgeAtoms
