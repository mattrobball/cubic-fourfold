module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo


@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Sections of a cartesian family of schemes, restricted by the pullback universal property. -/
def cartesianSchemeSections {C : Type*} [Category C] {P B : C ⥤ Scheme.{u}}
    (π : P ⟶ B) (hπ : NatTrans.Equifibered π) : Cᵒᵖ ⥤ Type u where
  obj a := {s : B.obj a.unop ⟶ P.obj a.unop // s ≫ π.app a.unop = 𝟙 _}
  map f := TypeCat.ofHom fun s => ⟨(hπ f.unop).lift (B.map f.unop ≫ s.val) (𝟙 _) (by
    rw [Category.assoc, s.property, Category.comp_id, Category.id_comp]), by simp⟩
  map_id a := by
    ext s
    apply (hπ (𝟙 a.unop)).hom_ext
    · simpa using (hπ (𝟙 a.unop)).lift_fst (B.map (𝟙 a.unop) ≫ s.val) (𝟙 _)
        (by simpa using s.property)
    · exact (hπ (𝟙 a.unop)).lift_snd _ _ _ |>.trans s.property.symm
  map_comp f g := by
    ext s
    apply (hπ (g.unop ≫ f.unop)).hom_ext
    · simp [Functor.map_comp, Category.assoc]
    · simp


end HodgeAtoms.Stack
