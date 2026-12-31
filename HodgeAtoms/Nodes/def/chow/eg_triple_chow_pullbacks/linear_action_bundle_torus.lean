module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_good_pair
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_linear_action.api
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_linearized_vector_bundle.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_vector_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientToBase
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.AlgebraicGeometry.Sites.Big.Module
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u v w u₁ v₁
attribute [local instance] CategoryTheory.uliftCategory
def discreteCat_hom_of_eq {α : Type u} {a b : discreteCat.{u, u + 1}.obj α}
    (h : a.down.as = b.down.as) : a ⟶ b :=
  Discrete.eqToHom h
def discreteCat_iso_of_eq {α : Type u} {a b : discreteCat.{u, u + 1}.obj α}
    (h : a.down.as = b.down.as) : a ≅ b :=
  { hom := discreteCat_hom_of_eq h
    inv := discreteCat_hom_of_eq h.symm
    hom_inv_id := Discrete.hom_eq
    inv_hom_id := Discrete.hom_eq }
section SplitTorusProps
variable {K : Type u} [Field K]
/-- The structure morphism of a finite-rank split torus over a field is affine. -/
theorem splitTorus_isAffineHom (t : ℕ) :
    IsAffineHom (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))).hom := by
  have : IsAffine (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))).left :=
    TauCeti.DiagonalizableGroup.isAffine_groupScheme K _
  infer_instance
/-- The structure morphism of a finite-rank split torus over a field is flat. -/
theorem splitTorus_flat (t : ℕ) :
    Flat (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))).hom := by
  let f := (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))).hom
  have : IsAffine (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))).left :=
    TauCeti.DiagonalizableGroup.isAffine_groupScheme K _
  have hFlatTop : RingHom.Flat f.appTop.hom := by
    let e : Γ(Spec (CommRingCat.of K), ⊤) ≃+* K :=
      (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
    have hField : IsField Γ(Spec (CommRingCat.of K), ⊤) :=
      { exists_pair_ne := ⟨e.symm 0, e.symm 1, fun h => zero_ne_one (e.symm.injective h)⟩
        mul_comm := mul_comm
        mul_inv_cancel := fun {a} ha => by
          have hea : e a ≠ 0 := fun h => ha (e.injective (h.trans (map_zero e).symm))
          refine ⟨e.symm (e a)⁻¹, ?_⟩
          apply e.injective
          rw [map_mul, e.apply_symm_apply, map_one, mul_inv_cancel₀ hea] }
    let _ : Field Γ(Spec (CommRingCat.of K), ⊤) := hField.toField
    rw [RingHom.Flat]
    let _ := f.appTop.hom.toAlgebra
    infer_instance
  exact (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mpr hFlatTop
/-- The structure morphism of a finite-rank split torus over a field is locally of finite
presentation. -/
theorem splitTorus_locallyOfFinitePresentation (t : ℕ) :
    LocallyOfFinitePresentation
      (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))).hom := by
  have : LocallyOfFiniteType
      (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))).hom :=
    TauCeti.DiagonalizableGroup.locallyOfFiniteType_groupScheme K _
  have : IsLocallyNoetherian (Spec (CommRingCat.of K)) := inferInstance
  infer_instance
end SplitTorusProps
section SchemeActionMap
/-- A natural transformation of presheaves of sets induces a strong transformation of the
corresponding discrete pseudofunctors. -/
def natTransToStrongTrans {C : Type*} [Category C]
    {F G : C ⥤ Type u} (α : F ⟶ G) :
    (F ⋙ discreteCat.{u, u + 1}).toPseudofunctor' ⟶
      (G ⋙ discreteCat.{u, u + 1}).toPseudofunctor' :=
  { app := fun x => (Functor.whiskerRight α discreteCat.{u, u + 1}).app x.as
    naturality := fun {a b} f =>
      Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => discreteCat_iso_of_eq (by
          cases f with | mk f =>
          change (α.app b.as) ((F.map f) x.down.as) = (G.map f) ((α.app a.as) x.down.as)
          exact ConcreteCategory.congr_hom (α.naturality f) x.down.as))
        (fun _ => Discrete.hom_eq))
    naturality_naturality := fun {_ _ _ _} _ => by
      apply Cat.Hom₂.ext; ext x; exact Discrete.hom_eq
    naturality_id := fun _ => by
      apply Cat.Hom₂.ext; ext x; exact Discrete.hom_eq
    naturality_comp := fun _ _ => by
      apply Cat.Hom₂.ext; ext x; exact Discrete.hom_eq }
/-- A `G`-equivariant morphism of `S`-schemes induces a strong transformation of the
corresponding discrete coherent-action pseudofunctors. -/
def schemeActionMapStrongTrans {S : Scheme.{u}} (G : Grp (Over S))
    {P Q : Over S} [ModObj G.X P] [ModObj G.X Q] (u : P ⟶ Q) [IsModHom G.X u] :
    (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor' ⟶
      (schemeActionPoints G Q ⋙ discreteCat.{u, u + 1}).toPseudofunctor' :=
  natTransToStrongTrans (schemeActionPointsMap G
    ({ hom := u, isModHom := inferInstance } :
      ({ X := P, mod := inferInstance } : Mod (Over S) G.X) ⟶
        { X := Q, mod := inferInstance }))
/-- Evaluation of `schemeActionMapStrongTrans` on objects is postcomposition with `u`. -/
theorem schemeActionMapStrongTrans_app_obj {S : Scheme.{u}} (G : Grp (Over S))
    {P Q : Over S} [ModObj G.X P] [ModObj G.X Q] (u : P ⟶ Q) [IsModHom G.X u]
    (v : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)))
    (a : v.base.unop ⟶ P) :
    ((schemeActionMapStrongTrans G u).app ⟨v⟩).toFunctor.obj (ULift.up (Discrete.mk a)) =
      ULift.up (Discrete.mk (a ≫ u)) := by
  rfl
end SchemeActionMap

end HodgeAtoms.Stack
