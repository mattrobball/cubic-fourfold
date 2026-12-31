module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.marked_map_pullback_curve_fst_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.marked_map_pullback_curve_base_eq

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Equality of the projected curve maps implies the comparison of marked-map isomorphisms
under pullback, with the composition and equality identifications. -/
@[blueprint "marked_map_pullback_iso_eq"]
theorem marked_map_pullback_iso_eq {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    {U B T₀ T₁ : Over S} (v : U ⟶ B) (a₀ : B ⟶ T₀) (a₁ : B ⟶ T₁)
    (φ₀ : U ⟶ T₀) (φ₁ : U ⟶ T₁) (p₀ : v ≫ a₀ = φ₀) (p₁ : v ≫ a₁ = φ₁)
    (η₀ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T₀)))
    (η₁ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T₁)))
    (ε : ((markedMapSlicePseudofunctor sY n).map a₀.op.toLoc).toFunctor.obj η₀ ≅
      ((markedMapSlicePseudofunctor sY n).map a₁.op.toLoc).toFunctor.obj η₁)
    (θ : ((markedMapSlicePseudofunctor sY n).map φ₀.op.toLoc).toFunctor.obj η₀ ≅
      ((markedMapSlicePseudofunctor sY n).map φ₁.op.toLoc).toFunctor.obj η₁) :
    let P₀ := η₀.of.obj.curve.toBase
    let P₁ := η₁.of.obj.curve.toBase
    let q₀ := pullback.map P₀ φ₀.left P₀ a₀.left (𝟙 _) v.left (𝟙 _)
      (by simp) (by
        rw [Category.comp_id]
        exact (congrArg (fun q : U ⟶ T₀ => q.left) p₀).symm)
    q₀ ≫ ε.hom.iso.hom.hom.curve.hom ≫ pullback.fst P₁ a₁.left =
        θ.hom.iso.hom.hom.curve.hom ≫ pullback.fst P₁ φ₁.left →
    have c₀ : a₀.op.toLoc ≫ v.op.toLoc = (v ≫ a₀).op.toLoc := rfl
    have c₁ : a₁.op.toLoc ≫ v.op.toLoc = (v ≫ a₁).op.toLoc := rfl
    ((markedMapSlicePseudofunctor sY n).map v.op.toLoc).toFunctor.mapIso ε =
      asIso (((markedMapSlicePseudofunctor sY n).mapComp a₀.op.toLoc v.op.toLoc).symm.hom.toNatTrans.app η₀) ≪≫
        eqToIso (congrArg (fun q => ((markedMapSlicePseudofunctor sY n).map q).toFunctor.obj η₀) c₀) ≪≫
        eqToIso (congrArg (fun q : U ⟶ T₀ => ((markedMapSlicePseudofunctor sY n).map q.op.toLoc).toFunctor.obj η₀) p₀) ≪≫
        θ ≪≫
        eqToIso (congrArg (fun q : U ⟶ T₁ => ((markedMapSlicePseudofunctor sY n).map q.op.toLoc).toFunctor.obj η₁) p₁).symm ≪≫
        eqToIso (congrArg (fun q => ((markedMapSlicePseudofunctor sY n).map q).toFunctor.obj η₁) c₁.symm) ≪≫
        asIso (((markedMapSlicePseudofunctor sY n).mapComp a₁.op.toLoc v.op.toLoc).hom.toNatTrans.app η₁) := by
  intro P₀ P₁ q₀ h c₀ c₁
  apply Iso.ext
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply PrestableMap.hom_ext
  apply PointedPrestableFamily.hom_ext
  change ((markedMapPull sY n v).map ε.hom).iso.hom.hom.curve.hom = _
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · exact marked_map_pullback_curve_fst_eq sY n v a₀ a₁ φ₀ φ₁ p₀ p₁ η₀ η₁ ε θ h
    · exact (marked_map_pullback_curve_base_eq sY n v a₀ a₁ φ₀ φ₁ p₀ p₁ η₀ η₁ ε θ).1
  · exact (marked_map_pullback_curve_base_eq sY n v a₀ a₁ φ₀ φ₁ p₀ p₁ η₀ η₁ ε θ).2

end HodgeAtoms.Stack
