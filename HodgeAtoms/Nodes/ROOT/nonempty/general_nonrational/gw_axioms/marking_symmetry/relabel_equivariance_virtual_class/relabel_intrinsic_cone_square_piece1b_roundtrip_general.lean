module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_stack
public import Mathlib.CategoryTheory.Equivalence

/-!
# The general round-trip lemma for the transport through `ShrinkHoms`

For an arbitrary pseudofunctor `F : LocallyDiscrete Schemeᵒᵖ ⥤ᵖ Cat` with locally small fibres
and two strong self-transformations `t t'` of `F`, this file records:

* the component functor of `shrinkTransport t ≫ shrinkTransport t'`, as a shrunk functor
  composition (`shrinkTransport_comp_app_toFunctor`), and its values on objects and morphisms
  (`shrinkTransport_comp_app_obj`, `shrinkTransport_comp_app_map`);
* that a fibrewise natural isomorphism between `t.app a ⋙ t'.app a` and the identity descends
  through the transport to a natural isomorphism between the transported composite and the
  identity (`shrinkTransport_comp_natIso`), and hence the transported composite is a
  fibrewise equivalence (`shrinkTransport_comp_app_isEquivalence`);
* that the transport of a fibrewise equivalence is a fibrewise equivalence
  (`shrinkTransport_app_isEquivalence`).

This is the general step under `markedCurveStackReindex`: reindexing the marked curve stack by
`σ` and then by `σ⁻¹` is isomorphic to the identity of `markedCurveStack n` (the reindexing
round trip of returns 29865/29927/29937), and both reindexings are fibrewise equivalences.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u v u₁

variable {F : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{v, u₁}} [∀ d, LocallySmall.{w} (F.obj d)]

/-- The component of `shrinkTransport t` on an object is the transport of the component of
`t`: the shrunk image of `t.app a` on the shrunk homomorphisms. -/
theorem shrinkTransport_app_toFunctor (t : F ⟶ F) (a : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((shrinkTransport t).app a).toFunctor =
      ShrinkHoms.inverse (F.obj a) ⋙ (t.app a).toFunctor ⋙
        ShrinkHoms.functor (F.obj a) := rfl

/-- The component of the composite of two transports, on an object. -/
theorem shrinkTransport_comp_app_obj (t t' : F ⟶ F) (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : ↥((Pseudofunctor.shrinkHoms.{w} F).obj a)) :
    ((shrinkTransport t ≫ shrinkTransport t').app a).toFunctor.obj x =
      (ShrinkHoms.functor (F.obj a)).obj
        ((t'.app a).toFunctor.obj
          ((ShrinkHoms.inverse (F.obj a)).obj
            ((ShrinkHoms.functor (F.obj a)).obj
              ((t.app a).toFunctor.obj
                ((ShrinkHoms.inverse (F.obj a)).obj x))))) := rfl

/-- The component of the composite of two transports, on a morphism. -/
theorem shrinkTransport_comp_app_map (t t' : F ⟶ F) (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {x y : ↥((Pseudofunctor.shrinkHoms.{w} F).obj a)} (f : x ⟶ y) :
    ((shrinkTransport t ≫ shrinkTransport t').app a).toFunctor.map f =
      (ShrinkHoms.functor (F.obj a)).map
        ((t'.app a).toFunctor.map
          ((ShrinkHoms.inverse (F.obj a)).map
            ((ShrinkHoms.functor (F.obj a)).map
              ((t.app a).toFunctor.map
                ((ShrinkHoms.inverse (F.obj a)).map f))))) := rfl

/-- The functor underlying the component of the composite transport, as a shrunk functor
composition. -/
theorem shrinkTransport_comp_app_toFunctor (t t' : F ⟶ F) (a : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((shrinkTransport t ≫ shrinkTransport t').app a).toFunctor =
      ShrinkHoms.inverse (F.obj a) ⋙ (t.app a).toFunctor ⋙ ShrinkHoms.functor (F.obj a) ⋙
        ShrinkHoms.inverse (F.obj a) ⋙ (t'.app a).toFunctor ⋙
          ShrinkHoms.functor (F.obj a) := by
  rw [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor, shrinkTransport_app_toFunctor,
    shrinkTransport_app_toFunctor]
  rfl

/-- A fibrewise natural isomorphism between `t.app a ⋙ t'.app a` and the identity descends
through the transport: the shrunk image of the composite underlying component is naturally
isomorphic to the identity of the shrunk category. The component at `x` is the image of the
component of `h` at `ShrinkHoms.inverse x` under `ShrinkHoms.functor`. Together with
`shrinkTransport_comp_app_toFunctor` this gives the transported composite component as
isomorphic to the identity. -/
def shrinkTransport_comp_natIso (t t' : F ⟶ F) (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (h : ((t.app a).toFunctor ⋙ (t'.app a).toFunctor) ≅ 𝟭 ↥(F.obj a)) :
    (ShrinkHoms.inverse (F.obj a) ⋙ (t.app a).toFunctor ⋙ ShrinkHoms.functor (F.obj a) ⋙
      ShrinkHoms.inverse (F.obj a) ⋙ (t'.app a).toFunctor ⋙
        ShrinkHoms.functor (F.obj a)) ≅
      𝟭 (ShrinkHoms (F.obj a)) :=
  NatIso.ofComponents
    (fun x => (ShrinkHoms.functor (F.obj a)).mapIso
      (h.app ((ShrinkHoms.inverse (F.obj a)).obj x)))
    (fun {x y} f => by
      simp only [Functor.comp_map, shrinkHoms_inverse_map_functor_map]
      simp only [Functor.mapIso_hom]
      rw [← Functor.comp_map (F := (t.app a).toFunctor)]
      conv_lhs => rw [← (ShrinkHoms.functor (F.obj a)).map_comp]
      have hNat2 : ∀ {X Y : ↥(F.obj a)} (φ : X ⟶ Y),
          ((t.app a).toFunctor ⋙ (t'.app a).toFunctor).map φ ≫ (h.app Y).hom =
            (h.app X).hom ≫ (𝟭 ↥(F.obj a)).map φ := fun φ => h.hom.naturality φ
      rw [hNat2 ((ShrinkHoms.inverse (F.obj a)).map f)]
      simp only [CategoryTheory.Functor.id_map]
      have hFunInv : (ShrinkHoms.functor (F.obj a)).map
          ((ShrinkHoms.inverse (F.obj a)).map f) = f := Equiv.apply_symm_apply _ _
      conv_rhs => rw [← hFunInv]
      conv_rhs => rw [← (ShrinkHoms.functor (F.obj a)).map_comp])

/-- The transported composite of two strong self-transformations, when the composite of the
underlying component functors is naturally isomorphic to the identity, is an equivalence of
the shrunk fibre categories. -/
theorem shrinkTransport_comp_app_isEquivalence (t t' : F ⟶ F) (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (h : ((t.app a).toFunctor ⋙ (t'.app a).toFunctor) ≅ 𝟭 ↥(F.obj a)) :
    ((shrinkTransport t ≫ shrinkTransport t').app a).toFunctor.IsEquivalence := by
  rw [shrinkTransport_comp_app_toFunctor]
  show (ShrinkHoms.inverse (F.obj a) ⋙ (t.app a).toFunctor ⋙
    ShrinkHoms.functor (F.obj a) ⋙ ShrinkHoms.inverse (F.obj a) ⋙
      (t'.app a).toFunctor ⋙ ShrinkHoms.functor (F.obj a)).IsEquivalence
  exact (CategoryTheory.Functor.isEquivalence_iff_of_iso
    (shrinkTransport_comp_natIso t t' a h)).mpr inferInstance

/-- The transport of a fibrewise equivalence is a fibrewise equivalence. -/
theorem shrinkTransport_app_isEquivalence (t : F ⟶ F) (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
    [h : (t.app a).toFunctor.IsEquivalence] :
    ((shrinkTransport t).app a).toFunctor.IsEquivalence := by
  rw [shrinkTransport_app_toFunctor]
  show (ShrinkHoms.inverse (F.obj a) ⋙ (t.app a).toFunctor ⋙
    ShrinkHoms.functor (F.obj a)).IsEquivalence
  infer_instance

end HodgeAtoms.Stack
