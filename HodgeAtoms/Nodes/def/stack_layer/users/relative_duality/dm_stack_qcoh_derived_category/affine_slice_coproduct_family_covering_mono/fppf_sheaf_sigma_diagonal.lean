module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

import Mathlib.CategoryTheory.Sites.Limits
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono.fppf_sheaf_sigma_colimit

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

/-- Representability of the diagonal of a sheaf can be checked over the summands of a
disjoint union of schemes. -/
@[blueprint "fppf_sheaf_sigma_diagonal"]
theorem fppfSheaf_sigma_representableDiagonal {I : Type v} [Small.{u} I]
    (X : I → Scheme.{u}) (F : I → Sheaf Scheme.fppfTopology.{u} (Type u))
    (q : ∀ i, (F i).obj ⟶ yoneda.obj (X i))
    (S : Sheaf Scheme.fppfTopology.{u} (Type u)) (p : S.obj ⟶ yoneda.obj (∐ X))
    (j : ∀ i, F i ⟶ S)
    (h : ∀ i, IsPullback (j i).hom (q i) p (yoneda.map (Sigma.ι X i)))
    (hF : ∀ i, RepresentableDiagonal (F i).obj) :
    RepresentableDiagonal S.obj := by
  apply representableDiagonal_iff.mpr
  intro U f V g
  let J := Scheme.fppfTopology.{u}
  let f' : J.yoneda.obj U ⟶ S := ObjectProperty.homMk f
  let g' : J.yoneda.obj V ⟶ S := ObjectProperty.homMk g
  let P := pullback f' g'
  let a : P.obj ⟶ yoneda.obj U := (pullback.fst f' g').hom
  let b : P.obj ⟶ yoneda.obj V := (pullback.snd f' g').hom
  have hp : IsPullback a b f g :=
    (IsPullback.of_hasPullback f' g').map (sheafToPresheaf J (Type u))
  -- Over X i the two test schemes have scheme pullbacks, since j i is a
  -- base change of a morphism of schemes. Take their fibre product over F i.
  have pieces (i : I) : ∃ (W : Scheme.{u}) (m : yoneda.obj W ⟶ P.obj)
      (r : yoneda.obj W ⟶ yoneda.obj (X i)),
      IsPullback m r (a ≫ f ≫ p) (yoneda.map (Sigma.ι X i)) := by
    have e : yoneda.relativelyRepresentable (j i).hom :=
      MorphismProperty.of_isPullback (h i).flip
        (Functor.relativelyRepresentable.map yoneda (Sigma.ι X i))
    have d := (hF i).relativelyRepresentable (e.fst f)
    let x := d.fst (e.fst g)
    let y := yoneda.map (d.snd (e.fst g))
    let u₁ := yoneda.map (e.snd f)
    let v₁ := yoneda.map (e.snd g)
    have outer : IsPullback x (y ≫ v₁) (u₁ ≫ f) g := by
      have hh := (d.isPullback (e.fst g)).paste_vert (e.isPullback g)
      rw [e.w f] at hh
      exact hh
    have w : (x ≫ u₁) ≫ f = (y ≫ v₁) ≫ g := (Category.assoc _ _ _).trans outer.w
    let m := hp.lift _ _ w
    have top : IsPullback x m u₁ a := by
      refine IsPullback.of_bot ?_ (hp.lift_fst _ _ w).symm hp
      rw [show m ≫ b = _ from hp.lift_snd _ _ w]
      exact outer
    exact ⟨_, m, _, top.flip.paste_vert ((e.isPullback f).flip.paste_vert (h i))⟩
  choose W m r hW using pieces
  -- Both the pullback sheaf and the scheme coproduct represent the same cofan.
  let H := fun i => J.yoneda.obj (W i)
  let k : ∀ i, H i ⟶ P := fun i => ObjectProperty.homMk (m i)
  obtain ⟨hc⟩ := fppfSheaf_sigma_isColimit X H r P (a ≫ f ≫ p) k hW
  let l : ∀ i, H i ⟶ J.yoneda.obj (∐ W) := fun i => J.yoneda.map (Sigma.ι W i)
  obtain ⟨hl⟩ := fppfSheaf_sigma_isColimit W H (fun i => 𝟙 _) (J.yoneda.obj (∐ W))
    (𝟙 _) l (fun i => IsPullback.id_vert (yoneda.map (Sigma.ι W i)))
  let E : P.obj ≅ yoneda.obj (∐ W) :=
    (sheafToPresheaf J (Type u)).mapIso (hc.coconePointUniqueUpToIso hl)
  refine ⟨∐ W, yoneda.preimage (E.inv ≫ b), E.inv ≫ a, ?_⟩
  rw [yoneda.map_preimage]
  exact hp.of_iso E (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
    (by simp) (by simp)

end HodgeAtoms.Stack
