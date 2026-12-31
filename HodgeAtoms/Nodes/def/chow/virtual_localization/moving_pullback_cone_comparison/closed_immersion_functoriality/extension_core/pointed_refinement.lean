module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pair_cover
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.affine_compare

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

open Bicategory
open TauCeti.Stack (twoFiberProduct)

set_option quotPrecheck false in
local notation "sm(" f ")" => (show (schemeStack _).toSchPseudofunctor ⟶ (schemeStack _).toSchPseudofunctor from HodgeAtoms.schemeStackMap f)

/-- Refine a given pair of centre maps over the base to a common affine ambient chart.
The smooth comparison on the second ambient extends the prescribed pair, and the first
ambient projection is étale with Cartesian centre square. -/
theorem coneSpecialization_pointedRefinement {G : SchPseudofunctor.{0}}
    {P₁ P₂ U₁ U₂ V : Scheme.{0}} [IsAffine P₁]
    (L : (schemeStack P₂).toSchPseudofunctor ⟶ G)
    (A : (schemeStack P₁).toSchPseudofunctor ⟶ G)
    (hL : IsRepresentableWith (HoldsViaSome @Smooth) L)
    (i₁ : U₁ ⟶ P₁) [IsClosedImmersion i₁] (i₂ : U₂ ⟶ P₂)
    (p₁ : V ⟶ U₁) [Etale p₁] (p₂ : V ⟶ U₂) [Etale p₂]
    (e : (L.app ⟨op V⟩).toFunctor.obj (schemePt (p₂ ≫ i₂)) ≅
      (A.app ⟨op V⟩).toFunctor.obj (schemePt (p₁ ≫ i₁)))
    {K : Type} [Field K] (x : Spec (.of K) ⟶ V) :
    let z : (twoFiberProduct.{1, 0} L A).obj ⟨op V⟩ :=
      ⟨schemePt (p₂ ≫ i₂), schemePt (p₁ ≫ i₁), e⟩
    ∃ (D : Scheme.{0}) (h : D ⟶ P₁) (_ : Smooth h) (s : D ⟶ P₂)
      (c : sm(s) ≫ L ≅ sm(h) ≫ A)
      (Y : Scheme.{0}) (q : Y ⟶ V) (_ : Etale q) (w : Y ⟶ D),
      w ≫ s = q ≫ p₂ ≫ i₂ ∧ w ≫ h = q ≫ p₁ ≫ i₁ ∧
      Nonempty ((twoFiberProduct.map.{1, 0} L A q.op).obj z ≅
        ((twoFiberProduct.lift.{1, 0} L A sm(s) sm(h) c).app ⟨op Y⟩).toFunctor.obj (schemePt w)) ∧
      ∃ (B : CommRingCat.{0}) (W : Scheme.{0}) (j : W ⟶ Spec B) (_ : IsClosedImmersion j)
        (u : W ⟶ Y) (_ : IsOpenImmersion u) (t : Spec B ⟶ D),
        Etale (t ≫ h) ∧ IsPullback j (u ≫ q ≫ p₁) (t ≫ h) i₁ ∧ j ≫ t = u ≫ w ∧
        ∃ (K' : Type) (_ : Field K') (r : Spec (.of K') ⟶ Spec (.of K)) (y : Spec (.of K') ⟶ W),
          y ≫ u ≫ q = r ≫ x := by
  intro z
  obtain ⟨D, h, sh, s, _, c, Y, q, w, eq, sur, es, eh, iso⟩ :=
    coneSpecialization_pairCover L A (@Smooth) hL (p₂ ≫ i₂) (p₁ ≫ i₁) e
  refine ⟨D, h, sh, s, c, Y, q, eq, w, es, eh, iso, ?_⟩
  obtain ⟨a, _⟩ := (inferInstance : Surjective (pullback.fst x q)).surj
    (Classical.arbitrary (Spec (CommRingCat.of K)))
  let l := (pullback x q).fromSpecResidueField a
  obtain ⟨B, W, f, ef, j, cj, u, ou, y, t, sq, ht, ej, ey⟩ :=
    coneSpecialization_affineCompare i₁ (q ≫ p₁) h w (eh.trans (Category.assoc _ _ _).symm)
      (l ≫ pullback.snd x q)
  refine ⟨B, W, j, cj, u, ou, t, ht.symm ▸ ef, ?_, ej, (pullback x q).residueField a,
    inferInstance, l ≫ pullback.fst x q, y, ?_⟩
  · rwa [ht]
  · exact (Category.assoc y u q).symm.trans ((congrArg (fun m => m ≫ q) ey).trans
      ((Category.assoc l (pullback.snd x q) q).trans
        ((congrArg (fun m => l ≫ m) (pullback.condition (f := x) (g := q)).symm).trans
          (Category.assoc l (pullback.fst x q) x).symm)))

end HodgeAtoms.Stack
