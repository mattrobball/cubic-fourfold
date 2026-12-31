module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_point_nat

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
  AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The explicit isomorphism of projective-bundle section presheaves for `F ⊗ L` and
for `F`, by composing a section with the pointwise twist isomorphism. -/
noncomputable def stackProjectiveBundleTwistSectionsIso {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsDeligneMumford Y.X)
    {ρ : ℕ} (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ)
    (L : StackFiniteLocallyFreeModule Y.X)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1) :
    let FL := stackFiniteLocallyFree_tensor F L
    let hFL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (FL.pullback x).rank t = ρ :=
      fun x t => (FiniteLocallyFreeSheaf.rank_tensor_apply (F.pullback x) (L.pullback x) t).trans
        ((congrArg₂ (· * ·) (hF x t) (hL x t)).trans (mul_one ρ))
    stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale FL)
        (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL) ≅
      stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) := by
  intro FL hFL
  let A := cartesianSchemeSections (projectiveBundleTestπ hY
    (stackFiniteLocallyFree_toEtale FL)
    (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL))
    (fun ⦃_ _⦄ f => projectiveBundleTestMap_isPullback hY _ _ f)
  let A' := cartesianSchemeSections (projectiveBundleTestπ hY
    (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF))
    (fun ⦃_ _⦄ f => projectiveBundleTestMap_isPullback hY _ _ f)
  let i (x : Y.X.toSchPseudofunctor.CoGrothendieck) : A.obj (op x) ≃ A'.obj (op x) :=
    { toFun := fun s => ⟨s.val ≫ (stackProjectiveBundleTwistPointIso Y hY F hF L hL x).hom, by
        change (s.val ≫ (stackProjectiveBundleTwistPointIso Y hY F hF L hL x).hom) ≫
            (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale F)
              (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).app x = 𝟙 _
        rw [Category.assoc, stackProjectiveBundleTwistPointIso_over]
        exact s.property⟩
      invFun := fun t => ⟨t.val ≫ (stackProjectiveBundleTwistPointIso Y hY F hF L hL x).inv, by
        change (t.val ≫ (stackProjectiveBundleTwistPointIso Y hY F hF L hL x).inv) ≫
            (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale FL)
              (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL)).app x = 𝟙 _
        have hov : (stackProjectiveBundleTwistPointIso Y hY F hF L hL x).hom ≫
            (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale F)
              (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).app x =
            (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale FL)
              (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL)).app x :=
          stackProjectiveBundleTwistPointIso_over Y hY F hF L hL x
        have hinv : (stackProjectiveBundleTwistPointIso Y hY F hF L hL x).inv ≫
            (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale FL)
              (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL)).app x =
            (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale F)
              (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).app x :=
          (Iso.inv_comp_eq _).mpr hov.symm
        rw [Category.assoc, hinv]
        exact t.property⟩
      left_inv := fun s => Subtype.ext (by simp)
      right_inv := fun t => Subtype.ext (by simp) }
  refine NatIso.ofComponents (fun x => Equiv.toIso (i x.unop)) ?_
  intro x z a
  ext s
  apply Subtype.ext
  apply (projectiveBundleTestMap_isPullback hY (stackFiniteLocallyFree_toEtale F)
    (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) a.unop).hom_ext
  · change ((A.map a s).val ≫ (stackProjectiveBundleTwistPointIso Y hY F hF L hL z.unop).hom) ≫
        (projectiveBundleTestFun hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).map a.unop =
      (A'.map a (i x.unop s)).val ≫
        (projectiveBundleTestFun hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).map a.unop
    have hp : (A.map a s).val ≫ (projectiveBundleTestFun hY
          (stackFiniteLocallyFree_toEtale FL)
          (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL)).map a.unop =
        (Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor).map a.unop ≫ s.val :=
      (projectiveBundleTestMap_isPullback hY (stackFiniteLocallyFree_toEtale FL)
        (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL) a.unop).lift_fst _ _ _
    have hq : (A'.map a (i x.unop s)).val ≫ (projectiveBundleTestFun hY
          (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).map a.unop =
        (Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor).map a.unop ≫
          (i x.unop s).val :=
      (projectiveBundleTestMap_isPullback hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) a.unop).lift_fst _ _ _
    rw [Category.assoc,
      (stackProjectiveBundleTwistPointIso_map Y hY F hF L hL a.unop).symm,
      ← Category.assoc, hp, hq, Category.assoc]
    rfl
  · change ((A.map a s).val ≫ (stackProjectiveBundleTwistPointIso Y hY F hF L hL z.unop).hom) ≫
        (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).app z.unop =
      (A'.map a (i x.unop s)).val ≫
        (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).app z.unop
    rw [Category.assoc, stackProjectiveBundleTwistPointIso_over]
    exact (A.map a s).property.trans (A'.map a (i x.unop s)).property.symm

/-- The component of `stackProjectiveBundleTwistSectionsIso` at a test object composes
the section with the pointwise twist isomorphism. -/
theorem stackProjectiveBundleTwistSectionsIso_hom_app_val {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsDeligneMumford Y.X)
    {ρ : ℕ} (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ)
    (L : StackFiniteLocallyFreeModule Y.X)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck)
    (s : (stackProjectiveBundleSections hY
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F L))
      (stackFiniteLocallyFree_toEtale_hasRank hY (stackFiniteLocallyFree_tensor F L) ρ
        (fun x t => (FiniteLocallyFreeSheaf.rank_tensor_apply (F.pullback x) (L.pullback x) t).trans
          ((congrArg₂ (· * ·) (hF x t) (hL x t)).trans (mul_one ρ))))).obj (op x)) :
    ((stackProjectiveBundleTwistSectionsIso Y hY F hF L hL).hom.app (op x) s).val =
      s.val ≫ (stackProjectiveBundleTwistPointIso Y hY F hF L hL x).hom := by rfl

/-- The presheaves of projective-bundle sections for `F ⊗ L` and for `F` are
isomorphic, by composing a section with the pointwise twist isomorphism. -/
theorem stackProjectiveBundleTwistSections_iso {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsDeligneMumford Y.X)
    {ρ : ℕ} (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ)
    (L : StackFiniteLocallyFreeModule Y.X)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1) :
    let FL := stackFiniteLocallyFree_tensor F L
    let hFL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (FL.pullback x).rank t = ρ :=
      fun x t => (FiniteLocallyFreeSheaf.rank_tensor_apply (F.pullback x) (L.pullback x) t).trans
        ((congrArg₂ (· * ·) (hF x t) (hL x t)).trans (mul_one ρ))
    Nonempty (stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale FL)
        (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL) ≅
      stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)) := by
  intro FL hFL
  exact ⟨stackProjectiveBundleTwistSectionsIso Y hY F hF L hL⟩

end HodgeAtoms.Stack
