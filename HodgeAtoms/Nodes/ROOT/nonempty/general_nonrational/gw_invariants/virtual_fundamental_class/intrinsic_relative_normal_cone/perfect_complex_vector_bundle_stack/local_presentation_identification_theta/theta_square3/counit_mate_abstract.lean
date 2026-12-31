module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
import TauCeti.CategoryTheory.Adjunction.Mates

public section

open CategoryTheory

namespace HodgeAtoms.Stack

variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  {a a' b b' : Type*} [Category* a] [Category* a'] [Category* b] [Category* b']

/-- For a composite adjunction, the transpose of `G.map ε ≫ t` is the image of the transpose
of `t` under the right adjoint. -/
theorem comp_homEquiv_map_counit_comp {v : A ⥤ B} {v_ : B ⥤ A} (adjv : v ⊣ v_)
    {G : B ⥤ B'} {G_ : B' ⥤ B} (adjG : G ⊣ G_) (M : B) (N : B') (t : G.obj M ⟶ N) :
    (adjv.comp adjG).homEquiv (v_.obj M) N (G.map (adjv.counit.app M) ≫ t) =
      v_.map (adjG.homEquiv M N t) := by
  rw [Adjunction.comp_homEquiv]
  change adjv.homEquiv _ _ (adjG.homEquiv _ _ (G.map (adjv.counit.app M) ≫ t)) = _
  have hc : adjv.homEquiv _ _ (adjv.counit.app M) = 𝟙 (v_.obj M) := by
    rw [Adjunction.homEquiv_unit]
    exact adjv.right_triangle_components M
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  exact (congrArg (· ≫ v_.map (adjG.homEquiv M N t)) hc).trans (Category.id_comp _)

/-- For a composite adjunction, the transpose of `G.map p ≫ ε` is the transpose of `p`. -/
theorem comp_homEquiv_map_comp_counit {g : A ⥤ A'} {g_ : A' ⥤ A} (adjg : g ⊣ g_)
    {G : A' ⥤ B'} {G_ : B' ⥤ A'} (adjG : G ⊣ G_) (X : A) (N : B')
    (p : g.obj X ⟶ G_.obj N) :
    (adjg.comp adjG).homEquiv X N (G.map p ≫ adjG.counit.app N) = adjg.homEquiv X _ p := by
  rw [Adjunction.comp_homEquiv]
  change adjg.homEquiv _ _ (adjG.homEquiv _ _ (G.map p ≫ adjG.counit.app N)) = _
  have hc : adjG.homEquiv _ _ (adjG.counit.app N) = 𝟙 (G_.obj N) := by
    rw [Adjunction.homEquiv_unit]
    exact adjG.right_triangle_components N
  rw [Adjunction.homEquiv_naturality_left]
  exact congrArg (adjg.homEquiv X _) ((congrArg (p ≫ ·) hc).trans (Category.comp_id _))

/-- The counit form of a base change map computed on underlying objects. Two squares of
adjunctions are given, one for `A, A', B, B'` and one for the categories `a, a', b, b'` of
underlying objects; the pullbacks `gE`, `gF` are identified with restrictions `sE`, `sF`, and
these identifications have the expected transposes on underlying objects (`mE`, `mF`); the
comparison `σ` of the two composite pullbacks lies over `α` (`hσ`). Then a map
`h : sE (v_ M) ⟶ v'_ (sF M)` whose underlying map is the base change map of `α` (`hh`) is the
base change map of `σ`. -/
theorem counit_mate_of_underlying
    {gE : A ⥤ A'} {gE_ : A' ⥤ A} (adjE : gE ⊣ gE_)
    {gF : B ⥤ B'} {gF_ : B' ⥤ B} (adjF : gF ⊣ gF_)
    {v : A ⥤ B} {v_ : B ⥤ A} (adjv : v ⊣ v_)
    {v' : A' ⥤ B'} {v'_ : B' ⥤ A'} (adjv' : v' ⊣ v'_)
    {sE : A ⥤ A'} (bE : gE ≅ sE) {sF : B ⥤ B'} (bF : gF ≅ sF)
    (U : A ⥤ a) (U' : A' ⥤ a') (W : B ⥤ b) (W' : B' ⥤ b') [U.Faithful]
    {GE : a ⥤ a'} {GE_ : a' ⥤ a} (aE : GE ⊣ GE_)
    {GF : b ⥤ b'} {GF_ : b' ⥤ b} (aF : GF ⊣ GF_)
    {V : a ⥤ b} {V_ : b ⥤ a} (aV : V ⊣ V_)
    {V' : a' ⥤ b'} {V'_ : b' ⥤ a'} (aV' : V' ⊣ V'_)
    (σ : gE ⋙ v' ⟶ v ⋙ gF) (α : GE ⋙ V' ⟶ V ⋙ GF)
    (kE : gE_ ⋙ U ≅ U' ⋙ GE_) (kF : gF_ ⋙ W ≅ W' ⋙ GF_)
    (kv : v_ ⋙ U ≅ W ⋙ V_) (kv' : v'_ ⋙ U' ≅ W' ⋙ V'_)
    (lE : sE ⋙ U' ≅ U ⋙ GE) (lF : sF ⋙ W' ≅ W ⋙ GF)
    (mE : ∀ X, U.map (adjE.homEquiv _ _ (bE.hom.app X)) ≫ kE.hom.app (sE.obj X) ≫
      GE_.map (lE.hom.app X) = aE.unit.app (U.obj X))
    (mF : ∀ X, W.map (adjF.homEquiv _ _ (bF.hom.app X)) ≫ kF.hom.app (sF.obj X) ≫
      GF_.map (lF.hom.app X) = aF.unit.app (W.obj X))
    (hσ : ∀ X N (k : gF.obj (v.obj X) ⟶ N),
      U.map ((adjE.comp adjv').homEquiv X N (σ.app X ≫ k)) ≫ kE.hom.app (v'_.obj N) ≫
        GE_.map (kv'.hom.app N) =
      U.map ((adjv.comp adjF).homEquiv X N k) ≫ kv.hom.app (gF_.obj N) ≫
        V_.map (kF.hom.app N) ≫
        (conjugateEquiv (aV.comp aF) (aE.comp aV') α).app (W'.obj N))
    (M : B) (h : sE.obj (v_.obj M) ⟶ v'_.obj (sF.obj M))
    (hh : U'.map h ≫ kv'.hom.app (sF.obj M) ≫ V'_.map (lF.hom.app M) =
      lE.hom.app (v_.obj M) ≫ GE.map (kv.hom.app M) ≫
        aV'.homEquiv _ _ (α.app (V_.obj (W.obj M)) ≫ GF.map (aV.counit.app (W.obj M)))) :
    v'.map h ≫ adjv'.counit.app (sF.obj M) =
      v'.map (bE.inv.app (v_.obj M)) ≫ σ.app (v_.obj M) ≫
        bF.hom.app (v.obj (v_.obj M)) ≫ sF.map (adjv.counit.app M) := by
  -- the set-level computation
  have hset : aE.unit.app (V_.obj (W.obj M)) ≫ GE_.map (aV'.homEquiv _ _
        (α.app (V_.obj (W.obj M)) ≫ GF.map (aV.counit.app (W.obj M)))) =
      V_.map (aF.unit.app (W.obj M)) ≫
        (conjugateEquiv (aV.comp aF) (aE.comp aV') α).app (GF.obj (W.obj M)) := by
    have h1 := Adjunction.homEquiv_conjugateEquiv (aV.comp aF) (aE.comp aV') α
      (GF.map (aV.counit.app (W.obj M)))
    have h2 : (aV.comp aF).homEquiv (V_.obj (W.obj M)) _ (GF.map (aV.counit.app (W.obj M))) =
        V_.map (aF.unit.app (W.obj M)) := by
      refine (congrArg ((aV.comp aF).homEquiv _ _) (Category.comp_id _).symm).trans
        ((comp_homEquiv_map_counit_comp aV aF (W.obj M) _ (𝟙 (GF.obj (W.obj M)))).trans ?_)
      rw [Adjunction.homEquiv_id]
    rw [h2] at h1
    refine Eq.trans ?_ h1.symm
    rw [Adjunction.comp_homEquiv]
    exact (Adjunction.homEquiv_unit _ _ _ _).symm
  -- the left side
  have hL : U.map (adjE.homEquiv _ _ (bE.hom.app (v_.obj M) ≫ h)) ≫
        kE.hom.app (v'_.obj (sF.obj M)) ≫ GE_.map (kv'.hom.app (sF.obj M)) ≫
        GE_.map (V'_.map (lF.hom.app M)) =
      kv.hom.app M ≫ V_.map (aF.unit.app (W.obj M)) ≫
        (conjugateEquiv (aV.comp aF) (aE.comp aV') α).app (GF.obj (W.obj M)) := by
    have n1 := kE.hom.naturality h
    have n2 := aE.unit.naturality (kv.hom.app M)
    dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at n1 n2
    rw [Adjunction.homEquiv_naturality_right, U.map_comp, Category.assoc, reassoc_of% n1,
      ← GE_.map_comp, ← GE_.map_comp, hh, GE_.map_comp, GE_.map_comp, ← hset,
      reassoc_of% n2, ← reassoc_of% (mE (v_.obj M))]
    rfl
  -- the right side
  have hR : U.map ((adjE.comp adjv').homEquiv _ _ (σ.app (v_.obj M) ≫
          gF.map (adjv.counit.app M) ≫ bF.hom.app M)) ≫
        kE.hom.app (v'_.obj (sF.obj M)) ≫ GE_.map (kv'.hom.app (sF.obj M)) ≫
        GE_.map (V'_.map (lF.hom.app M)) =
      kv.hom.app M ≫ V_.map (aF.unit.app (W.obj M)) ≫
        (conjugateEquiv (aV.comp aF) (aE.comp aV') α).app (GF.obj (W.obj M)) := by
    have n1 := kv.hom.naturality (adjF.homEquiv _ _ (bF.hom.app M))
    have n2 := (conjugateEquiv (aV.comp aF) (aE.comp aV') α).naturality (lF.hom.app M)
    have s := hσ (v_.obj M) (sF.obj M) (gF.map (adjv.counit.app M) ≫ bF.hom.app M)
    rw [comp_homEquiv_map_counit_comp] at s
    dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at n1 n2 s
    rw [reassoc_of% s, reassoc_of% n1, ← n2, ← mF M]
    simp only [Functor.map_comp, Category.assoc]
  have key : adjE.homEquiv _ _ (bE.hom.app (v_.obj M) ≫ h) =
      (adjE.comp adjv').homEquiv _ _ (σ.app (v_.obj M) ≫
          gF.map (adjv.counit.app M) ≫ bF.hom.app M) := by
    apply U.map_injective
    refine (cancel_mono (kE.hom.app (v'_.obj (sF.obj M)) ≫ GE_.map (kv'.hom.app (sF.obj M)) ≫
        GE_.map (V'_.map (lF.hom.app M)))).mp ?_
    exact hL.trans hR.symm
  rw [← comp_homEquiv_map_comp_counit adjE adjv'] at key
  have key' := ((adjE.comp adjv').homEquiv _ _).injective key
  have n3 := bF.hom.naturality (adjv.counit.app M)
  dsimp only [Functor.comp_obj, Functor.id_obj] at n3
  rw [← n3, ← key', v'.map_comp, Category.assoc, ← v'.map_comp_assoc, Iso.inv_hom_id_app,
    v'.map_id, Category.id_comp]

end HodgeAtoms.Stack
