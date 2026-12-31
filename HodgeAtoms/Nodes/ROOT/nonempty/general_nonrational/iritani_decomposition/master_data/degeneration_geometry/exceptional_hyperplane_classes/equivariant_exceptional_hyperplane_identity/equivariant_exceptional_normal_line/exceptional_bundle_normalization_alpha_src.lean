module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open AlgebraicGeometry CategoryTheory Scheme.Modules

universe u

namespace HodgeAtoms

local notation "pback" => Scheme.Modules.pullback

/-- Pullback coherence for `exceptional_bundle_normalization`, in the abstract form of a
diagram of schemes: given commuting squares `j ≫ πB = πC ≫ i`, `b ≫ pI = πB`,
`eHat ≫ F = j ≫ b`, `eHat ≫ p = πC ≫ e`, `F ≫ pI = p ≫ e' ≫ i`, with `e'` inverse to `e`,
the two composites of pullback comparison isomorphisms with the pullbacks of a morphism
`ψ : e^* G ⟶ i^* T`, from `(πC ≫ e)^* G` to `eHat^* F^* pI^* T`, agree. -/
theorem exceptionalBundleNormalizationCoherence {X Z B Y Bl PI P : Scheme.{u}}
    (πC : X ⟶ Z) (e : Z ⟶ B) (e' : B ⟶ Z) (i : Z ⟶ Y) (j : X ⟶ Bl) (πB : Bl ⟶ Y)
    (b : Bl ⟶ PI) (pI : PI ⟶ Y) (eHat : X ⟶ P) (p : P ⟶ B) (F : P ⟶ PI)
    (hsq1 : j ≫ πB = πC ≫ i) (hb : b ≫ pI = πB) (hF : eHat ≫ F = j ≫ b)
    (hp : eHat ≫ p = πC ≫ e) (hsq : F ≫ pI = p ≫ (e' ≫ i)) (hinv : e' ≫ e = 𝟙 B)
    (hinv' : e ≫ e' = 𝟙 Z) (G : B.Modules) (T : Y.Modules)
    (ψ : (pback e).obj G ⟶ (pback i).obj T) :
    (pullbackComp πC e).inv.app G ≫ (pback πC).map ψ ≫ (pullbackComp πC i).hom.app T ≫
      (pullbackCongr hsq1.symm).hom.app T ≫ (pullbackComp j πB).inv.app T ≫
      (pback j).map ((pullbackCongr hb.symm).hom.app T ≫ (pullbackComp b pI).inv.app T) ≫
      (pullbackComp j b).hom.app ((pback pI).obj T) ≫
      (pullbackCongr hF.symm).hom.app ((pback pI).obj T) ≫
      (pullbackComp eHat F).inv.app ((pback pI).obj T) =
    (pullbackCongr hp.symm).hom.app G ≫ (pullbackComp eHat p).inv.app G ≫
      (pback eHat).map ((pback p).map ((pullbackId B).inv.app G ≫
        (pullbackCongr hinv).inv.app G ≫ (pullbackComp e' e).inv.app G ≫ (pback e').map ψ ≫
        (pullbackComp e' i).hom.app T) ≫
        (pullbackComp p (e' ≫ i)).hom.app T ≫ (pullbackCongr hsq.symm).hom.app T ≫
        (pullbackComp F pI).inv.app T) := by
  -- Generic facts about the comparison isomorphisms.
  have hcrefl : ∀ {X' Y' : Scheme.{u}} {f : X' ⟶ Y'} (h : f = f) (M : Y'.Modules),
      (pullbackCongr h).hom.app M = 𝟙 _ := by
    intro X' Y' f h M
    simp [pullbackCongr]
  have hcc : ∀ {X' Y' : Scheme.{u}} {f g k : X' ⟶ Y'} (h1 : f = g) (h2 : g = k)
      (M : Y'.Modules),
      (pullbackCongr h1).hom.app M ≫ (pullbackCongr h2).hom.app M =
        (pullbackCongr (h1.trans h2)).hom.app M := by
    intro X' Y' f g k h1 h2 M
    subst h1 h2
    simp [pullbackCongr]
  have hcc' : ∀ {X' Y' : Scheme.{u}} {f g k : X' ⟶ Y'} (h1 : f = g) (h2 : g = k)
      (M : Y'.Modules) {Q : X'.Modules} (w : (pback k).obj M ⟶ Q),
      (pullbackCongr h1).hom.app M ≫ (pullbackCongr h2).hom.app M ≫ w =
        (pullbackCongr (h1.trans h2)).hom.app M ≫ w := by
    intro X' Y' f g k h1 h2 M Q w
    subst h1 h2
    simp [pullbackCongr]
  have hEN : ∀ {X' Y' : Scheme.{u}} {f g : X' ⟶ Y'} (h : f = g) {M M' : Y'.Modules}
      (w : M ⟶ M'),
      (pullbackCongr h).hom.app M ≫ (pback g).map w =
        (pback f).map w ≫ (pullbackCongr h).hom.app M' := by
    intro X' Y' f g h M M' w
    exact ((pullbackCongr h).hom.naturality w).symm
  have hN : ∀ {X' Y' Z' : Scheme.{u}} (f : X' ⟶ Y') (g : Y' ⟶ Z') {M M' : Z'.Modules}
      (w : M ⟶ M'),
      (pback f).map ((pback g).map w) ≫ (pullbackComp f g).hom.app M' =
        (pullbackComp f g).hom.app M ≫ (pback (f ≫ g)).map w := by
    intro X' Y' Z' f g M M' w
    exact (pullbackComp f g).hom.naturality w
  have hCC : ∀ {X' Y' Z' : Scheme.{u}} {a a' : X' ⟶ Y'} (h : a = a') (f : Y' ⟶ Z')
      (M : Z'.Modules),
      (pullbackCongr h).hom.app ((pback f).obj M) ≫ (pullbackComp a' f).hom.app M =
        (pullbackComp a f).hom.app M ≫
          (pullbackCongr (show a ≫ f = a' ≫ f by rw [h])).hom.app M := by
    intro X' Y' Z' a a' h f M
    subst h
    simp [pullbackCongr]
  have hMC : ∀ {X' Y' Z' : Scheme.{u}} (f : X' ⟶ Y') {a a' : Y' ⟶ Z'} (h : a = a')
      (M : Z'.Modules),
      (pback f).map ((pullbackCongr h).hom.app M) ≫ (pullbackComp f a').hom.app M =
        (pullbackComp f a).hom.app M ≫
          (pullbackCongr (show f ≫ a = f ≫ a' by rw [h])).hom.app M := by
    intro X' Y' Z' f a a' h M
    subst h
    simp [pullbackCongr]
  have hMCi : ∀ {X' Y' Z' : Scheme.{u}} (f : X' ⟶ Y') {a a' : Y' ⟶ Z'} (h : a = a')
      (M : Z'.Modules),
      (pback f).map ((pullbackCongr h).inv.app M) ≫ (pullbackComp f a).hom.app M =
        (pullbackComp f a').hom.app M ≫
          (pullbackCongr (show f ≫ a' = f ≫ a by rw [h])).hom.app M := by
    intro X' Y' Z' f a a' h M
    subst h
    simp [pullbackCongr]
  have hA : ∀ {X' Y' Z' W' : Scheme.{u}} (f : X' ⟶ Y') (g : Y' ⟶ Z') (h : Z' ⟶ W')
      (M : W'.Modules),
      (pback f).map ((pullbackComp g h).hom.app M) ≫ (pullbackComp f (g ≫ h)).hom.app M =
        (pullbackComp f g).hom.app ((pback h).obj M) ≫ (pullbackComp (f ≫ g) h).hom.app M ≫
          (pullbackCongr (Category.assoc f g h)).hom.app M := by
    intro X' Y' Z' W' f g h M
    rw [pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app]
    simp [pullbackCongr]
  have hB : ∀ {X' Y' Z' W' : Scheme.{u}} (f : X' ⟶ Y') (g : Y' ⟶ Z') (h : Z' ⟶ W')
      (M : W'.Modules),
      (pullbackComp f (g ≫ h)).inv.app M ≫ (pback f).map ((pullbackComp g h).inv.app M) ≫
        (pullbackComp f g).hom.app ((pback h).obj M) ≫ (pullbackComp (f ≫ g) h).hom.app M =
        (pullbackCongr (Category.assoc f g h).symm).hom.app M := by
    intro X' Y' Z' W' f g h M
    rw [pseudofunctor_associativity_app]
    simp [pullbackCongr]
  have hC : ∀ {X' Y' Z' W' : Scheme.{u}} (f : X' ⟶ Y') (g : Y' ⟶ Z') (h : Z' ⟶ W')
      (M : W'.Modules),
      (pback f).map ((pullbackComp g h).inv.app M) ≫
          (pullbackComp f g).hom.app ((pback h).obj M) =
        (pullbackComp f (g ≫ h)).hom.app M ≫
          (pullbackCongr (Category.assoc f g h).symm).hom.app M ≫
          (pullbackComp (f ≫ g) h).inv.app M := by
    intro X' Y' Z' W' f g h M
    rw [← cancel_epi ((pullbackComp f (g ≫ h)).inv.app M)]
    simp only [Iso.inv_hom_id_app_assoc]
    rw [← cancel_mono ((pullbackComp (f ≫ g) h).hom.app M)]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact hB f g h M
  have hIdC : ∀ {X' Y' : Scheme.{u}} (f : X' ⟶ Y') (M : Y'.Modules),
      (pback f).map ((pullbackId Y').inv.app M) ≫ (pullbackComp f (𝟙 Y')).hom.app M =
        (pullbackCongr (Category.comp_id f).symm).hom.app M := by
    intro X' Y' f M
    rw [← cancel_mono ((pullbackCongr (Category.comp_id f)).hom.app M), Category.assoc,
      pullbackComp_id_hom, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    simp [pullbackCongr]
  -- The comparison of `ψ` pulled back along `πC` and along `(πC ≫ e) ≫ e' = πC`.
  have hr : (πC ≫ e) ≫ e' = πC := by rw [Category.assoc, hinv', Category.comp_id]
  have hL : πC ≫ i = eHat ≫ F ≫ pI := by rw [reassoc_of% hF, hb, hsq1]
  have hR1 : πC ≫ e = ((πC ≫ e) ≫ e') ≫ e := by rw [hr]
  have hR2 : ((πC ≫ e) ≫ e') ≫ i = eHat ≫ F ≫ pI := by rw [hr]; exact hL
  have key : ∀ {r : X ⟶ Z} (_ : r = πC) {W : X ⟶ Y} (h1 : πC ≫ e = r ≫ e)
      (h2 : r ≫ i = W) (h3 : πC ≫ i = W),
      (pullbackCongr h1).hom.app G ≫ (pullbackComp r e).inv.app G ≫ (pback r).map ψ ≫
          (pullbackComp r i).hom.app T ≫ (pullbackCongr h2).hom.app T =
        (pullbackComp πC e).inv.app G ≫ (pback πC).map ψ ≫ (pullbackComp πC i).hom.app T ≫
          (pullbackCongr h3).hom.app T := by
    intro r hr' W h1 h2 h3
    subst hr'
    rw [hcrefl h1, Category.id_comp]
  -- Normal form of the left side, after the comparison to `(eHat ≫ F ≫ pI)^* T`.
  have hLnf : ((pullbackComp πC e).inv.app G ≫ (pback πC).map ψ ≫
      (pullbackComp πC i).hom.app T ≫
      (pullbackCongr hsq1.symm).hom.app T ≫ (pullbackComp j πB).inv.app T ≫
      (pback j).map ((pullbackCongr hb.symm).hom.app T ≫ (pullbackComp b pI).inv.app T) ≫
      (pullbackComp j b).hom.app ((pback pI).obj T) ≫
      (pullbackCongr hF.symm).hom.app ((pback pI).obj T) ≫
      (pullbackComp eHat F).inv.app ((pback pI).obj T)) ≫
      ((pback eHat).map ((pullbackComp F pI).hom.app T) ≫
        (pullbackComp eHat (F ≫ pI)).hom.app T) =
      (pullbackComp πC e).inv.app G ≫ (pback πC).map ψ ≫ (pullbackComp πC i).hom.app T ≫
        (pullbackCongr hL).hom.app T := by
    subst hb
    simp only [Category.assoc, hcrefl, Category.id_comp]
    rw [hA eHat F pI T, Iso.inv_hom_id_app_assoc, reassoc_of% (hCC hF.symm pI T),
      reassoc_of% (hB j b pI T)]
    simp only [hcc]
  -- The outer part of the right side, for any `Ψ`.
  have hRout : ∀ Ψ : G ⟶ (pback (e' ≫ i)).obj T,
      ((pullbackCongr hp.symm).hom.app G ≫ (pullbackComp eHat p).inv.app G ≫
        (pback eHat).map ((pback p).map Ψ ≫
          (pullbackComp p (e' ≫ i)).hom.app T ≫ (pullbackCongr hsq.symm).hom.app T ≫
          (pullbackComp F pI).inv.app T)) ≫
        ((pback eHat).map ((pullbackComp F pI).hom.app T) ≫
          (pullbackComp eHat (F ≫ pI)).hom.app T) =
      (pback (πC ≫ e)).map Ψ ≫ (pullbackComp (πC ≫ e) (e' ≫ i)).hom.app T ≫
        (pullbackCongr (show (πC ≫ e) ≫ (e' ≫ i) = eHat ≫ F ≫ pI by
          rw [← hp, Category.assoc, ← hsq])).hom.app T := by
    intro Ψ
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Functor.map_comp]
    rw [hMC eHat hsq.symm T, reassoc_of% (hA eHat p (e' ≫ i) T), reassoc_of% (hN eHat p Ψ),
      Iso.inv_hom_id_app_assoc, reassoc_of% (hEN hp.symm Ψ),
      reassoc_of% (hCC hp.symm (e' ≫ i) T)]
    simp only [hcc]
  -- The inner part of the right side.
  have hRin : (pback (πC ≫ e)).map ((pullbackId B).inv.app G ≫
        (pullbackCongr hinv).inv.app G ≫ (pullbackComp e' e).inv.app G ≫ (pback e').map ψ ≫
        (pullbackComp e' i).hom.app T) ≫ (pullbackComp (πC ≫ e) (e' ≫ i)).hom.app T ≫
        (pullbackCongr (show (πC ≫ e) ≫ (e' ≫ i) = eHat ≫ F ≫ pI by
          rw [← hp, Category.assoc, ← hsq])).hom.app T =
      (pullbackCongr hR1).hom.app G ≫ (pullbackComp ((πC ≫ e) ≫ e') e).inv.app G ≫
        (pback ((πC ≫ e) ≫ e')).map ψ ≫ (pullbackComp ((πC ≫ e) ≫ e') i).hom.app T ≫
        (pullbackCongr hR2).hom.app T := by
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% (hA (πC ≫ e) e' i T), reassoc_of% (hN (πC ≫ e) e' ψ),
      reassoc_of% (hC (πC ≫ e) e' e G), reassoc_of% (hMCi (πC ≫ e) hinv G),
      reassoc_of% (hIdC (πC ≫ e) G)]
    simp only [hcc, hcc']
  rw [← cancel_mono ((pback eHat).map ((pullbackComp F pI).hom.app T) ≫
    (pullbackComp eHat (F ≫ pI)).hom.app T)]
  rw [hLnf, hRout, hRin]
  exact (key hr hR1 hR2 hL).symm

/-- Pullback naturality along a commuting square `a ≫ i = j ≫ k`: the comparison
`a^* i^* ⟶ (a ≫ i)^* = (j ≫ k)^* ⟶ j^* k^*` commutes with pulling back a morphism `w`. -/
theorem pullbackSquareComparison_naturality {X Z W Y : Scheme.{u}} (a : X ⟶ Z) (i : Z ⟶ Y)
    (j : X ⟶ W) (k : W ⟶ Y) (h : a ≫ i = j ≫ k) {M M' : Y.Modules} (w : M ⟶ M') :
    (pback a).map ((pback i).map w) ≫ (pullbackComp a i).hom.app M' ≫
        (pullbackCongr h).hom.app M' ≫ (pullbackComp j k).inv.app M' =
      (pullbackComp a i).hom.app M ≫ (pullbackCongr h).hom.app M ≫
        (pullbackComp j k).inv.app M ≫ (pback j).map ((pback k).map w) := by
  have h1 : (pback a).map ((pback i).map w) ≫ (pullbackComp a i).hom.app M' =
      (pullbackComp a i).hom.app M ≫ (pback (a ≫ i)).map w :=
    (pullbackComp a i).hom.naturality w
  have h2 : (pback (a ≫ i)).map w ≫ (pullbackCongr h).hom.app M' =
      (pullbackCongr h).hom.app M ≫ (pback (j ≫ k)).map w :=
    (pullbackCongr h).hom.naturality w
  have h3 : (pback (j ≫ k)).map w ≫ (pullbackComp j k).inv.app M' =
      (pullbackComp j k).inv.app M ≫ (pback j).map ((pback k).map w) :=
    (pullbackComp j k).inv.naturality w
  rw [reassoc_of% h1, reassoc_of% h2, h3]

/-- Assembly of the Rees and Serre quotients for `exceptional_bundle_normalization`, in the
abstract form of a diagram of schemes: with the squares of
`exceptionalBundleNormalizationCoherence`, a quotient `Q'` of `πB^* T` with
`Q' ≫ β = πB^* T ≅ b^* pI^* T ⟶ b^* O` (the pullback of `qI`), an inverse `αinv` of the
transported identification `ψ = φ ≫ i^* u`, and `z` the Serre side
`p^* αinv ≫ (p^* (e' ≫ i)^* T ≅ F^* pI^* T) ≫ F^* qI ≫ y`, the Rees side
`(πC ≫ e)^* G ⟶ eHat^* O'` through `φ`, `u`, `Q'`, `β`, `y` equals the pullback of `z`. -/
theorem exceptionalBundleNormalizationAssembly {X Z B Y Bl PI P : Scheme.{u}}
    (πC : X ⟶ Z) (e : Z ⟶ B) (e' : B ⟶ Z) (i : Z ⟶ Y) (j : X ⟶ Bl) (πB : Bl ⟶ Y)
    (b : Bl ⟶ PI) (pI : PI ⟶ Y) (eHat : X ⟶ P) (p : P ⟶ B) (F : P ⟶ PI)
    (hsq1 : j ≫ πB = πC ≫ i) (hb : b ≫ pI = πB) (hF : eHat ≫ F = j ≫ b)
    (hp : eHat ≫ p = πC ≫ e) (hsq : F ≫ pI = p ≫ (e' ≫ i)) (hinv : e' ≫ e = 𝟙 B)
    (hinv' : e ≫ e' = 𝟙 Z) (G : B.Modules) (N T : Y.Modules) {L : Bl.Modules}
    (O : PI.Modules) {O' : P.Modules}
    (φ : (pback e).obj G ⟶ (pback i).obj N) (u : N ⟶ T)
    (Q' : (pback πB).obj T ⟶ L) (β : L ≅ (pback b).obj O) (qI : (pback pI).obj T ⟶ O)
    (hβ : Q' ≫ β.hom = (pullbackCongr hb.symm).hom.app T ≫ (pullbackComp b pI).inv.app T ≫
      (pback b).map qI)
    (αinv : G ⟶ (pback (e' ≫ i)).obj T)
    (hαinv : αinv = (pullbackId B).inv.app G ≫ (pullbackCongr hinv).inv.app G ≫
      (pullbackComp e' e).inv.app G ≫ (pback e').map (φ ≫ (pback i).map u) ≫
      (pullbackComp e' i).hom.app T)
    (y : (pback F).obj O ⟶ O') (z : (pback p).obj G ⟶ O')
    (hz : (pback p).map αinv ≫ (pullbackComp p (e' ≫ i)).hom.app T ≫
      (pullbackCongr hsq.symm).hom.app T ≫ (pullbackComp F pI).inv.app T ≫
      (pback F).map qI ≫ y = z) :
    (pullbackComp πC e).inv.app G ≫ (pback πC).map φ ≫ (pullbackComp πC i).hom.app N ≫
      (pullbackCongr hsq1.symm).hom.app N ≫ (pullbackComp j πB).inv.app N ≫
      (pback j).map ((pback πB).map u) ≫ (pback j).map Q' ≫ (pback j).map β.hom ≫
      (pullbackComp j b).hom.app O ≫ (pullbackCongr hF.symm).hom.app O ≫
      (pullbackComp eHat F).inv.app O ≫ (pback eHat).map y =
    (pullbackCongr hp.symm).hom.app G ≫ (pullbackComp eHat p).inv.app G ≫
      (pback eHat).map z := by
  calc _ = ((pullbackComp πC e).inv.app G ≫ (pback πC).map (φ ≫ (pback i).map u) ≫
        (pullbackComp πC i).hom.app T ≫
        (pullbackCongr hsq1.symm).hom.app T ≫ (pullbackComp j πB).inv.app T ≫
        (pback j).map ((pullbackCongr hb.symm).hom.app T ≫ (pullbackComp b pI).inv.app T) ≫
        (pullbackComp j b).hom.app ((pback pI).obj T) ≫
        (pullbackCongr hF.symm).hom.app ((pback pI).obj T) ≫
        (pullbackComp eHat F).inv.app ((pback pI).obj T)) ≫
        (pback eHat).map ((pback F).map qI) ≫ (pback eHat).map y := by
        rw [← Functor.map_comp_assoc (pback j) Q' β.hom, hβ]
        simp only [Functor.map_comp, Category.assoc]
        rw [reassoc_of% (pullbackSquareComparison_naturality j b eHat F hF.symm qI),
          reassoc_of% (pullbackSquareComparison_naturality πC i j πB hsq1.symm u)]
    _ = ((pullbackCongr hp.symm).hom.app G ≫ (pullbackComp eHat p).inv.app G ≫
        (pback eHat).map ((pback p).map ((pullbackId B).inv.app G ≫
          (pullbackCongr hinv).inv.app G ≫ (pullbackComp e' e).inv.app G ≫
          (pback e').map (φ ≫ (pback i).map u) ≫ (pullbackComp e' i).hom.app T) ≫
          (pullbackComp p (e' ≫ i)).hom.app T ≫ (pullbackCongr hsq.symm).hom.app T ≫
          (pullbackComp F pI).inv.app T)) ≫
        (pback eHat).map ((pback F).map qI) ≫ (pback eHat).map y := by
        rw [exceptionalBundleNormalizationCoherence πC e e' i j πB b pI eHat p F hsq1 hb hF hp
          hsq hinv hinv' G T (φ ≫ (pback i).map u)]
    _ = _ := by
        rw [← hz, hαinv]
        simp only [Functor.map_comp, Category.assoc]

/-- Transport of an isomorphism `e^* G ≅ i^* T` along an isomorphism `e : Z ≅ B` to an
isomorphism `(e⁻¹ ≫ i)^* T ≅ G`, with its inverse written out through the canonical
pullback isomorphisms. -/
theorem exists_pullbackTransportIso {Z B Y : Scheme.{u}} (eZ : Z ≅ B) (i : Z ⟶ Y)
    (G : B.Modules) (T : Y.Modules) (φ : (pback eZ.hom).obj G ≅ (pback i).obj T)
    (ψ : (pback eZ.hom).obj G ⟶ (pback i).obj T) (hψ : φ.hom = ψ) :
    ∃ α : (pback (eZ.inv ≫ i)).obj T ≅ G,
      α.inv = (pullbackId B).inv.app G ≫ (pullbackCongr eZ.inv_hom_id).inv.app G ≫
        (pullbackComp eZ.inv eZ.hom).inv.app G ≫ (pback eZ.inv).map ψ ≫
        (pullbackComp eZ.inv i).hom.app T := by
  subst hψ
  refine ⟨(((pullbackId B).app G).symm ≪≫ ((pullbackCongr eZ.inv_hom_id).app G).symm ≪≫
    ((pullbackComp eZ.inv eZ.hom).app G).symm ≪≫ (pback eZ.inv).mapIso φ ≪≫
    (pullbackComp eZ.inv i).app T).symm, ?_⟩
  simp only [Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
    Functor.mapIso_hom]

end HodgeAtoms
