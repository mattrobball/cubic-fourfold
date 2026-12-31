module

public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmpleTwist.DegreeOne
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients

/-!
# A relatively very ample sheaf separates points through a quotient of a pullback

If an invertible sheaf `L` on `X` is relatively very ample for `f : X ⟶ S`, then `L` receives a map
from the pullback of a quasi-coherent sheaf on `S` such that two morphisms to `X` over `S` that pull
this map back to isomorphic quotients are equal.
-/

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open Stacks.RelativeProj Stacks.Divisors

universe u

namespace HodgeAtoms

/-- The two forms of the sheaf `𝒪(1)` on the projective bundle of a quasi-coherent sheaf are
isomorphic. -/
private theorem nonempty_tautologicalTwist_iso_twistOne {S : Scheme.{u}} (E : S.Modules)
    [E.IsQuasicoherent] :
    Nonempty (Stacks.ProjectiveBundleSplitting.tautologicalTwist E
      (Stacks.SymGraded.isQuasicoherentPieces_of_isQuasicoherent E) ≅
        Stacks.Tag01VMVeryAmple.twistOne E) :=
  ⟨Stacks.AlgebraicGeometry.GluedTwistAlgebra.pieceIso _
    (fun n => Stacks.AlgebraicGeometry.ProjTwistCocycle.isNestedCocycle _ n) ((1 : ℕ) : ℤ)⟩

/-- The bijection between morphisms to a projective bundle and quotients depends on the base
morphism only through the pullback comparison. -/
private theorem symGradedOverEquiv_congr {X T : Scheme.{u}} {F : X.Modules} [F.IsQuasicoherent]
    {f f' : T ⟶ X} (hff : f = f') (F' : T.Modules) [F'.IsQuasicoherent]
    (e : F' ≅ (pullback f).obj F) (e' : F' ≅ (pullback f').obj F)
    (he : e' = e ≪≫ (pullbackCongr hff).app F)
    (g : T ⟶ (symGradedBundle F).scheme) (hg : g ≫ (symGradedBundle F).toBase = f)
    (hg' : g ≫ (symGradedBundle F).toBase = f') :
    symGradedOverEquiv F' e ⟨g, hg⟩ = symGradedOverEquiv F' e' ⟨g, hg'⟩ := by
  subst hff
  have h : e' = e := by
    rw [he]
    ext1
    simp [pullbackCongr]
  rw [h]

/-- Rebracketing the comparison isomorphisms. -/
private theorem comparison_eq {D : Type*} [Category D] {A B C E : D} (ca : A ≅ B) (g : B ≅ C)
    (cb : E ≅ C) (ia : A ≅ A) (hia : ia = Iso.refl A) (ib : E ≅ E) (hib : ib = Iso.refl E) :
    (ca ≪≫ g ≪≫ cb.symm) ≪≫ ib ≪≫ cb = (Iso.refl A ≪≫ ia ≪≫ ca) ≪≫ g := by
  subst hia hib
  ext1
  simp

/-- An isomorphism of the target of a quotient can be removed from a comparison of its images
under two functors. -/
private theorem compare_of_comp_iso {C D : Type*} [Category C] [Category D] (Fa Fb : C ⥤ D)
    {A M L : C} (q : A ⟶ M) (w : M ≅ L) (τ : Fa.obj A ⟶ Fb.obj A) (θ : Fa.obj L ≅ Fb.obj L)
    (h : Fa.map (q ≫ w.hom) ≫ θ.hom = τ ≫ Fb.map (q ≫ w.hom)) :
    (𝟙 (Fa.obj A) ≫ Fa.map q) ≫ (Fa.mapIso w ≪≫ θ ≪≫ Fb.mapIso w.symm).hom =
      τ ≫ Fb.map q := by
  have h1 : Fa.map q ≫ Fa.map w.hom ≫ θ.hom = τ ≫ Fb.map q ≫ Fb.map w.hom := by
    rw [← Category.assoc, ← Fa.map_comp, h, Fb.map_comp]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.id_comp]
  rw [reassoc_of% h1, ← Fb.map_comp, Iso.hom_inv_id, Fb.map_id, Category.comp_id]

/-- If `L` is relatively very ample for `f : X ⟶ S`, then there are a quasi-coherent sheaf `E` on
`S` and a map `q : f^*E ⟶ L` such that two morphisms `a, b` to `X` over `S` are equal as soon as
`a^*q` and `b^*q` are isomorphic under the pullback of `E`. -/
theorem exists_separating_quotient_of_isRelativelyVeryAmple {X S : Scheme.{u}} (f : X ⟶ S)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (h : Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple f L) :
    ∃ (E : S.Modules) (q : (pullback f).obj E ⟶ L), ∀ {W : Scheme.{u}} (a b : W ⟶ X)
      (hab : a ≫ f = b ≫ f) (θ : (pullback a).obj L ≅ (pullback b).obj L),
      (pullback a).map q ≫ θ.hom =
        ((pullbackComp a f).hom.app E ≫ (pullbackCongr hab).hom.app E ≫
          (pullbackComp b f).inv.app E) ≫ (pullback b).map q → a = b := by
  obtain ⟨E, hE, k, hk, hkf, ⟨e⟩⟩ := h
  obtain ⟨t⟩ := nonempty_tautologicalTwist_iso_twistOne E
  have hqc : ∀ {Z Y : Scheme.{u}} (g : Z ⟶ Y) (M : Y.Modules) [M.IsQuasicoherent],
      ((pullback g).obj M).IsQuasicoherent := fun g M _ => inferInstance
  have h1 := hqc f E
  let Q : InvertibleQuotient X ((pullback f).obj E) :=
    symGradedOverQuotient ((pullback f).obj E) (Iso.refl _) k hkf
  let w : Q.L ≅ L := (pullback k).mapIso t ≪≫ e.symm
  refine ⟨E, Q.q ≫ w.hom, fun {W} a b hab θ hθ => ?_⟩
  have h2 := hqc a ((pullback f).obj E)
  let τ : (pullback a).obj ((pullback f).obj E) ≅ (pullback b).obj ((pullback f).obj E) :=
    (pullbackComp a f).app E ≪≫ (pullbackCongr hab).app E ≪≫ ((pullbackComp b f).app E).symm
  have ha := symGradedOverEquiv_comp ((pullback f).obj E) (Iso.refl _) a
    ((pullback a).obj ((pullback f).obj E)) (Iso.refl _) ⟨k, hkf⟩
  have hb := symGradedOverEquiv_comp ((pullback f).obj E) (Iso.refl _) b
    ((pullback a).obj ((pullback f).obj E)) τ ⟨k, hkf⟩
  have hQ := symGradedOverEquiv_apply ((pullback f).obj E) (Iso.refl _) ⟨k, hkf⟩
  rw [hQ, Stacks.ProjectiveBundleQuotients.baseChangeClass_mk] at ha hb
  have hc := symGradedOverEquiv_congr hab ((pullback a).obj ((pullback f).obj E)) _ _
    (comparison_eq ((pullbackComp a f).app E) ((pullbackCongr hab).app E)
      ((pullbackComp b f).app E) ((pullback a).mapIso (Iso.refl _)) (Functor.mapIso_refl _ _)
      ((pullback b).mapIso (Iso.refl _)) (Functor.mapIso_refl _ _)) (b ≫ k)
    (by rw [Category.assoc, hkf, hab]) (by rw [Category.assoc, hkf])
  refine (cancel_mono k).1 (congrArg Subtype.val ((symGradedOverEquiv _ _).injective
    (ha.trans (Eq.trans (Quotient.sound ?_) (hb.symm.trans hc.symm)))))
  exact ⟨(pullback a).mapIso w ≪≫ θ ≪≫ (pullback b).mapIso w.symm,
    compare_of_comp_iso (pullback a) (pullback b) Q.q w τ.hom θ hθ⟩

end HodgeAtoms
