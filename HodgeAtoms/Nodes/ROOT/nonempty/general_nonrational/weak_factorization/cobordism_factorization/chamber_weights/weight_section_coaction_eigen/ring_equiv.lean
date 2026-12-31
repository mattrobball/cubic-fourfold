module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_monomial_span
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_product_sections
import Hironaka.Scheme.IdealSheaf.Derivative.BaseChange

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- The sections ring over the projection preimage of an affine open is the tensor product
of the sections ring over the open with the coordinate ring of the torus, compatibly with
pullback of functions along the projection and along the group projection. -/
theorem ringEquivTensorExists_eigen {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (W : X.AffineZariskiSite) :
    letI : Algebra R Γ(X, W.toOpens) :=
      RingHom.toAlgebra (((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
        (op W.toOpens)).hom)
    ∃ eΓ : (Γ(X, W.toOpens) ⊗[R]
          MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))) ≃+*
        Γ((G[R] ⊗ Over.mk p).left,
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens),
      (∀ b : Γ(X, W.toOpens), eΓ (b ⊗ₜ[R] 1) =
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))).app W.toOpens b) ∧
      (∀ z : MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)), eΓ (1 ⊗ₜ[R] z) =
        ((G[R] ⊗ Over.mk p).left).presheaf.map
          ((((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).leTop.op)
          (((Over.forget (S[R])).map (fst (G[R]) (Over.mk p))).appTop
            (((TauCeti.DiagonalizableGroup.groupScheme_X_left R
              (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
              (Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv z :
              Γ((G[R]).left, ⊤))))) := by
  classical
  letI : Algebra R Γ(X, W.toOpens) :=
    RingHom.toAlgebra (((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
      (op W.toOpens)).hom)
  obtain ⟨iso, hcompatB, hcompatH⟩ := productSchemeIso_exists p W
  have hG : (G[R]).left = Spec (CommRingCat.of
      (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))) :=
    TauCeti.DiagonalizableGroup.groupScheme_X_left R
      (TauCeti.SplitTorus.characterGroup (Fin 1))
  set eCat : CommRingCat.of (Γ(X, W.toOpens) ⊗[R]
        MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))) ≅
      CommRingCat.of (Γ((G[R] ⊗ Over.mk p).left, ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens)) :=
    (Scheme.ΓSpecIso _).symm ≪≫
      { hom := iso.inv.appTop
        inv := iso.hom.appTop
        hom_inv_id := by simp [← Scheme.Hom.comp_appTop]
        inv_hom_id := by simp [← Scheme.Hom.comp_appTop] } ≪≫
      (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).topIso with heCatdef
  refine ⟨CategoryTheory.Iso.commRingCatIsoToRingEquiv eCat, ?_, ?_⟩
  · intro b
    have hnat : ∀ b : Γ(X, W.toOpens),
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R)
            (A := Γ(X, W.toOpens))
            (B := MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))))).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of Γ(X, W.toOpens))).inv.hom b) =
          (Scheme.ΓSpecIso _).inv.hom
            (b ⊗ₜ[R] (1 : MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))) := by
      intro b
      have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := Γ(X, W.toOpens))
            (B := MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))))) b
      simp only [CommRingCat.hom_comp, RingHom.comp_apply,
        Algebra.TensorProduct.includeLeftRingHom_apply] at h
      exact h.symm
    have hι : W.property.isoSpec.inv.appTop.hom (W.toOpens.topIso.inv.hom b) =
        (Scheme.ΓSpecIso (CommRingCat.of Γ(X, W.toOpens))).inv.hom b := by
      have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (AlgebraicGeometry.IsAffineOpen.isoSpec_inv_appTop (hU := W.property)))
        (W.toOpens.topIso.inv.hom b)
      rw [CommRingCat.hom_comp, RingHom.comp_apply] at h
      have htop : W.toOpens.topIso.hom.hom (W.toOpens.topIso.inv.hom b) = b := by
        have h2 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
          W.toOpens.topIso.inv_hom_id) b
        simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id,
          RingHom.id_apply] using h2
      rw [htop] at h
      exact h
    have key : W.toOpens.topIso.inv.hom b =
        W.property.isoSpec.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of Γ(X, W.toOpens))).inv.hom b) := by
      calc W.toOpens.topIso.inv.hom b
          = ((W.property.isoSpec.hom ≫ W.property.isoSpec.inv).appTop).hom
              (W.toOpens.topIso.inv.hom b) := by
            rw [Iso.hom_inv_id]
            simp [Scheme.Hom.id_appTop]
        _ = W.property.isoSpec.hom.appTop.hom
              (W.property.isoSpec.inv.appTop.hom (W.toOpens.topIso.inv.hom b)) := by
            conv_rhs => rw [← RingHom.comp_apply, ← CommRingCat.hom_comp,
              ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
            simp [Scheme.Hom.id_appTop]
        _ = W.property.isoSpec.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of Γ(X, W.toOpens))).inv.hom b) := by
            rw [hι]
    have hcomp : iso.inv.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (Γ(X, W.toOpens) ⊗[R] MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv.hom (b ⊗ₜ[R] (1 : MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))) =
        (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ∣_ W.toOpens).appTop.hom (W.toOpens.topIso.inv.hom b) := by
      have happH : W.property.isoSpec.inv.appTop ≫
            (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)).appTop ≫
            iso.inv.appTop =
          (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ∣_ W.toOpens).appTop := by
        rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
        exact congrArg Scheme.Hom.appTop hcompatB
      calc iso.inv.appTop.hom ((Scheme.ΓSpecIso _).inv.hom
              (b ⊗ₜ[R] (1 : MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))))
          = iso.inv.appTop.hom ((Spec.map (CommRingCat.ofHom
              Algebra.TensorProduct.includeLeftRingHom)).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of Γ(X, W.toOpens))).inv.hom b)) := by
            rw [hnat b]
        _ = ((Spec.map (CommRingCat.ofHom
              Algebra.TensorProduct.includeLeftRingHom)).appTop ≫ iso.inv.appTop).hom
              ((Scheme.ΓSpecIso (CommRingCat.of Γ(X, W.toOpens))).inv.hom b) := by
            simp only [CommRingCat.hom_comp, RingHom.comp_apply]
        _ = ((Spec.map (CommRingCat.ofHom
              Algebra.TensorProduct.includeLeftRingHom)).appTop ≫ iso.inv.appTop).hom
              (W.property.isoSpec.inv.appTop.hom (W.toOpens.topIso.inv.hom b)) := by
            rw [hι]
        _ = (W.property.isoSpec.inv.appTop ≫
              (Spec.map (CommRingCat.ofHom
                Algebra.TensorProduct.includeLeftRingHom)).appTop ≫ iso.inv.appTop).hom
              (W.toOpens.topIso.inv.hom b) := by
            simp only [CommRingCat.hom_comp, RingHom.comp_apply, CategoryTheory.Category.assoc]
            try exact Eq.refl _
        _ = (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ∣_ W.toOpens).appTop.hom (W.toOpens.topIso.inv.hom b) := by
            rw [happH]
    show (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).topIso.hom.hom
        (iso.inv.appTop.hom ((Scheme.ΓSpecIso _).inv.hom (b ⊗ₜ[R] 1))) =
      ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))).app W.toOpens b
    rw [hcomp]
    have hm := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (AlgebraicGeometry.morphismRestrict_appTop_comp_topIso_hom ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) W.toOpens))
      (W.toOpens.topIso.inv.hom b)
    simp only [CommRingCat.comp_apply, Iso.hom_inv_id_apply] at hm
    rw [hm]
    simp only [Scheme.Hom.appLE, homOfLE_refl, Functor.map_id, CategoryTheory.Category.comp_id,
      CommRingCat.hom_id, RingHom.id_apply]
    congr 1 <;> simp
    change (X.presheaf.map (eqToHom _)).hom ((X.presheaf.map (eqToHom _)).hom b) = b
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp]
    change (X.presheaf.map ((eqToHom W.toOpens.ι_image_top).op ≫
        (eqToHom W.toOpens.ι_image_top.symm).op)).hom b = b
    have hhom : (eqToHom W.toOpens.ι_image_top).op ≫
          (eqToHom W.toOpens.ι_image_top.symm).op =
        𝟙 (Opposite.op W.toOpens) := Subsingleton.elim _ _
    rw [hhom]
    simp
  · intro z
    have hnatR : ∀ z : MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)),
        (Spec.map (CommRingCat.ofHom (↑(Algebra.TensorProduct.includeRight (R := R)
            (A := Γ(X, W.toOpens))
            (B := MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))) :
            MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)) →+*
              Γ(X, W.toOpens) ⊗[R]
                MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))).appTop.hom
            ((Scheme.ΓSpecIso _).inv.hom z) =
          (Scheme.ΓSpecIso _).inv.hom (1 ⊗ₜ[R] z) := by
      intro z
      have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
          (↑(Algebra.TensorProduct.includeRight (R := R) (A := Γ(X, W.toOpens))
            (B := MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))) :
            MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)) →+*
              Γ(X, W.toOpens) ⊗[R]
                MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))))) z
      simp only [CommRingCat.hom_comp, RingHom.comp_apply,
        Algebra.TensorProduct.includeRight_apply] at h
      exact h.symm
    have heqTop : ∀ {S T : Scheme} (h : S = T) (y : Γ(T, ⊤)),
        (eqToHom h).appTop.hom y = (h.symm ▸ y : Γ(S, ⊤)) := by
      intro S T h y
      subst h
      simp
    have hcompH : iso.inv.appTop.hom ((Scheme.ΓSpecIso _).inv.hom (1 ⊗ₜ[R] z)) =
        (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).ι.appTop.hom (((Over.forget (S[R])).map (fst (G[R]) (Over.mk p))).appTop.hom
          ((hG.symm ▸ (Scheme.ΓSpecIso _).inv.hom z : Γ((G[R]).left, ⊤)))) := by
      have happH : (eqToHom hG.symm).appTop ≫
            (Spec.map (CommRingCat.ofHom
              (↑(Algebra.TensorProduct.includeRight (R := R) (A := Γ(X, W.toOpens))
                (B := MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))) :
                MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)) →+*
                  Γ(X, W.toOpens) ⊗[R]
                    MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))).appTop ≫
            iso.inv.appTop =
          ((Over.forget (S[R])).map (fst (G[R]) (Over.mk p))).appTop ≫ (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).ι.appTop := by
        rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
        exact congrArg Scheme.Hom.appTop hcompatH
      have hcomp_eq : (eqToHom hG.symm).appTop.hom
            ((eqToHom hG).appTop.hom ((Scheme.ΓSpecIso _).inv.hom z)) =
          (Scheme.ΓSpecIso _).inv.hom z := by
        have e : (eqToHom hG.symm) ≫ (eqToHom hG) = 𝟙 _ := by
          rw [eqToHom_trans]
          exact eqToHom_refl _ _
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, e]
        simp [Scheme.Hom.id_appTop]
      calc iso.inv.appTop.hom ((Scheme.ΓSpecIso _).inv.hom (1 ⊗ₜ[R] z))
          = iso.inv.appTop.hom ((Spec.map (CommRingCat.ofHom
              (↑(Algebra.TensorProduct.includeRight (R := R) (A := Γ(X, W.toOpens))
                (B := MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))) :
                MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)) →+*
                  Γ(X, W.toOpens) ⊗[R]
                    MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))).appTop.hom
              ((Scheme.ΓSpecIso _).inv.hom z)) := by
            rw [hnatR z]
        _ = ((Spec.map (CommRingCat.ofHom
              (↑(Algebra.TensorProduct.includeRight (R := R) (A := Γ(X, W.toOpens))
                (B := MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))) :
                MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)) →+*
                  Γ(X, W.toOpens) ⊗[R]
                    MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))).appTop ≫
              iso.inv.appTop).hom ((Scheme.ΓSpecIso _).inv.hom z) := by
            simp [CommRingCat.hom_comp]
        _ = ((eqToHom hG.symm).appTop ≫
              (Spec.map (CommRingCat.ofHom
                (↑(Algebra.TensorProduct.includeRight (R := R) (A := Γ(X, W.toOpens))
                  (B := MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))) :
                  MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)) →+*
                    Γ(X, W.toOpens) ⊗[R]
                      MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))).appTop ≫
              iso.inv.appTop).hom
              ((eqToHom hG).appTop.hom ((Scheme.ΓSpecIso _).inv.hom z)) := by
            conv_lhs => rw [← hcomp_eq]
            simp only [CommRingCat.hom_comp, RingHom.comp_apply, CategoryTheory.Category.assoc]
        _ = (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).ι.appTop.hom (((Over.forget (S[R])).map (fst (G[R]) (Over.mk p))).appTop.hom
              ((hG.symm ▸ (Scheme.ΓSpecIso _).inv.hom z : Γ((G[R]).left, ⊤)))) := by
            rw [happH]
            simp only [CommRingCat.hom_comp, RingHom.comp_apply]
            rw [heqTop hG]
    show (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).topIso.hom.hom
        (iso.inv.appTop.hom ((Scheme.ΓSpecIso _).inv.hom (1 ⊗ₜ[R] z))) =
      ((G[R] ⊗ Over.mk p).left).presheaf.map
        ((((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).leTop.op)
        (((Over.forget (S[R])).map (fst (G[R]) (Over.mk p))).appTop
          (((TauCeti.DiagonalizableGroup.groupScheme_X_left R
            (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
            (Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv z :
            Γ((G[R]).left, ⊤))))
    rw [hcompH]
    have htopι : ((((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).topIso.hom).hom.comp
          ((((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).ι.appTop).hom =
        ((((G[R] ⊗ Over.mk p).left).presheaf.map
          (homOfLE le_top).op)).hom := by
      have hhom : (homOfLE (x := (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ
              W.toOpens).ι ''ᵁ ⊤) le_top).op ≫
            (eqToHom (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ
              W.toOpens).ι_image_top.symm).op =
          (homOfLE le_top).op := Subsingleton.elim _ _
      calc ((((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).topIso.hom).hom.comp
            ((((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).ι.appTop).hom
          = ((((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).ι.appTop ≫
              (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).topIso.hom).hom :=
            (CommRingCat.hom_comp _ _).symm
        _ = ((((G[R] ⊗ Over.mk p).left).presheaf.map
              (homOfLE (x := (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ
                W.toOpens).ι ''ᵁ ⊤) le_top).op) ≫
              (((G[R] ⊗ Over.mk p).left).presheaf.map
                (eqToHom (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ
                  W.toOpens).ι_image_top.symm).op)).hom := by
            congr 1
        _ = ((((G[R] ⊗ Over.mk p).left).presheaf.map
              (homOfLE le_top).op)).hom := by
            rw [← Functor.map_comp, hhom]
    rw [← RingHom.comp_apply, htopι]
    exact Eq.refl _

end HodgeAtoms
