module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.product_center_affine_cotangent_b
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Algebra.Polynomial.AlgebraMap
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.Algebra.Category.ModuleCat.Biproducts

public section

open Polynomial CategoryTheory Limits AlgebraicGeometry ConcreteCategory

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Criterion: on `Spec (A ⧸ I)`, maps `tilde M → tilde P` and `tilde B → tilde P` that send the
cotangent generators `[f]` and `1` to `[C f]` and `[X]` induce an isomorphism from the biproduct. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.product_center_affine_cotangent_b_desc_iso"]
theorem productCenterAffineCotangentBDescIso {A : Type*} [CommRing A] (I : Ideal A)
    (fM :
      tilde (ModuleCat.of (CommRingCat.of (A ⧸ I))
          (Algebra.Extension.ofSurjective (Ideal.Quotient.mkₐ A I) (by
            intro b
            obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
            exact ⟨r, hr⟩)).Cotangent) ⟶
        tilde (ModuleCat.of (CommRingCat.of (A ⧸ I))
          (Algebra.Extension.ofSurjective (Polynomial.aeval (0 : A ⧸ I) : A[X] →ₐ[A] A ⧸ I) (by
            intro b
            obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
            exact ⟨Polynomial.C r, by simp [← hr]⟩)).Cotangent))
    (fB :
      tilde (ModuleCat.of (CommRingCat.of (A ⧸ I)) (A ⧸ I)) ⟶
        tilde (ModuleCat.of (CommRingCat.of (A ⧸ I))
          (Algebra.Extension.ofSurjective (Polynomial.aeval (0 : A ⧸ I) : A[X] →ₐ[A] A ⧸ I) (by
            intro b
            obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
            exact ⟨Polynomial.C r, by simp [← hr]⟩)).Cotangent))
    (hM :
      ∀ (y : (Algebra.Extension.ofSurjective (Ideal.Quotient.mkₐ A I) (by
            intro b
            obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
            exact ⟨r, hr⟩)).ker)
        (x : (Algebra.Extension.ofSurjective (Polynomial.aeval (0 : A ⧸ I) : A[X] →ₐ[A] A ⧸ I) (by
            intro b
            obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
            exact ⟨Polynomial.C r, by simp [← hr]⟩)).ker),
        x.val = Polynomial.C y.val →
          (fM.val.app (Opposite.op ⊤))
              (tilde.toOpen _ ⊤ (Algebra.Extension.Cotangent.mk y)) =
            tilde.toOpen _ ⊤ (Algebra.Extension.Cotangent.mk x))
    (hB :
      ∀ (x : (Algebra.Extension.ofSurjective (Polynomial.aeval (0 : A ⧸ I) : A[X] →ₐ[A] A ⧸ I) (by
            intro b
            obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
            exact ⟨Polynomial.C r, by simp [← hr]⟩)).ker),
        x.val = (Polynomial.X : A[X]) →
          (fB.val.app (Opposite.op ⊤)) (tilde.toOpen _ ⊤ (1 : A ⧸ I)) =
            tilde.toOpen _ ⊤ (Algebra.Extension.Cotangent.mk x)) :
    IsIso (biprod.desc fM fB) := by
  let P1 : Algebra.Extension A (A ⧸ I) :=
    Algebra.Extension.ofSurjective (Ideal.Quotient.mkₐ A I) (by
      intro b
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨r, hr⟩)
  let P2 : Algebra.Extension A (A ⧸ I) :=
    Algebra.Extension.ofSurjective (Polynomial.aeval (0 : A ⧸ I) : A[X] →ₐ[A] A ⧸ I) (by
      intro b
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨Polynomial.C r, by simp [← hr]⟩)
  let R : CommRingCat := CommRingCat.of (A ⧸ I)
  let Mmod : ModuleCat R := ModuleCat.of R P1.Cotangent
  let Pmod : ModuleCat R := ModuleCat.of R P2.Cotangent
  let Bmod : ModuleCat R := ModuleCat.of R (A ⧸ I)
  let ProdMod : ModuleCat R := ModuleCat.of R (P1.Cotangent × (A ⧸ I))
  obtain ⟨e, hC, hX, _⟩ := productCenterAffineCotangentB I
  let eIso : Pmod ≅ ProdMod := e.toModuleIso
  let eTilde : tilde Pmod ⟶ tilde ProdMod := tilde.map eIso.hom
  have heTildeIso : IsIso eTilde :=
    (Iso.isIso_hom ((tilde.functor R).mapIso eIso))
  let inlHom : Mmod ⟶ ProdMod :=
    ModuleCat.ofHom (LinearMap.inl (A ⧸ I) P1.Cotangent (A ⧸ I))
  let inrHom : Bmod ⟶ ProdMod :=
    ModuleCat.ofHom (LinearMap.inr (A ⧸ I) P1.Cotangent (A ⧸ I))
  let fstHom : ProdMod ⟶ Mmod :=
    ModuleCat.ofHom (LinearMap.fst (A ⧸ I) P1.Cotangent (A ⧸ I))
  let sndHom : ProdMod ⟶ Bmod :=
    ModuleCat.ofHom (LinearMap.snd (A ⧸ I) P1.Cotangent (A ⧸ I))
  -- fM ≫ eTilde = tilde.map inlHom
  have hM' : fM ≫ eTilde = tilde.map inlHom := by
    apply TauCeti.AlgebraicGeometry.tilde_hom_ext
    intro m
    obtain ⟨y, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective (P := P1) m
    have hxmem : Polynomial.C y.val ∈ P2.ker := by
      change (Polynomial.aeval (0 : A ⧸ I) : A[X] →ₐ[A] A ⧸ I) (Polynomial.C y.val) = 0
      have hy : (Ideal.Quotient.mkₐ A I) y.val = 0 := y.property
      simpa [Polynomial.aeval_C] using hy
    have step1 := hM y ⟨Polynomial.C y.val, hxmem⟩ rfl
    have heC :
        (eIso.hom : Pmod ⟶ ProdMod)
            (Algebra.Extension.Cotangent.mk ⟨Polynomial.C y.val, hxmem⟩) =
          (Algebra.Extension.Cotangent.mk y, (0 : A ⧸ I)) :=
      hC ⟨Polynomial.C y.val, hxmem⟩ y rfl
    have hinl :
        (inlHom : Mmod ⟶ ProdMod) (Algebra.Extension.Cotangent.mk y) =
          (Algebra.Extension.Cotangent.mk y, (0 : A ⧸ I)) :=
      LinearMap.inl_apply (R := A ⧸ I) (M := P1.Cotangent) (M₂ := A ⧸ I)
        (Algebra.Extension.Cotangent.mk y)
    have hL :
        (fM ≫ eTilde).val.app (Opposite.op ⊤)
            (tilde.toOpen Mmod ⊤ (Algebra.Extension.Cotangent.mk y)) =
          tilde.toOpen ProdMod ⊤ (Algebra.Extension.Cotangent.mk y, (0 : A ⧸ I)) := by
      change
        eTilde.val.app (Opposite.op ⊤)
            (fM.val.app (Opposite.op ⊤)
              (tilde.toOpen Mmod ⊤ (Algebra.Extension.Cotangent.mk y))) =
          tilde.toOpen ProdMod ⊤ (Algebra.Extension.Cotangent.mk y, (0 : A ⧸ I))
      rw [step1]
      change
        (tilde.map eIso.hom).val.app (Opposite.op ⊤)
            (tilde.toOpen _ ⊤ (Algebra.Extension.Cotangent.mk ⟨Polynomial.C y.val, hxmem⟩)) =
          tilde.toOpen ProdMod ⊤ (Algebra.Extension.Cotangent.mk y, (0 : A ⧸ I))
      exact
        (TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen eIso.hom ⊤
            (Algebra.Extension.Cotangent.mk ⟨Polynomial.C y.val, hxmem⟩)).trans
          (congrArg (fun t : ProdMod => tilde.toOpen ProdMod ⊤ t) heC)
    have hR :
        (tilde.map inlHom).val.app (Opposite.op ⊤)
            (tilde.toOpen Mmod ⊤ (Algebra.Extension.Cotangent.mk y)) =
          tilde.toOpen ProdMod ⊤ (Algebra.Extension.Cotangent.mk y, (0 : A ⧸ I)) :=
      (TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen inlHom ⊤
          (Algebra.Extension.Cotangent.mk y)).trans
        (congrArg (fun t : ProdMod => tilde.toOpen ProdMod ⊤ t) hinl)
    exact hL.trans hR.symm
  -- fB ≫ eTilde = tilde.map inrHom via FullyFaithful + map_smul
  have hB' : fB ≫ eTilde = tilde.map inrHom := by
    let ff := tilde.fullyFaithfulFunctor (R := R)
    let gB : Bmod ⟶ Pmod := ff.preimage fB
    have hgB : tilde.map gB = fB := by
      simpa [tilde.functor_map] using ff.map_preimage fB
    have hMod : gB ≫ eIso.hom = inrHom := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro b
      have hxmem : (Polynomial.X : A[X]) ∈ P2.ker := by
        change (Polynomial.aeval (0 : A ⧸ I) : A[X] →ₐ[A] A ⧸ I) Polynomial.X = 0
        simp
      have toOpen_inj {a b' : ↑ProdMod}
          (h : tilde.toOpen ProdMod ⊤ a = tilde.toOpen ProdMod ⊤ b') : a = b' := by
        have ha := Iso.hom_inv_id_apply (tilde.isoTop ProdMod) a
        have hb := Iso.hom_inv_id_apply (tilde.isoTop ProdMod) b'
        simp only [tilde.isoTop_hom] at ha hb
        exact ha.symm.trans ((congrArg _ h).trans hb)
      have heX :
          (eIso.hom : Pmod ⟶ ProdMod)
              (Algebra.Extension.Cotangent.mk ⟨Polynomial.X, hxmem⟩) =
            ((0 : P1.Cotangent), (1 : A ⧸ I)) :=
        hX ⟨Polynomial.X, hxmem⟩ rfl
      have hinr :
          (inrHom : Bmod ⟶ ProdMod) (1 : A ⧸ I) =
            ((0 : P1.Cotangent), (1 : A ⧸ I)) :=
        LinearMap.inr_apply (R := A ⧸ I) (M := P1.Cotangent) (M₂ := A ⧸ I) (1 : A ⧸ I)
      have hb1 : (gB ≫ eIso.hom).hom (1 : A ⧸ I) = inrHom.hom (1 : A ⧸ I) := by
        apply toOpen_inj
        have hfB :
            fB.val.app (Opposite.op ⊤) (tilde.toOpen Bmod ⊤ (1 : A ⧸ I)) =
              tilde.toOpen Pmod ⊤ (gB.hom (1 : A ⧸ I)) := by
          have := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen gB ⊤ (1 : A ⧸ I)
          rw [← hgB]
          exact this
        have hL :
            tilde.toOpen ProdMod ⊤ ((gB ≫ eIso.hom).hom (1 : A ⧸ I)) =
              eTilde.val.app (Opposite.op ⊤)
                (fB.val.app (Opposite.op ⊤) (tilde.toOpen Bmod ⊤ (1 : A ⧸ I))) := by
          have hmap :=
            TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen eIso.hom ⊤ (gB.hom (1 : A ⧸ I))
          have :
              tilde.toOpen ProdMod ⊤ ((gB ≫ eIso.hom).hom (1 : A ⧸ I)) =
                (tilde.map eIso.hom).val.app (Opposite.op ⊤)
                  (tilde.toOpen Pmod ⊤ (gB.hom (1 : A ⧸ I))) := by
            simpa [ModuleCat.comp_apply] using hmap.symm
          change
            tilde.toOpen ProdMod ⊤ ((gB ≫ eIso.hom).hom (1 : A ⧸ I)) =
              eTilde.val.app (Opposite.op ⊤)
                (fB.val.app (Opposite.op ⊤) (tilde.toOpen Bmod ⊤ (1 : A ⧸ I)))
          rw [this, ← hfB]
        have hL' :
            eTilde.val.app (Opposite.op ⊤)
                (fB.val.app (Opposite.op ⊤) (tilde.toOpen Bmod ⊤ (1 : A ⧸ I))) =
              tilde.toOpen ProdMod ⊤ ((0 : P1.Cotangent), (1 : A ⧸ I)) := by
          have step1 := hB ⟨Polynomial.X, hxmem⟩ rfl
          change
            (tilde.map eIso.hom).val.app (Opposite.op ⊤)
                (fB.val.app (Opposite.op ⊤) (tilde.toOpen Bmod ⊤ (1 : A ⧸ I))) =
              tilde.toOpen ProdMod ⊤ ((0 : P1.Cotangent), (1 : A ⧸ I))
          rw [step1]
          change
            (tilde.map eIso.hom).val.app (Opposite.op ⊤)
                (tilde.toOpen _ ⊤ (Algebra.Extension.Cotangent.mk ⟨Polynomial.X, hxmem⟩)) =
              tilde.toOpen ProdMod ⊤ ((0 : P1.Cotangent), (1 : A ⧸ I))
          exact
            (TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen eIso.hom ⊤
                (Algebra.Extension.Cotangent.mk ⟨Polynomial.X, hxmem⟩)).trans
              (congrArg (fun t : ProdMod => tilde.toOpen ProdMod ⊤ t) heX)
        have hR :
            tilde.toOpen ProdMod ⊤ (inrHom.hom (1 : A ⧸ I)) =
              tilde.toOpen ProdMod ⊤ ((0 : P1.Cotangent), (1 : A ⧸ I)) :=
          congrArg (fun t : ProdMod => tilde.toOpen ProdMod ⊤ t) hinr
        exact (hL.trans hL').trans hR.symm
      have hb : b = b • (1 : A ⧸ I) := by simp
      rw [hb, map_smul, map_smul, hb1]
    rw [← hgB]
    change tilde.map gB ≫ tilde.map eIso.hom = tilde.map inrHom
    rw [← tilde.map_comp, hMod]
  -- standard desc is iso by mapping ModuleCat biproduct equations through tilde.map
  let stdDesc := biprod.desc (tilde.map inlHom) (tilde.map inrHom)
  let stdInv := biprod.lift (tilde.map fstHom) (tilde.map sndHom)
  have h_inl_fst : inlHom ≫ fstHom = 𝟙 Mmod := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  have h_inl_snd : inlHom ≫ sndHom = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  have h_inr_fst : inrHom ≫ fstHom = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  have h_inr_snd : inrHom ≫ sndHom = 𝟙 Bmod := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  have hadd : (fstHom ≫ inlHom) + (sndHom ≫ inrHom) = 𝟙 ProdMod := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (x.1, (0 : A ⧸ I)) + ((0 : P1.Cotangent), x.2) = x
    apply Prod.ext
    · exact add_zero x.1
    · exact zero_add x.2
  have hstdIso : IsIso stdDesc := by
    refine ⟨stdInv, ?_, ?_⟩
    · -- stdDesc ≫ stdInv = 𝟙
      apply biprod.hom_ext'
      · -- after inl
        simp only [Category.comp_id]
        have h1 : biprod.inl ≫ stdDesc = tilde.map inlHom := by
          simp only [stdDesc, biprod.inl_desc]
        have hgoal : tilde.map inlHom ≫ stdInv = biprod.inl := by
          have h2 :
              tilde.map inlHom ≫ stdInv =
                biprod.lift (tilde.map inlHom ≫ tilde.map fstHom)
                  (tilde.map inlHom ≫ tilde.map sndHom) := by
            dsimp only [stdInv]
            apply biprod.hom_ext
            · simp only [Category.assoc, biprod.lift_fst]
            · simp only [Category.assoc, biprod.lift_snd]
          rw [h2, ← tilde.map_comp, ← tilde.map_comp, h_inl_fst, h_inl_snd, tilde.map_id,
            tilde.map_zero]
          apply biprod.hom_ext
          · simp only [biprod.lift_fst, biprod.inl_fst]
          · simp only [biprod.lift_snd, biprod.inl_snd]
        rw [← Category.assoc, h1, hgoal]
      · -- after inr
        simp only [Category.comp_id]
        have h1 : biprod.inr ≫ stdDesc = tilde.map inrHom := by
          simp only [stdDesc, biprod.inr_desc]
        have hgoal : tilde.map inrHom ≫ stdInv = biprod.inr := by
          have h2 :
              tilde.map inrHom ≫ stdInv =
                biprod.lift (tilde.map inrHom ≫ tilde.map fstHom)
                  (tilde.map inrHom ≫ tilde.map sndHom) := by
            dsimp only [stdInv]
            apply biprod.hom_ext
            · simp only [Category.assoc, biprod.lift_fst]
            · simp only [Category.assoc, biprod.lift_snd]
          rw [h2, ← tilde.map_comp, ← tilde.map_comp, h_inr_fst, h_inr_snd, tilde.map_id,
            tilde.map_zero]
          apply biprod.hom_ext
          · simp only [biprod.lift_fst, biprod.inr_fst]
          · simp only [biprod.lift_snd, biprod.inr_snd]
        rw [← Category.assoc, h1, hgoal]
    · -- stdInv ≫ stdDesc = 𝟙
      have h1 :
          stdInv ≫ stdDesc =
            tilde.map fstHom ≫ tilde.map inlHom + tilde.map sndHom ≫ tilde.map inrHom := by
        simp only [stdInv, stdDesc, biprod.lift_desc]
      rw [h1, ← tilde.map_comp, ← tilde.map_comp, ← tilde.map_add, hadd, tilde.map_id]
  have hdesc : biprod.desc fM fB ≫ eTilde = stdDesc := by
    dsimp [stdDesc]
    rw [← hM', ← hB']
    apply biprod.hom_ext'
    · simp [biprod.inl_desc_assoc]
    · simp [biprod.inr_desc_assoc]
  have : IsIso (biprod.desc fM fB ≫ eTilde) := by
    rw [hdesc]
    exact hstdIso
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (biprod.desc fM fB) eTilde heTildeIso this

end HodgeAtoms
