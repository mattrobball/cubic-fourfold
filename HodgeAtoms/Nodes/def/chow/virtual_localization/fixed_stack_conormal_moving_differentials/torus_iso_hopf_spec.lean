module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial.api

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj CategoryTheory.Obj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The spectrum of the group algebra of `Λ`, as a group over `Spec R`. -/
local notation "HSpec(" R ", " Λ ")" => ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
  (op (CommHopfAlgCat.of R (MonoidAlgebra R Λ)))).X
/-- The global function of `HSpec(R, Λ)` given by a group element. -/
local notation "chr(" R ", " Λ "; " x ")" =>
  (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R Λ))).inv (MonoidAlgebra.single (x : Λ) (1 : R))

/-- The split torus over `Spec R` is the spectrum of the group algebra of its characters, and the
functions given by characters are the Laurent monomials. -/
theorem exists_splitTorusOver_iso_hopfSpec (r : ℕ) (R : Type u) [CommRing R] :
    ∃ (Λ : Type u) (_ : AddCommGroup Λ) (_ : DecidableEq Λ)
      (e : (splitTorusOver (Spec (CommRingCat.of R)) (ULift.{u} (Fin r))).X ≅
        HSpec(R, Multiplicative Λ)),
      IsMonHom e.hom ∧ ∀ χ : Multiplicative Λ, ∃ ψ : TauCeti.SplitTorus.characterGroup (Fin r),
        (ψ = 1 ↔ χ = 1) ∧ e.hom.left.appTop chr(R, Multiplicative Λ; χ⁻¹) =
          splitTorusMonomial (Spec (CommRingCat.of R)) ψ := by
  classical
  let e₁ : TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r)) ≅
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (op (CommHopfAlgCat.of R
          (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))))) :=
    eqToIso (TauCeti.DiagonalizableGroup.groupScheme_def R
      (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))
  let e₂ := splitTorusOverSpecIso R (ULift.{u} (Fin r)) ≪≫ e₁
  refine ⟨ULift.{u} (Fin r) →₀ ℤ, inferInstance, inferInstance,
    (Grp.forget (Over (Spec (CommRingCat.of R)))).mapIso e₂, ?_, ?_⟩
  · show IsMonHom e₂.hom.hom.hom
    infer_instance
  · intro χ
    set ψfun : Fin r → ℤ := fun i => Multiplicative.toAdd χ⁻¹ ⟨i⟩ with hψfun
    refine ⟨Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm ψfun), ?_, ?_⟩
    · have htoAdd : Multiplicative.toAdd χ⁻¹ = 0 ↔ χ = 1 := by
        constructor
        · intro h0
          have h1 : χ⁻¹ = 1 := by
            simpa using congrArg Multiplicative.ofAdd h0
          exact inv_eq_one.mp h1
        · intro hχ
          rw [hχ]
          simp
      constructor
      · intro hψ
        have h0 : Finsupp.equivFunOnFinite.symm ψfun = 0 := by
          have hcongr := congrArg Multiplicative.toAdd hψ
          simpa using hcongr
        refine htoAdd.mp ?_
        ext x
        obtain ⟨i⟩ := x
        have hi0 : (Finsupp.equivFunOnFinite.symm ψfun) i = 0 := by
          simp [h0]
        have hi : ψfun i = 0 := by
          simpa using hi0
        simpa [hψfun] using hi
      · intro hχ
        have h0 : Multiplicative.toAdd χ⁻¹ = 0 := htoAdd.mpr hχ
        have hψ0 : ψfun = 0 := by
          funext i
          simp [hψfun, h0]
        show Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm ψfun) = 1
        rw [ofAdd_eq_one, hψ0]
        ext i
        simp only [Finsupp.coe_equivFunOnFinite_symm, Pi.zero_apply, Finsupp.zero_apply]
    · -- The inverse torus scheme iso and its hom component, as explicit maps.
      let invmap : Spec (CommRingCat.of
            (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))) ⟶
          (splitTorusOver (Spec (CommRingCat.of R)) (ULift.{u} (Fin r))).X.left :=
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
          (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))).symm ≫
          (splitTorusOverSpecIso R (ULift.{u} (Fin r))).inv.hom.hom.left
      let hmap : (splitTorusOver (Spec (CommRingCat.of R)) (ULift.{u} (Fin r))).X.left ⟶
          Spec (CommRingCat.of (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))) :=
        (splitTorusOverSpecIso R (ULift.{u} (Fin r))).hom.hom.hom.left ≫
          eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
            (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))
      have hinvmap : invmap =
          eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
            (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))).symm ≫
            (splitTorusOverSpecIso R (ULift.{u} (Fin r))).inv.hom.hom.left := rfl
      have hhmap : hmap =
          (splitTorusOverSpecIso R (ULift.{u} (Fin r))).hom.hom.hom.left ≫
            eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
              (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) := rfl
      have hsplit_inv_hom :
          (splitTorusOverSpecIso R (ULift.{u} (Fin r))).inv.hom.hom.left ≫
            (splitTorusOverSpecIso R (ULift.{u} (Fin r))).hom.hom.hom.left = 𝟙 _ := by
        have h := congrArg Over.Hom.left (congrArg Mon.Hom.hom
          (congrArg InducedCategory.Hom.hom
            (splitTorusOverSpecIso R (ULift.{u} (Fin r))).inv_hom_id))
        simpa only [Grp.comp_hom_hom, Over.comp_left, Grp.id_hom_hom, Over.id_left] using h
      have hinv_hom : invmap ≫ hmap = 𝟙 _ := by
        have step1 : invmap ≫ hmap =
            eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
              (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))).symm ≫
              (((splitTorusOverSpecIso R (ULift.{u} (Fin r))).inv.hom.hom.left ≫
                (splitTorusOverSpecIso R (ULift.{u} (Fin r))).hom.hom.hom.left) ≫
                eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
                  (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))) := by
          rw [hinvmap, hhmap, Category.assoc,
            ← Category.assoc (splitTorusOverSpecIso R (ULift.{u} (Fin r))).inv.hom.hom.left
              (splitTorusOverSpecIso R (ULift.{u} (Fin r))).hom.hom.hom.left
              (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
                (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))))]
        rw [step1, hsplit_inv_hom, Category.id_comp, eqToHom_trans]
        exact eqToHom_refl _ _
      have heleft : ((Grp.forget (Over (Spec (CommRingCat.of R)))).mapIso e₂).hom.left =
          (splitTorusOverSpecIso R (ULift.{u} (Fin r))).hom.hom.hom.left ≫
            (eqToIso (TauCeti.DiagonalizableGroup.groupScheme_def R
              (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))).hom.hom.hom.left := rfl
      have heh : ((Grp.forget (Over (Spec (CommRingCat.of R)))).mapIso e₂).hom.left ≫
            eqToHom (TauCeti.hopfSpec_obj_X_left R
              (CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))))) =
          hmap := by
        rw [heleft, hhmap, Category.assoc]
        congr 1
        have h1 : (eqToIso (TauCeti.DiagonalizableGroup.groupScheme_def R
              (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))).hom.hom.hom.left =
            eqToHom (congrArg (fun K : Grp (Over (Spec (CommRingCat.of R))) => K.X.left)
              (TauCeti.DiagonalizableGroup.groupScheme_def R
                (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))) :=
          TauCeti.DiagonalizableGroup.eqToHom_hom_hom_left
            (TauCeti.DiagonalizableGroup.groupScheme_def R
              (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))
        rw [h1, eqToHom_trans]
      have hinv_e : invmap ≫ ((Grp.forget (Over (Spec (CommRingCat.of R)))).mapIso e₂).hom.left =
          eqToHom (TauCeti.hopfSpec_obj_X_left R
            (CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))))).symm := by
        apply (cancel_mono (eqToHom (TauCeti.hopfSpec_obj_X_left R
          (CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))))))).mp
        rw [Category.assoc, heh, hinv_hom, eqToHom_trans]
        exact (eqToHom_refl _ _).symm
      have happ : ∀ {X Y Z : Scheme.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) (s : Γ(Z, ⊤)),
          (p ≫ q).appTop s = p.appTop (q.appTop s) := fun p q s => rfl
      have happ_id : ∀ {X : Scheme.{u}} (s : Γ(X, ⊤)), ((𝟙 X : X ⟶ X).appTop s) = s :=
        fun s => rfl
      have hsplit_hom_inv :
          (splitTorusOverSpecIso R (ULift.{u} (Fin r))).hom.hom.hom.left ≫
            (splitTorusOverSpecIso R (ULift.{u} (Fin r))).inv.hom.hom.left = 𝟙 _ := by
        have h := congrArg Over.Hom.left (congrArg Mon.Hom.hom
          (congrArg InducedCategory.Hom.hom
            (splitTorusOverSpecIso R (ULift.{u} (Fin r))).hom_inv_id))
        simpa only [Grp.comp_hom_hom, Over.comp_left, Grp.id_hom_hom, Over.id_left] using h
      have hhom_inv : hmap ≫ invmap = 𝟙 _ := by
        have hmid : eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
              (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) ≫
              eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
                (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))).symm = 𝟙 _ := by
          rw [eqToHom_trans]
          exact eqToHom_refl _ _
        rw [hhmap, hinvmap, Category.assoc,
          ← Category.assoc (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
              (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))))
            (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
              (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))).symm)
            (splitTorusOverSpecIso R (ULift.{u} (Fin r))).inv.hom.hom.left,
          hmid, Category.id_comp, hsplit_hom_inv]
      have hinj : Function.Injective (fun s : Γ((splitTorusOver (Spec (CommRingCat.of R))
            (ULift.{u} (Fin r))).X.left, ⊤) =>
          invmap.appTop s) := by
        refine Function.LeftInverse.injective (g := fun s => hmap.appTop s) ?_
        intro s
        show hmap.appTop (invmap.appTop s) = s
        rw [← happ, hhom_inv, happ_id]
      have hL : invmap.appTop
            (((Grp.forget (Over (Spec (CommRingCat.of R)))).mapIso e₂).hom.left.appTop
              chr(R, Multiplicative (ULift.{u} (Fin r) →₀ ℤ); χ⁻¹)) =
          (Scheme.ΓSpecIso (CommRingCat.of
            (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))))).inv
              (MonoidAlgebra.single χ⁻¹ 1) := by
        have hrfl : (eqToHom (TauCeti.hopfSpec_obj_X_left R
              (CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))))).symm).appTop
              chr(R, Multiplicative (ULift.{u} (Fin r) →₀ ℤ); χ⁻¹) =
            (Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))))).inv
                (MonoidAlgebra.single χ⁻¹ 1) := rfl
        exact (happ invmap _ _).symm.trans
          ((congrArg (fun φ => φ.appTop chr(R, Multiplicative (ULift.{u} (Fin r) →₀ ℤ); χ⁻¹))
            hinv_e).trans hrfl)
      have hw : TauCeti.SplitTorus.weightCharacter (fun i : ULift.{u} (Fin r) => ψfun i.down) =
          χ⁻¹ := by
        have hfun : (fun i : ULift.{u} (Fin r) => ψfun i.down) =
            ⇑(Multiplicative.toAdd χ⁻¹) := by
          funext i
          obtain ⟨i⟩ := i
          show Multiplicative.toAdd χ⁻¹ ⟨i⟩ = Multiplicative.toAdd χ⁻¹ ⟨i⟩
          rfl
        rw [hfun, TauCeti.SplitTorus.weightCharacter_coe, ofAdd_toAdd]
      have hR : invmap.appTop (splitTorusMonomial (Spec (CommRingCat.of R)) ψfun) =
          (Scheme.ΓSpecIso (CommRingCat.of
            (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))))).inv
              (MonoidAlgebra.single χ⁻¹ 1) := by
        have hfst : invmap ≫
              pullback.fst (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ)
                (ULift.{u} (Fin r))).X.hom (specULiftZIsTerminal.from (Spec (CommRingCat.of R))) ≫
              eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
                (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) =
            Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapRingHom _
              ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom))) := by
          calc invmap ≫
                pullback.fst (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ)
                  (ULift.{u} (Fin r))).X.hom
                    (specULiftZIsTerminal.from (Spec (CommRingCat.of R))) ≫
                eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
                  (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))
              = eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
                  (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))).symm ≫
                  (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
                    (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) ≫
                    Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapRingHom _
                      ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom)))) := by
                rw [hinvmap, Category.assoc, splitTorusOverSpecIso_inv_fst_eqToHom]
            _ = Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapRingHom _
                  ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom))) := by
                rw [← Category.assoc, eqToHom_trans,
                  show eqToHom ((TauCeti.DiagonalizableGroup.groupScheme_X_left R
                      (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))).symm.trans
                    (TauCeti.DiagonalizableGroup.groupScheme_X_left R
                      (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))) = 𝟙 _
                    from eqToHom_refl _ _, Category.id_comp]
        rw [splitTorusMonomial_eq_fst_appTop]
        have step : invmap.appTop
              ((pullback.fst (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ)
                  (ULift.{u} (Fin r))).X.hom
                    (specULiftZIsTerminal.from (Spec (CommRingCat.of R)))).appTop
                ((eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
                    (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))).appTop
                  ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra (ULift.{u} ℤ)
                      (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))))).inv
                    (MonoidAlgebra.single
                      (TauCeti.SplitTorus.weightCharacter (fun i : ULift.{u} (Fin r) => ψfun i.down))
                      1)))) =
            (invmap ≫ pullback.fst (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ)
                  (ULift.{u} (Fin r))).X.hom
                    (specULiftZIsTerminal.from (Spec (CommRingCat.of R))) ≫
                eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
                  (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra (ULift.{u} ℤ)
                  (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))))).inv
                (MonoidAlgebra.single
                  (TauCeti.SplitTorus.weightCharacter (fun i : ULift.{u} (Fin r) => ψfun i.down))
                  1)) :=
          (happ invmap _
            ((eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
                (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra (ULift.{u} ℤ)
                  (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))))).inv
                (MonoidAlgebra.single
                  (TauCeti.SplitTorus.weightCharacter (fun i : ULift.{u} (Fin r) => ψfun i.down))
                  1)))).symm.trans
            ((happ (invmap ≫ pullback.fst (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ)
                  (ULift.{u} (Fin r))).X.hom
                    (specULiftZIsTerminal.from (Spec (CommRingCat.of R))))
                (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
                  (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))))
                ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra (ULift.{u} ℤ)
                    (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))))).inv
                  (MonoidAlgebra.single
                    (TauCeti.SplitTorus.weightCharacter (fun i : ULift.{u} (Fin r) => ψfun i.down))
                    1))).symm.trans
              (congrArg (fun φ : Spec (CommRingCat.of
                      (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))) ⟶
                    Spec (CommRingCat.of (MonoidAlgebra (ULift.{u} ℤ)
                      (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))) =>
                  φ.appTop ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra (ULift.{u} ℤ)
                      (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))))).inv
                    (MonoidAlgebra.single
                      (TauCeti.SplitTorus.weightCharacter (fun i : ULift.{u} (Fin r) => ψfun i.down))
                      1)))
                (Category.assoc invmap
                  (pullback.fst (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ)
                    (ULift.{u} (Fin r))).X.hom
                      (specULiftZIsTerminal.from (Spec (CommRingCat.of R))))
                  (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
                    (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))))))
        rw [step, hfst, hw]
        have hn := congrArg (fun φ : CommRingCat.of (MonoidAlgebra (ULift.{u} ℤ)
              (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) ⟶
              Γ(Spec (CommRingCat.of (MonoidAlgebra R
                (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))), ⊤) =>
            φ.hom (MonoidAlgebra.single χ⁻¹ (1 : ULift.{u} ℤ)))
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (MonoidAlgebra.mapRingHom _
            ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom))))
        simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hn
        have hrw : (CommRingCat.ofHom (MonoidAlgebra.mapRingHom _
              ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom))).hom
              (MonoidAlgebra.single χ⁻¹ (1 : ULift.{u} ℤ)) =
            MonoidAlgebra.single χ⁻¹ (1 : R) := by
          show MonoidAlgebra.mapRingHom _ _
              (MonoidAlgebra.single χ⁻¹ (1 : ULift.{u} ℤ)) =
            MonoidAlgebra.single χ⁻¹ (1 : R)
          rw [MonoidAlgebra.mapRingHom_single, map_one]
        rw [hrw] at hn
        exact hn.symm
      exact hinj (hL.trans hR.symm)

end HodgeAtoms
