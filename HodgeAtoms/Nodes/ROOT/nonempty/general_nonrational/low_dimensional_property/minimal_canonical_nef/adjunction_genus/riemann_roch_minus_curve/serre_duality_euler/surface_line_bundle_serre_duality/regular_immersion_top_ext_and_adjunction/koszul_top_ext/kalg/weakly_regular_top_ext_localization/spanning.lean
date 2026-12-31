module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.Regular.RegularSequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_family
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import TauCeti.Algebra.Homology.Ext.Basic

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Spanning and resolution-independence for top Koszul Ext classes: every class in
`Ext^c_A(A/I, L)` is, for either of two Koszul resolutions of the quotient by `f`, the
image of the top Koszul cocycle class of a single `l : L`, with the same `l` for both
resolutions. -/
theorem weaklyRegularExtTopSpanningKoszulClasses
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L] :
    let I : Ideal A := Ideal.ofList (List.ofFn f)
    let B := A ⧸ I
    let topS : Set.powersetCard (Fin c) c :=
      ⟨Finset.univ, by
        rw [Set.powersetCard.mem_iff]
        simp [Finset.card_univ, Fintype.card_fin]⟩
    let φf : Module.Dual A (Fin c → A) := dotProductEquiv A (Fin c) f
    let Z := ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range φf)))
    ∀ (res res' : ProjectiveResolution Z)
      (isoK : res.complex ≅ TauCeti.koszulComplex φf)
      (isoK' : res'.complex ≅ TauCeti.koszulComplex φf)
      (eIJ eIJ' : (A ⧸ Ideal.span (Set.range φf)) ≃ₗ[A] B),
      (∀ a, eIJ (Ideal.Quotient.mk (Ideal.span (Set.range φf)) a) =
          Ideal.Quotient.mk I a) →
      (∀ a, eIJ' (Ideal.Quotient.mk (Ideal.span (Set.range φf)) a) =
          Ideal.Quotient.mk I a) →
      res.π = isoK.hom ≫ koszulAugmentationChainMap A (Fin c → A) φf →
      res'.π = isoK'.hom ≫ koszulAugmentationChainMap A (Fin c → A) φf →
      ∀ y : Abelian.Ext (ModuleCat.of A B) (ModuleCat.of A L) c,
        ∃ l : L,
          ∃ (h1 : res.complex.d (c + 1) c ≫
              (isoK.hom.f c ≫ ModuleCat.ofHom
                (LinearMap.smulRight
                  (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0)
            (h2 : res'.complex.d (c + 1) c ≫
              (isoK'.hom.f c ≫ ModuleCat.ofHom
                (LinearMap.smulRight
                  (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0),
            y = Abelian.Ext.precompOfLinear
                (Abelian.Ext.mk₀ (ModuleCat.ofHom
                  ((ULift.moduleEquiv (R := A)
                      (M := A ⧸ Ideal.span (Set.range φf))).symm.toLinearMap.comp
                    eIJ.symm.toLinearMap)))
                A (ModuleCat.of A L) (zero_add c)
                (res.extMk
                  (isoK.hom.f c ≫ ModuleCat.ofHom
                    (LinearMap.smulRight
                      (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l))
                  (c + 1) rfl h1) ∧
            y = Abelian.Ext.precompOfLinear
                (Abelian.Ext.mk₀ (ModuleCat.ofHom
                  ((ULift.moduleEquiv (R := A)
                      (M := A ⧸ Ideal.span (Set.range φf))).symm.toLinearMap.comp
                    eIJ'.symm.toLinearMap)))
                A (ModuleCat.of A L) (zero_add c)
                (res'.extMk
                  (isoK'.hom.f c ≫ ModuleCat.ofHom
                    (LinearMap.smulRight
                      (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l))
                  (c + 1) rfl h2) := by
  intro I B topS φf Z res res' isoK isoK' eIJ eIJ' heIJ heIJ' hπ hπ' y
  have heIJeq : eIJ = eIJ' := by
    apply LinearEquiv.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [heIJ a, heIJ' a]
  have hindep : ∀ (g : (TauCeti.koszulComplex φf).X c ⟶ ModuleCat.of A L)
      (hd : res.complex.d (c + 1) c ≫ (isoK.hom.f c ≫ g) = 0)
      (hd' : res'.complex.d (c + 1) c ≫ (isoK'.hom.f c ≫ g) = 0),
      res.extMk (isoK.hom.f c ≫ g) (c + 1) rfl hd =
        res'.extMk (isoK'.hom.f c ≫ g) (c + 1) rfl hd' := by
    intro g hd hd'
    let φ : ProjectiveResolution.Hom res res' (𝟙 Z) :=
      ⟨ProjectiveResolution.lift (𝟙 Z) res res',
        by simpa using ProjectiveResolution.lift_commutes_zero (𝟙 Z) res res'⟩
    have hΨ : (isoK.hom ≫ isoK'.inv) ≫ res'.π =
        res.π ≫ (ChainComplex.single₀ (ModuleCat.{u} A)).map (𝟙 Z) := by
      have e1 : (isoK.hom ≫ isoK'.inv) ≫ res'.π =
          isoK.hom ≫ koszulAugmentationChainMap A (Fin c → A) φf := by
        rw [Category.assoc, hπ', ← Category.assoc isoK'.inv isoK'.hom
          (koszulAugmentationChainMap A (Fin c → A) φf), Iso.inv_hom_id, Category.id_comp]
      rw [e1, ← hπ]
      simp
    let h : Homotopy φ.hom (isoK.hom ≫ isoK'.inv) :=
      ProjectiveResolution.liftHomotopy (𝟙 Z) φ.hom (isoK.hom ≫ isoK'.inv)
        φ.hom_comp_π hΨ
    have hdΦ : res.complex.d (c + 1) c ≫ (φ.hom.f c ≫ (isoK'.hom.f c ≫ g)) = 0 := by
      rw [← Category.assoc, ← φ.hom.comm (c + 1) c, Category.assoc, hd']
      simp
    have hmk := ProjectiveResolution.mk₀_comp_extMk (R := res') (R' := res) (g := 𝟙 Z)
      (isoK'.hom.f c ≫ g) (c + 1) rfl hd' φ
    have hid : (Abelian.Ext.mk₀ (𝟙 Z)).comp
          (res'.extMk (isoK'.hom.f c ≫ g) (c + 1) rfl hd') (zero_add c) =
        res'.extMk (isoK'.hom.f c ≫ g) (c + 1) rfl hd' := by
      simp
    have hΨg : (isoK.hom ≫ isoK'.inv).f c ≫ (isoK'.hom.f c ≫ g) =
        isoK.hom.f c ≫ g := by
      have hinv : (isoK.hom ≫ isoK'.inv).f c ≫ isoK'.hom.f c = isoK.hom.f c := by
        rw [HomologicalComplex.comp_f, Category.assoc, ← HomologicalComplex.comp_f,
          Iso.inv_hom_id, HomologicalComplex.id_f, Category.comp_id]
      calc (isoK.hom ≫ isoK'.inv).f c ≫ (isoK'.hom.f c ≫ g)
          = ((isoK.hom ≫ isoK'.inv).f c ≫ isoK'.hom.f c) ≫ g := (Category.assoc _ _ _).symm
        _ = isoK.hom.f c ≫ g := by rw [hinv]
    have hdΨ : res.complex.d (c + 1) c ≫
        ((isoK.hom ≫ isoK'.inv).f c ≫ (isoK'.hom.f c ≫ g)) = 0 := by
      rw [hΨg]
      exact hd
    have hΦΨ : res.extMk (φ.hom.f c ≫ (isoK'.hom.f c ≫ g)) (c + 1) rfl hdΦ =
        res.extMk ((isoK.hom ≫ isoK'.inv).f c ≫ (isoK'.hom.f c ≫ g)) (c + 1) rfl hdΨ := by
      have hcomm := h.comm c
      rw [dNext_nat,
        prevD_eq _ (show (ComplexShape.down ℕ).Rel (c + 1) c from rfl)] at hcomm
      have hprev : h.hom c (c + 1) ≫ res'.complex.d (c + 1) c ≫
          isoK'.hom.f c ≫ g = 0 := by
        rw [hd']
        simp
      have hdiff : (φ.hom.f c ≫ (isoK'.hom.f c ≫ g)) -
            ((isoK.hom ≫ isoK'.inv).f c ≫ (isoK'.hom.f c ≫ g)) =
          res.complex.d c (c - 1) ≫ (h.hom (c - 1) c ≫ (isoK'.hom.f c ≫ g)) := by
        have h2 := congrArg (fun u => u ≫ (isoK'.hom.f c ≫ g)) hcomm
        simp only [Preadditive.add_comp, Category.assoc] at h2
        rw [hprev, add_zero] at h2
        rw [h2, add_sub_cancel_right]
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · have hd0 : res.complex.d 0 (0 - 1) = 0 := by
          have hnot : ¬ (ComplexShape.down ℕ).Rel 0 0 := by simp
          exact HomologicalComplex.shape _ _ _ hnot
        have hcoc : φ.hom.f 0 ≫ (isoK'.hom.f 0 ≫ g) =
            (isoK.hom ≫ isoK'.inv).f 0 ≫ (isoK'.hom.f 0 ≫ g) := by
          have h0 : (φ.hom.f 0 ≫ (isoK'.hom.f 0 ≫ g)) -
              ((isoK.hom ≫ isoK'.inv).f 0 ≫ (isoK'.hom.f 0 ≫ g)) = 0 := by
            rw [hdiff, hd0]
            simp
          exact sub_eq_zero.mp h0
        exact ProjectiveResolution.extMk.congr_simp res _ _ hcoc _ _ rfl rfl hdΦ
      · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hc)
        have hsub := ProjectiveResolution.sub_extMk (R := res)
          (φ.hom.f (p + 1) ≫ (isoK'.hom.f (p + 1) ≫ g))
          ((isoK.hom ≫ isoK'.inv).f (p + 1) ≫ (isoK'.hom.f (p + 1) ≫ g))
          (p + 1 + 1) rfl hdΦ hdΨ
        apply sub_eq_zero.mp
        rw [hsub]
        refine (res.extMk_eq_zero_iff _ _ _ _ p rfl).mpr ⟨h.hom p (p + 1) ≫
          (isoK'.hom.f (p + 1) ≫ g), ?_⟩
        exact hdiff.symm
    have hΨeq : res.extMk ((isoK.hom ≫ isoK'.inv).f c ≫ (isoK'.hom.f c ≫ g))
          (c + 1) rfl hdΨ =
        res.extMk (isoK.hom.f c ≫ g) (c + 1) rfl hd :=
      ProjectiveResolution.extMk.congr_simp res _ _ hΨg _ _ rfl rfl hdΨ
    calc res.extMk (isoK.hom.f c ≫ g) (c + 1) rfl hd
        = res.extMk ((isoK.hom ≫ isoK'.inv).f c ≫ (isoK'.hom.f c ≫ g))
            (c + 1) rfl hdΨ := hΨeq.symm
      _ = res.extMk (φ.hom.f c ≫ (isoK'.hom.f c ≫ g)) (c + 1) rfl hdΦ := hΦΨ.symm
      _ = res'.extMk (isoK'.hom.f c ≫ g) (c + 1) rfl hd' := by
          rw [← hmk, hid]
  let eB : ModuleCat.of A B ⟶ Z := ModuleCat.ofHom
    ((ULift.moduleEquiv (R := A) (M := A ⧸ Ideal.span (Set.range φf))).symm.toLinearMap.comp
      eIJ.symm.toLinearMap)
  let eZ : Z ⟶ ModuleCat.of A B := ModuleCat.ofHom
    (eIJ.toLinearMap.comp
      (ULift.moduleEquiv (R := A) (M := A ⧸ Ideal.span (Set.range φf))).toLinearMap)
  have heBeZ : eB ≫ eZ = 𝟙 (ModuleCat.of A B) := by
    have h1 : ∀ a : A, eIJ.symm (Ideal.Quotient.mk I a) =
        Ideal.Quotient.mk (Ideal.span (Set.range φf)) a := fun a => by
      rw [← heIJ a]
      exact LinearEquiv.symm_apply_apply eIJ _
    apply CategoryTheory.ConcreteCategory.hom_ext
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    simp [eB, eZ, h1, heIJ]
  have hcomp0 : ∀ w : Abelian.Ext (ModuleCat.of A B) (ModuleCat.of A L) c,
      Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ eB) A (ModuleCat.of A L) (zero_add c)
        (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ eZ) A (ModuleCat.of A L) (zero_add c) w) =
        w := by
    intro w
    show (Abelian.Ext.mk₀ eB).comp ((Abelian.Ext.mk₀ eZ).comp w (zero_add c)) (zero_add c) = w
    rw [← Abelian.Ext.comp_assoc_of_first_deg_zero, Abelian.Ext.mk₀_comp_mk₀, heBeZ]
    simp
  obtain ⟨ψ, hψcoc, hψext⟩ := res.extMk_surjective
    (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ eZ) A (ModuleCat.of A L) (zero_add c) y)
    (c + 1) rfl
  let ψK : (TauCeti.koszulComplex φf).X c ⟶ ModuleCat.of A L := isoK.inv.f c ≫ ψ
  let elt : ⋀[A]^c (Fin c → A) :=
    exteriorPower.ιMulti_family A c (Pi.basisFun A (Fin c)) topS
  let l : L := ψK.hom elt
  have hθ : ψK.hom = LinearMap.smulRight
      (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l := by
    apply ((Pi.basisFun A (Fin c)).exteriorPower c).ext
    intro s
    have hs : s = topS := by
      apply Subtype.ext
      show s.val = Finset.univ
      apply Finset.eq_univ_of_card
      have h2 := s.2
      rw [Set.powersetCard.mem_iff] at h2
      rw [Fintype.card_fin]
      exact h2
    rw [hs, exteriorPower.basis_apply]
    show ψK.hom elt = _
    rw [LinearMap.smulRight_apply, exteriorPower.ιMultiDual_apply_diag, one_smul]
  have hψK : ψK = ModuleCat.ofHom (LinearMap.smulRight
      (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l) := by
    rw [← hθ]
    exact (ModuleCat.ofHom_hom ψK).symm
  have hψeq : ψ = isoK.hom.f c ≫ ψK := by
    have hinv : isoK.hom.f c ≫ isoK.inv.f c = 𝟙 _ := by
      simpa using HomologicalComplex.congr_hom isoK.hom_inv_id c
    calc ψ = 𝟙 _ ≫ ψ := (Category.id_comp ψ).symm
      _ = (isoK.hom.f c ≫ isoK.inv.f c) ≫ ψ := by rw [hinv]
      _ = isoK.hom.f c ≫ ψK := Category.assoc _ _ _
  have h1 : res.complex.d (c + 1) c ≫ (isoK.hom.f c ≫
      ModuleCat.ofHom (LinearMap.smulRight
        (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0 := by
    rw [← hψK, ← hψeq]
    exact hψcoc
  have hKd0 : (TauCeti.koszulComplex φf).d (c + 1) c = 0 := by
    have hsub : Subsingleton (⋀[A]^(c + 1) (Fin c → A)) :=
      exteriorPower.subsingleton_of_span_eq_top_of_card_lt
        (⇑(Pi.basisFun A (Fin c))) (Pi.basisFun A (Fin c)).span_eq (c + 1)
        (by simp)
    haveI := hsub
    have hkd : TauCeti.koszulDifferential φf c = 0 :=
      LinearMap.ext fun x => by rw [Subsingleton.elim x 0]; simp
    rw [TauCeti.koszulComplex_d, hkd]
    rfl
  have h2 : res'.complex.d (c + 1) c ≫ (isoK'.hom.f c ≫
      ModuleCat.ofHom (LinearMap.smulRight
        (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0 := by
    calc res'.complex.d (c + 1) c ≫ (isoK'.hom.f c ≫
          ModuleCat.ofHom (LinearMap.smulRight
            (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l))
        = (res'.complex.d (c + 1) c ≫ isoK'.hom.f c) ≫
          ModuleCat.ofHom (LinearMap.smulRight
            (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l) :=
          (Category.assoc _ _ _).symm
      _ = (isoK'.hom.f (c + 1) ≫ (TauCeti.koszulComplex φf).d (c + 1) c) ≫
          ModuleCat.ofHom (LinearMap.smulRight
            (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l) := by
          rw [isoK'.hom.comm (c + 1) c]
      _ = 0 := by
          rw [hKd0]
          exact CategoryTheory.Limits.zero_comp
  have hy1 : y = Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ eB) A (ModuleCat.of A L)
      (zero_add c)
      (res.extMk (isoK.hom.f c ≫
        ModuleCat.ofHom (LinearMap.smulRight
          (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) (c + 1) rfl h1) := by
    have step1 : y = Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ eB) A (ModuleCat.of A L)
        (zero_add c) (res.extMk ψ (c + 1) rfl hψcoc) := by
      rw [hψext]
      exact (hcomp0 y).symm
    rw [step1]
    congr 1
    exact ProjectiveResolution.extMk.congr_simp res _ _
      (by rw [hψeq, hψK]) _ _ rfl rfl hψcoc
  have hy2 : y = Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ eB) A (ModuleCat.of A L)
      (zero_add c)
      (res'.extMk (isoK'.hom.f c ≫
        ModuleCat.ofHom (LinearMap.smulRight
          (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) (c + 1) rfl h2) := by
    rw [hy1]
    congr 1
    exact hindep _ h1 h2
  refine ⟨l, h1, h2, hy1, ?_⟩
  rw [← heIJeq]
  exact hy2

end HodgeAtoms
