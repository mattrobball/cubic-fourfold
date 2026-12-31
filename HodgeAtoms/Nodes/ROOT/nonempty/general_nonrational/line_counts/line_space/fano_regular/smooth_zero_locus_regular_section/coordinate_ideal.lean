module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.AlgebraicGeometry.Stalk
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Stalk
import Hironaka.Algebra.Local.Regular

public section

open AlgebraicGeometry CategoryTheory Opposite Ideal Limits
open scoped TensorProduct MonoidalCategory

set_option linter.style.haveILetI false

/-- At a point where a section of a rank-`r` bundle vanishes in the fiber, some stalk basis
has coordinate ideal equal to the kernel of the stalk map of the zero locus, so the quotient
of the stalk is the stalk of the zero locus. -/
theorem HodgeAtoms.coordinate_quotient_equiv
    {X Z : Scheme.{0}} (r : ℕ)
    (E : X.Modules)
    (hE : Scheme.Modules.isFiniteLocallyFree X E)
    (hRank : ∀ x : X,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank ⟨E, hE⟩ x = r)
    (s : SheafOfModules.unit X.ringCatSheaf ⟶ E)
    (i : Z ⟶ X) [IsClosedImmersion i]
    (hzero : ∀ (T : Scheme.{0}) (g : T ⟶ X),
      (∃ u : T ⟶ Z, u ≫ i = g) ↔ (Scheme.Modules.pullback g).map s = 0)
    (x : X)
    (hx : ∀ (b : Module.Basis (Fin r) (X.presheaf.stalk x) (E.presheaf.stalk x)),
      ∀ j : Fin r, IsLocalRing.residue (X.presheaf.stalk x)
        (b.repr (E.presheaf.germ ⊤ x (by simp)
          ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) s)) j) = 0) :
    ∃ b : Module.Basis (Fin r) (X.presheaf.stalk x) (E.presheaf.stalk x),
      ∃ z : Z, ∃ _ : i.base z = x,
        Nonempty ((X.presheaf.stalk x ⧸ ofList (List.ofFn fun j : Fin r =>
          b.repr (E.presheaf.germ ⊤ x (by simp)
            ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) s)) j)) ≃+*
          Z.presheaf.stalk z) := by
  let A : CommRingCat.{0} := X.presheaf.stalk x
  let freeM (Y : Scheme.{0}) : Y.Modules := SheafOfModules.free (R := Y.ringCatSheaf) (Fin r)
  let ιFreeM {Y : Scheme.{0}} (j : Fin r) : 𝟙_ Y.Modules ⟶ freeM Y :=
    SheafOfModules.ιFree (R := Y.ringCatSheaf) j
  let sM : 𝟙_ X.Modules ⟶ E := s
  -- Step 1: Trivialize the pullback of `E` to `Spec A` using a local basis of `E` around `x`.
  obtain ⟨U, hxU, σ, hσ, hfin⟩ :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exists_generatingSections ⟨E, hE⟩ x
  haveI : IsIso σ.π := hσ
  haveI : Finite σ.I := hfin
  have hcard : Nat.card σ.I = r := by
    rw [← TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_eq_natCard ⟨E, hE⟩ hxU σ,
      hRank x]
  let eqI : σ.I ≃ Fin r := Finite.equivFinOfCardEq hcard
  let eOver : E.over U ≅ SheafOfModules.free (Fin r) :=
    (asIso σ.π).symm ≪≫ SheafOfModules.freeFunctor.mapIso eqI.toIso
  let eRestr : (Scheme.Modules.pullback U.ι).obj E ≅ freeM U :=
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app E).symm ≪≫
      Scheme.Modules.restrictIsoFreeOfOverIsoFree E U eOver
  let e : (Scheme.Modules.pullback (X.fromSpecStalk x)).obj E ≅ freeM (Spec A) :=
    (Scheme.Modules.pullbackCongr (Scheme.Opens.fromSpecStalkOfMem_ι U x hxU).symm).app E ≪≫
      ((Scheme.Modules.pullbackComp (U.fromSpecStalkOfMem x hxU) U.ι).app E).symm ≪≫
      (Scheme.Modules.pullback (U.fromSpecStalkOfMem x hxU)).mapIso eRestr ≪≫
      SheafOfModules.pullbackObjFreeIso (U.fromSpecStalkOfMem x hxU).toRingCatSheafHom (Fin r)
  -- Step 2: Projections `πFree` and coordinates `c : Fin r → A` of the pulled-back section.
  let πFree {Y : Scheme.{0}} (j : Fin r) : freeM Y ⟶ 𝟙_ Y.Modules :=
    Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan (R := Y.ringCatSheaf) (Fin r))
      (fun k => if k = j then 𝟙 (SheafOfModules.unit Y.ringCatSheaf) else 0)
  have hιπ : ∀ {Y : Scheme.{0}} (k j : Fin r),
      ιFreeM (Y := Y) k ≫ πFree (Y := Y) j = if k = j then 𝟙 (𝟙_ Y.Modules) else 0 := by
    intro Y k j
    exact Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan (R := Y.ringCatSheaf) (Fin r))
      (fun k => if k = j then 𝟙 (SheafOfModules.unit Y.ringCatSheaf) else 0) k
  have hsum_id : ∀ {Y : Scheme.{0}},
      ∑ j : Fin r, πFree (Y := Y) j ≫ ιFreeM (Y := Y) j = 𝟙 (freeM Y) := by
    intro Y
    refine Cofan.IsColimit.hom_ext
      (SheafOfModules.isColimitFreeCofan (R := Y.ringCatSheaf) (Fin r)) _ _ fun k => ?_
    change ιFreeM (Y := Y) k ≫ (∑ j : Fin r, πFree (Y := Y) j ≫ ιFreeM (Y := Y) j) =
      ιFreeM (Y := Y) k ≫ 𝟙 (freeM Y)
    rw [Preadditive.comp_sum, Category.comp_id]
    have hterm : ∀ j : Fin r,
        ιFreeM (Y := Y) k ≫ (πFree (Y := Y) j ≫ ιFreeM (Y := Y) j) =
          if k = j then ιFreeM (Y := Y) j else 0 := by
      intro j
      rw [← Category.assoc, hιπ]
      split_ifs <;> simp
    simp [hterm]
  have hunit_smul_top : ∀ {Y : Scheme.{0}} (a : Γ(Y, ⊤)),
      ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (𝟙_ Y.Modules))
        (Scheme.Modules.globalSectionsSmul (𝟙_ Y.Modules) a) : Γ(Y, ⊤)) = a := by
    intro Y a
    have h0 :
        ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (𝟙_ Y.Modules))
          (Scheme.Modules.globalSectionsSmul (𝟙_ Y.Modules) a) : Γ(Y, ⊤)) =
        ((Scheme.Modules.globalSectionsSmul (𝟙_ Y.Modules) a).app ⊤) (1 : Γ(Y, ⊤)) :=
      Scheme.Modules.unitHomEquivTop_apply (𝟙_ Y.Modules)
        (Scheme.Modules.globalSectionsSmul (𝟙_ Y.Modules) a :
          SheafOfModules.unit Y.ringCatSheaf ⟶ 𝟙_ Y.Modules)
    have h1 :
        ((Scheme.Modules.globalSectionsSmul (𝟙_ Y.Modules) a).app ⊤) (1 : Γ(Y, ⊤)) =
        a • (1 : Γ(Y, ⊤)) :=
      Scheme.Modules.globalSectionsSmul_app_top_apply (𝟙_ Y.Modules) a (1 : Γ(Y, ⊤))
    rw [h0, h1, smul_eq_mul, mul_one]
  have hunit_eq_smul : ∀ {Y : Scheme.{0}} (m : 𝟙_ Y.Modules ⟶ 𝟙_ Y.Modules),
      m = Scheme.Modules.globalSectionsSmul (𝟙_ Y.Modules)
        ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (𝟙_ Y.Modules)) m) := by
    intro Y m
    apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (𝟙_ Y.Modules)).injective
    exact (hunit_smul_top ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (𝟙_ Y.Modules)) m)).symm
  let t : 𝟙_ (Spec A).Modules ⟶ freeM (Spec A) :=
    (Scheme.Modules.pullbackObjUnitIso (X.fromSpecStalk x)).inv ≫
      (Scheme.Modules.pullback (X.fromSpecStalk x)).map sM ≫ e.hom
  let c : Fin r → A := fun j =>
    (Scheme.ΓSpecIso A).hom ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (𝟙_ (Spec A).Modules)) (t ≫ πFree j))
  have ht_decomp :
      t = ∑ j : Fin r,
        Scheme.Modules.globalSectionsSmul (𝟙_ (Spec A).Modules) ((Scheme.ΓSpecIso A).inv (c j)) ≫
          ιFreeM (Y := Spec A) j := by
    calc
      t = t ≫ 𝟙 (freeM (Spec A)) := (Category.comp_id t).symm
      _ = t ≫ ∑ j : Fin r, πFree (Y := Spec A) j ≫ ιFreeM (Y := Spec A) j := by rw [hsum_id]
      _ = ∑ j : Fin r, (t ≫ πFree (Y := Spec A) j) ≫ ιFreeM (Y := Spec A) j := by
        rw [Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun j _ => (Category.assoc _ _ _).symm
      _ = ∑ j : Fin r,
            Scheme.Modules.globalSectionsSmul (𝟙_ (Spec A).Modules)
              ((Scheme.ΓSpecIso A).inv (c j)) ≫ ιFreeM (Y := Spec A) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have hc : (Scheme.ΓSpecIso A).inv (c j) =
            (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (𝟙_ (Spec A).Modules)) (t ≫ πFree j) := by
          dsimp [c]
          exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso A).hom_inv_id _
        rw [hc]
        exact hunit_eq_smul (t ≫ πFree j)
  -- Step 3: Pullback-zero criterion along `Spec.map φ ≫ X.fromSpecStalk x`.
  have hpull_zero : ∀ {B : CommRingCat.{0}} (φ : A ⟶ B),
      (Scheme.Modules.pullback (Spec.map φ ≫ X.fromSpecStalk x)).map sM = 0 ↔
        ∀ j : Fin r, φ (c j) = 0 := by
    intro B φ
    let pbFreeIso : (Scheme.Modules.pullback (Spec.map φ)).obj (freeM (Spec A)) ≅ freeM (Spec B) :=
      SheafOfModules.pullbackObjFreeIso (Spec.map φ).toRingCatSheafHom (Fin r)
    have hcomp :
        (Scheme.Modules.pullback (Spec.map φ ≫ X.fromSpecStalk x)).map sM = 0 ↔
          (Scheme.Modules.pullback (Spec.map φ)).map t ≫ pbFreeIso.hom = 0 := by
      let αU := (Scheme.Modules.pullbackComp (Spec.map φ) (X.fromSpecStalk x)).app (𝟙_ X.Modules)
      let αE := (Scheme.Modules.pullbackComp (Spec.map φ) (X.fromSpecStalk x)).app E
      have h1 :
          (Scheme.Modules.pullback (Spec.map φ ≫ X.fromSpecStalk x)).map sM =
            αU.inv ≫
              (Scheme.Modules.pullback (Spec.map φ)).map
                ((Scheme.Modules.pullback (X.fromSpecStalk x)).map sM) ≫
              αE.hom := by
        have hnat := (Scheme.Modules.pullbackComp (Spec.map φ) (X.fromSpecStalk x)).hom.naturality sM
        rw [Iso.eq_inv_comp]
        exact hnat.symm
      have h2 :
          (Scheme.Modules.pullback (Spec.map φ)).map t =
            (Scheme.Modules.pullback (Spec.map φ)).map
                (Scheme.Modules.pullbackObjUnitIso (X.fromSpecStalk x)).inv ≫
              (Scheme.Modules.pullback (Spec.map φ)).map
                ((Scheme.Modules.pullback (X.fromSpecStalk x)).map sM) ≫
              (Scheme.Modules.pullback (Spec.map φ)).map e.hom := by
        dsimp [t]
        rw [Functor.map_comp, Functor.map_comp]
      rw [h1, h2]
      constructor
      · intro h0
        have hmid :
            (Scheme.Modules.pullback (Spec.map φ)).map
              ((Scheme.Modules.pullback (X.fromSpecStalk x)).map sM) = 0 := by
          have h' := congrArg (fun g => αU.hom ≫ g ≫ αE.inv) h0
          simpa [Category.assoc] using h'
        rw [hmid, Limits.zero_comp, Limits.comp_zero, Limits.zero_comp]
      · intro h0
        let uIso := (Scheme.Modules.pullback (Spec.map φ)).mapIso
          (Scheme.Modules.pullbackObjUnitIso (X.fromSpecStalk x))
        let eIso := (Scheme.Modules.pullback (Spec.map φ)).mapIso e
        have h0' : uIso.inv ≫
            (Scheme.Modules.pullback (Spec.map φ)).map
              ((Scheme.Modules.pullback (X.fromSpecStalk x)).map sM) ≫
            eIso.hom ≫ pbFreeIso.hom = 0 := by
          simpa only [uIso, eIso, Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc] using h0
        have hmid :
            (Scheme.Modules.pullback (Spec.map φ)).map
              ((Scheme.Modules.pullback (X.fromSpecStalk x)).map sM) = 0 := by
          have h' := congrArg (fun g => uIso.hom ≫ g ≫ pbFreeIso.inv ≫ eIso.inv) h0'
          rw [Limits.zero_comp, Limits.comp_zero, ← Category.assoc uIso.hom, Iso.hom_inv_id_assoc,
            Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
            Iso.hom_inv_id, Category.comp_id] at h'
          exact h'
        rw [hmid, Limits.zero_comp, Limits.comp_zero]
    have hsum_pull :
        (Scheme.Modules.pullback (Spec.map φ)).map t ≫ pbFreeIso.hom =
          (Scheme.Modules.pullbackObjUnitIso (Spec.map φ)).hom ≫
            ∑ j : Fin r,
              Scheme.Modules.globalSectionsSmul (𝟙_ (Spec B).Modules)
                ((Scheme.ΓSpecIso B).inv (φ (c j))) ≫ ιFreeM (Y := Spec B) j := by
      rw [ht_decomp, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hstep := Scheme.Modules.pullback_map_globalSectionsSmul_comp_ιFree_comp_pullbackObjFreeIso_hom
        (Spec.map φ) ((Scheme.ΓSpecIso A).inv (c j)) j
      change (Scheme.Modules.pullback (Spec.map φ)).map
            (Scheme.Modules.globalSectionsSmul (𝟙_ (Spec A).Modules)
              ((Scheme.ΓSpecIso A).inv (c j)) ≫ SheafOfModules.ιFree j) ≫
          (SheafOfModules.pullbackObjFreeIso (Spec.map φ).toRingCatSheafHom (Fin r)).hom = _
      rw [hstep]
      have hnat : (Spec.map φ).appTop ((Scheme.ΓSpecIso A).inv (c j)) =
          (Scheme.ΓSpecIso B).inv (φ (c j)) :=
        (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) (c j)).symm
      rw [hnat]
    rw [hcomp, hsum_pull]
    constructor
    · intro h0 k
      have hsum0 :
          ∑ j : Fin r,
            Scheme.Modules.globalSectionsSmul (𝟙_ (Spec B).Modules)
              ((Scheme.ΓSpecIso B).inv (φ (c j))) ≫ ιFreeM (Y := Spec B) j = 0 := by
        have h' := congrArg (fun g => (Scheme.Modules.pullbackObjUnitIso (Spec.map φ)).inv ≫ g) h0
        rw [Iso.inv_hom_id_assoc, Limits.comp_zero] at h'
        exact h'
      have hk := congrArg (fun g => g ≫ πFree (Y := Spec B) k) hsum0
      rw [Preadditive.sum_comp, Limits.zero_comp] at hk
      have hterm : ∀ j : Fin r,
          (Scheme.Modules.globalSectionsSmul (𝟙_ (Spec B).Modules)
            ((Scheme.ΓSpecIso B).inv (φ (c j))) ≫ ιFreeM (Y := Spec B) j) ≫
            πFree (Y := Spec B) k =
            if j = k then
              Scheme.Modules.globalSectionsSmul (𝟙_ (Spec B).Modules)
                ((Scheme.ΓSpecIso B).inv (φ (c j)))
            else 0 := by
        intro j
        rw [Category.assoc, hιπ]
        split_ifs <;> simp
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
      have happ : (Scheme.ΓSpecIso B).inv (φ (c k)) = 0 := by
        have h1 := congrArg (fun g => (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (𝟙_ (Spec B).Modules)) g) hk
        rw [AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_zero] at h1
        exact (hunit_smul_top ((Scheme.ΓSpecIso B).inv (φ (c k)))).symm.trans h1
      have h2 := congrArg (Scheme.ΓSpecIso B).hom happ
      simpa using h2
    · intro hc0
      have hsum0 :
          ∑ j : Fin r,
            Scheme.Modules.globalSectionsSmul (𝟙_ (Spec B).Modules)
              ((Scheme.ΓSpecIso B).inv (φ (c j))) ≫ ιFreeM (Y := Spec B) j = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hc0 j, map_zero, Scheme.Modules.globalSectionsSmul_zero, Limits.zero_comp]
      rw [hsum0, Limits.comp_zero]
  -- Step 4: Stalk basis `b` of `E_x` in which the germ of `s` has coordinates `c`.
  let q₀ : Spec A := IsLocalRing.closedPoint A
  let isoQ₀ : (Spec A).presheaf.stalk q₀ ≅ A := stalkClosedPointIso A
  have hgerm_isoQ₀ : (Spec A).presheaf.germ ⊤ q₀ trivial ≫ isoQ₀.hom = (Scheme.ΓSpecIso A).hom :=
    germ_stalkClosedPointIso_hom A
  let f₀ : Spec A ⟶ X := X.fromSpecStalk x
  have hf₀q₀ : f₀ q₀ = x := Scheme.fromSpecStalk_closedPoint
  have hfrom_stalk :
      X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀) ≫
        f₀.stalkMap q₀ ≫ isoQ₀.hom = 𝟙 A := by
    apply X.presheaf.stalk_hom_ext
    intro V hxV
    rw [Category.comp_id, TopCat.Presheaf.germ_stalkSpecializes_assoc,
      Scheme.Hom.germ_stalkMap_assoc]
    have hV' : q₀ ∈ f₀ ⁻¹ᵁ V := by
      show f₀ q₀ ∈ V
      rwa [hf₀q₀]
    have happ : f₀.app V = X.presheaf.germ V x hxV ≫ (Scheme.ΓSpecIso A).inv ≫
        (Spec A).presheaf.map (homOfLE le_top : f₀ ⁻¹ᵁ V ⟶ ⊤).op :=
      Scheme.fromSpecStalk_app hxV
    rw [happ, Category.assoc, Category.assoc]
    change X.presheaf.germ V x hxV ≫ (Scheme.ΓSpecIso A).inv ≫
        (Spec A).presheaf.map (homOfLE le_top : f₀ ⁻¹ᵁ V ⟶ ⊤).op ≫
        (Spec A).presheaf.germ (f₀ ⁻¹ᵁ V) q₀ hV' ≫ isoQ₀.hom = _
    rw [TopCat.Presheaf.germ_res_assoc, hgerm_isoQ₀, Iso.inv_hom_id, Category.comp_id]
  have hbasis : ∃ b : Module.Basis (Fin r) (X.presheaf.stalk x) (E.presheaf.stalk x),
      ∀ j : Fin r,
        b.repr (E.presheaf.germ ⊤ x (by simp) ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) s)) j = c j := by
    letI := TauCeti.SheafOfModules.stalkAlgebra f₀.toRingCatSheafHom q₀
    let R0 : Type 0 := ↑(TopCat.Presheaf.stalk X.sheaf.obj (f₀.base q₀))
    let S0 : Type 0 := ↑(TopCat.Presheaf.stalk (Spec A).sheaf.obj q₀)
    let E' : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := E
    -- Linear equivalence between the stalk of `SheafOfModules.unit` at `q₀` and `(Spec A).presheaf.stalk q₀`.
    let U0 : SheafOfModules (Spec A).ringCatSheaf := SheafOfModules.unit (Spec A).ringCatSheaf
    let pbE : SheafOfModules (Spec A).ringCatSheaf := (SheafOfModules.pullback f₀.toRingCatSheafHom).obj E'
    let F0 : SheafOfModules (Spec A).ringCatSheaf := freeM (Spec A)
    let eHom : pbE ⟶ F0 := e.hom
    let eInv : F0 ⟶ pbE := e.inv
    let ιF (j : Fin r) : U0 ⟶ F0 := ιFreeM (Y := Spec A) j
    let πF (j : Fin r) : F0 ⟶ U0 := πFree (Y := Spec A) j
    let oneU0 : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) U0.val.presheaf q₀) :=
      TopCat.Presheaf.germ U0.val.presheaf ⊤ q₀ trivial (1 : Γ(Spec A, ⊤))
    let unitStalkToRing :
        ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) U0.val.presheaf q₀) →ₗ[(Spec A).presheaf.stalk q₀]
          (Spec A).presheaf.stalk q₀ :=
      U0.val.stalkLiftCommRing (S := (Spec A).presheaf) q₀
        (fun V hqV => ((Spec A).presheaf.germ V q₀ hqV).hom.toAddMonoidHom)
        (fun j hqV m => (Spec A).presheaf.germ_res_apply j q₀ hqV m)
        (fun V hqV r0 m0 => map_mul ((Spec A).presheaf.germ V q₀ hqV).hom r0 m0)
    have hunit_germ : ∀ (V : (Spec A).Opens) (hqV : q₀ ∈ V) (m : U0.val.obj (op V)),
        unitStalkToRing (TopCat.Presheaf.germ U0.val.presheaf V q₀ hqV m) =
          (Spec A).presheaf.germ V q₀ hqV m :=
      fun V hqV m => U0.val.stalkLiftCommRing_germ (S := (Spec A).presheaf) q₀ _ _ _ V hqV m
    have hunit_inv : ∀ (w : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) U0.val.presheaf q₀)),
        unitStalkToRing w • oneU0 = w := by
      intro w
      obtain ⟨V, hqV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq U0.val.presheaf w
      dsimp only [PresheafOfModules.presheaf_obj_coe] at m
      rw [hunit_germ V hqV m]
      have honeV : oneU0 = TopCat.Presheaf.germ U0.val.presheaf V q₀ hqV (1 : Γ(Spec A, V)) := by
        have h := TopCat.Presheaf.germ_res_apply U0.val.presheaf (homOfLE le_top : V ⟶ ⊤) q₀ hqV
          (1 : Γ(Spec A, ⊤))
        have h1 : (U0.val.presheaf.map (homOfLE le_top : V ⟶ ⊤).op) (1 : Γ(Spec A, ⊤)) =
            (1 : Γ(Spec A, V)) :=
          map_one ((Spec A).presheaf.map (homOfLE le_top : V ⟶ ⊤).op).hom
        rw [h1] at h
        exact h.symm
      rw [honeV, ← U0.val.germ_smul (R := (Spec A).presheaf) q₀ V hqV m (1 : Γ(Spec A, V))]
      let m' : Γ(Spec A, V) := m
      exact congrArg (TopCat.Presheaf.germ U0.val.presheaf V q₀ hqV) (mul_one m')
    -- Basic functoriality of `PresheafOfModules.stalkMapCommRing` on `Spec A`.
    have hsm_comp : ∀ {M N P : SheafOfModules (Spec A).ringCatSheaf} (g : M ⟶ N) (h : N ⟶ P)
        (v : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) M.val.presheaf q₀)),
        PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀ (g ≫ h).val v =
          PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀ h.val
            (PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀ g.val v) := by
      intro M N P g h v
      obtain ⟨V, hqV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf v
      dsimp only [PresheafOfModules.presheaf_obj_coe] at m
      exact (PresheafOfModules.stalkMapCommRing_germ (S := (Spec A).presheaf) q₀ (g ≫ h).val V hqV m).trans
        ((PresheafOfModules.stalkMapCommRing_germ (S := (Spec A).presheaf) q₀ h.val V hqV _).symm.trans
          (congrArg (PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀ h.val)
            (PresheafOfModules.stalkMapCommRing_germ (S := (Spec A).presheaf) q₀ g.val V hqV m).symm))
    have hsm_id : ∀ {M : SheafOfModules (Spec A).ringCatSheaf}
        (v : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) M.val.presheaf q₀)),
        PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀
          (SheafOfModules.Hom.val (𝟙 M)) v = v := by
      intro M v
      obtain ⟨V, hqV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf v
      dsimp only [PresheafOfModules.presheaf_obj_coe] at m
      exact PresheafOfModules.stalkMapCommRing_germ (S := (Spec A).presheaf) q₀
        (SheafOfModules.Hom.val (𝟙 M)) V hqV m
    have hsm_zero : ∀ {M N : SheafOfModules (Spec A).ringCatSheaf}
        (v : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) M.val.presheaf q₀)),
        PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀ (0 : M ⟶ N).val v = 0 := by
      intro M N v
      obtain ⟨V, hqV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf v
      dsimp only [PresheafOfModules.presheaf_obj_coe] at m
      exact (PresheafOfModules.stalkMapCommRing_germ (S := (Spec A).presheaf) q₀ (0 : M ⟶ N).val V hqV m).trans
        (map_zero (TopCat.Presheaf.germ N.val.presheaf V q₀ hqV).hom)
    have hsm_sum : ∀ {M N : SheafOfModules (Spec A).ringCatSheaf} (g : Fin r → (M ⟶ N))
        (v : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) M.val.presheaf q₀)),
        PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀ (∑ j, g j).val v =
          ∑ j, PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀ (g j).val v := by
      intro M N g v
      obtain ⟨V, hqV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf v
      dsimp only [PresheafOfModules.presheaf_obj_coe] at m
      refine (PresheafOfModules.stalkMapCommRing_germ (S := (Spec A).presheaf) q₀
        (∑ j, g j).val V hqV m).trans ?_
      have happ : ∀ S : Finset (Fin r),
          (∑ j ∈ S, g j).val.app (op V) m = ∑ j ∈ S, (g j).val.app (op V) m := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp; rfl
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact congrArg ((g a).val.app (op V) m + ·) ih
      rw [happ Finset.univ]
      exact (map_sum (TopCat.Presheaf.germ N.val.presheaf V q₀ hqV).hom _ _).trans
        (Finset.sum_congr rfl fun j _ =>
          (PresheafOfModules.stalkMapCommRing_germ (S := (Spec A).presheaf) q₀ (g j).val V hqV m).symm)
    have hring_eq : ∀ a : A,
        isoQ₀.hom
          (TauCeti.SheafOfModules.ringStalkMap f₀.toRingCatSheafHom q₀
            (X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀) a)) = a := by
      intro a
      obtain ⟨V, hxV, a0, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf a
      have hV' : f₀ q₀ ∈ V := by rwa [hf₀q₀]
      rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
      have hrm :
          TauCeti.SheafOfModules.ringStalkMap f₀.toRingCatSheafHom q₀
            (TopCat.Presheaf.germ X.sheaf.obj V (f₀.base q₀) hV' a0) =
          (Spec A).presheaf.germ (f₀ ⁻¹ᵁ V) q₀ hV' (f₀.app V a0) :=
        TauCeti.SheafOfModules.ringStalkMap_germ f₀.toRingCatSheafHom q₀ V hV' a0
      rw [show X.presheaf.germ V (f₀ q₀) hV' a0 =
          TopCat.Presheaf.germ X.sheaf.obj V (f₀.base q₀) hV' a0 from rfl, hrm]
      have h1 :
          isoQ₀.hom
            ((Spec A).presheaf.germ (f₀ ⁻¹ᵁ V) q₀ hV' (f₀.app V a0)) =
          (X.presheaf.germ V x hxV ≫
            X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀) ≫
            f₀.stalkMap q₀ ≫ isoQ₀.hom) a0 := by
        rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap_assoc]
        rfl
      rw [h1, hfrom_stalk, Category.comp_id]
    have hring_eq' : ∀ a : X.presheaf.stalk (f₀ q₀),
        isoQ₀.hom (TauCeti.SheafOfModules.ringStalkMap f₀.toRingCatSheafHom q₀ a) =
          X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀.symm) a := by
      intro a
      have h1 :
          X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀)
            (X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀.symm) a) = a := by
        have hcomp :
            X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀.symm) ≫
              X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀) = 𝟙 _ := by
          rw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl]
        exact ConcreteCategory.congr_hom hcomp a
      have h := hring_eq (X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀.symm) a)
      rwa [h1] at h
    have hstalk_smul : ∀ (a : A) (m : E.presheaf.stalk x),
        E.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀) (a • m) =
          X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀) a •
            E.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀) m := by
      intro a m
      obtain ⟨V, hxV, a0, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf a
      obtain ⟨W, hxW, m0, rfl⟩ := TopCat.Presheaf.exists_germ_eq E.presheaf m
      let U1 : X.Opens := V ⊓ W
      have hx1 : x ∈ U1 := ⟨hxV, hxW⟩
      have ha' : X.presheaf.germ V x hxV a0 =
          X.presheaf.germ U1 x hx1 (X.presheaf.map (homOfLE inf_le_left).op a0) :=
        (X.presheaf.germ_res_apply (homOfLE inf_le_left) x hx1 a0).symm
      have hm' : E.presheaf.germ W x hxW m0 =
          E.presheaf.germ U1 x hx1 (E.presheaf.map (homOfLE inf_le_right).op m0) :=
        (E.presheaf.germ_res_apply (homOfLE inf_le_right) x hx1 m0).symm
      rw [ha', hm', ← AlgebraicGeometry.Scheme.Modules.germ_smul, TopCat.Presheaf.germ_stalkSpecializes_apply,
        TopCat.Presheaf.germ_stalkSpecializes_apply, TopCat.Presheaf.germ_stalkSpecializes_apply,
        AlgebraicGeometry.Scheme.Modules.germ_smul]
    have hstalk_smul' : ∀ (a : X.presheaf.stalk (f₀ q₀)) (m : E.presheaf.stalk (f₀ q₀)),
        E.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀.symm) (a • m) =
          X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀.symm) a •
            E.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀.symm) m := by
      intro a m
      obtain ⟨V, hxV, a0, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf a
      obtain ⟨W, hxW, m0, rfl⟩ := TopCat.Presheaf.exists_germ_eq E.presheaf m
      let U1 : X.Opens := V ⊓ W
      have hx1 : f₀ q₀ ∈ U1 := ⟨hxV, hxW⟩
      have ha' : X.presheaf.germ V (f₀ q₀) hxV a0 =
          X.presheaf.germ U1 (f₀ q₀) hx1 (X.presheaf.map (homOfLE inf_le_left).op a0) :=
        (X.presheaf.germ_res_apply (homOfLE inf_le_left) (f₀ q₀) hx1 a0).symm
      have hm' : E.presheaf.germ W (f₀ q₀) hxW m0 =
          E.presheaf.germ U1 (f₀ q₀) hx1 (E.presheaf.map (homOfLE inf_le_right).op m0) :=
        (E.presheaf.germ_res_apply (homOfLE inf_le_right) (f₀ q₀) hx1 m0).symm
      rw [ha', hm', ← AlgebraicGeometry.Scheme.Modules.germ_smul, TopCat.Presheaf.germ_stalkSpecializes_apply,
        TopCat.Presheaf.germ_stalkSpecializes_apply, TopCat.Presheaf.germ_stalkSpecializes_apply,
        AlgebraicGeometry.Scheme.Modules.germ_smul]
    let sp (m : E.presheaf.stalk x) :
        ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) E'.val.presheaf (f₀.base q₀)) :=
      E.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀) m
    let pEquiv := TauCeti.SheafOfModules.pullbackStalkEquiv f₀.toRingCatSheafHom E' q₀
    let toF : E.presheaf.stalk x → (Fin r → A) := fun m j =>
      isoQ₀.hom
        (unitStalkToRing
          (PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀
            (eHom ≫ πF j).val (pEquiv (1 ⊗ₜ sp m))))
    let fromTensor :
        (S0 ⊗[R0] ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) E'.val.presheaf (f₀.base q₀))) →ₗ[R0]
          ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) E'.val.presheaf (f₀.base q₀)) :=
      TensorProduct.lift
        { toFun := fun (r0 : S0) =>
            { toFun := fun m' =>
                (X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀) (isoQ₀.hom r0) : R0) • m'
              map_add' := fun m1 m2 => smul_add _ m1 m2
              map_smul' := fun (a : R0) m' => by
                dsimp
                rw [← mul_smul, mul_comm, mul_smul] }
          map_add' := fun r1 r2 => by
            ext m'
            dsimp
            rw [map_add, map_add, add_smul]
          map_smul' := fun (a : R0) r0 => by
            ext m'
            dsimp
            let r' : R0 := X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀) (isoQ₀.hom r0)
            have halg :
                isoQ₀.hom (algebraMap R0 S0 a) =
                  X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀.symm) a :=
              hring_eq' a
            have h1 :
                (X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀) (isoQ₀.hom (a • r0)) : R0) =
                  a * r' := by
              rw [Algebra.smul_def, map_mul, map_mul, halg]
              congr 1
              have hcomp :
                  X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀.symm) ≫
                    X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀) = 𝟙 _ := by
                rw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl]
              exact ConcreteCategory.congr_hom hcomp a
            exact (congrArg (· • m') h1).trans (mul_smul a r' m') }
    let invF : (Fin r → A) → E.presheaf.stalk x := fun v =>
      E.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀.symm)
        (fromTensor (pEquiv.symm
          (∑ j : Fin r, isoQ₀.inv (v j) •
            PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀
              (ιF j ≫ eInv).val oneU0)))
    have hleft : Function.LeftInverse invF toF := by
      intro m
      dsimp only [invF, toF]
      set m' : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) E'.val.presheaf (f₀.base q₀)) :=
        sp m
      set w : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) pbE.val.presheaf q₀) :=
        pEquiv (1 ⊗ₜ m')
      have hsum_w :
          (∑ j : Fin r,
            isoQ₀.inv
              (isoQ₀.hom
                (unitStalkToRing
                  (PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀
                    (eHom ≫ πF j).val w))) •
              PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀
                (ιF j ≫ eInv).val oneU0) = w := by
        have hterm : ∀ j : Fin r,
            isoQ₀.inv
              (isoQ₀.hom
                (unitStalkToRing
                  (PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀
                    (eHom ≫ πF j).val w))) •
              PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀
                (ιF j ≫ eInv).val oneU0 =
            PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀
              (eHom ≫ (πF j ≫ ιF j) ≫ eInv).val w := by
          intro j
          have hinv_hom :
              isoQ₀.inv
                (isoQ₀.hom
                  (unitStalkToRing
                    (PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀
                      (eHom ≫ πF j).val w))) =
                unitStalkToRing
                  (PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀
                    (eHom ≫ πF j).val w) :=
            ConcreteCategory.congr_hom isoQ₀.hom_inv_id _
          rw [hinv_hom, ← map_smul, hunit_inv]
          have hcomp_eq : (eHom ≫ πF j) ≫ (ιF j ≫ eInv) = eHom ≫ (πF j ≫ ιF j) ≫ eInv := by
            simp [Category.assoc]
          rw [← hcomp_eq]
          exact (hsm_comp (M := pbE) (N := U0) (P := pbE) (eHom ≫ πF j) (ιF j ≫ eInv) w).symm
        calc
          _ = ∑ j : Fin r,
                PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀
                  (eHom ≫ (πF j ≫ ιF j) ≫ eInv).val w :=
            Finset.sum_congr rfl fun j _ => hterm j
          _ = PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀
                (∑ j : Fin r, eHom ≫ (πF j ≫ ιF j) ≫ eInv).val w :=
            (hsm_sum (M := pbE) (N := pbE) (fun j => eHom ≫ (πF j ≫ ιF j) ≫ eInv) w).symm
          _ = PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀
                (eHom ≫ (∑ j : Fin r, πF j ≫ ιF j) ≫ eInv).val w := by
            have hsum_eq :
                (∑ j : Fin r, eHom ≫ (πF j ≫ ιF j) ≫ eInv) =
                  eHom ≫ (∑ j : Fin r, πF j ≫ ιF j) ≫ eInv := by
              rw [Preadditive.sum_comp, Preadditive.comp_sum]
            rw [hsum_eq]
          _ = w := by
            have hsumF : ∑ j : Fin r, πF j ≫ ιF j = 𝟙 F0 := hsum_id (Y := Spec A)
            have heid : eHom ≫ eInv = 𝟙 pbE := e.hom_inv_id
            rw [hsumF, Category.id_comp, heid]
            exact hsm_id (M := pbE) w
      rw [hsum_w]
      dsimp only [w]
      rw [LinearEquiv.symm_apply_apply]
      have hft : fromTensor (1 ⊗ₜ m') = m' := by
        change (X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀) (isoQ₀.hom 1) : R0) • m' = m'
        rw [map_one, map_one, one_smul]
      erw [hft]
      have hcomp :
          E.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀) ≫
            E.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀.symm) = 𝟙 _ := by
        rw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl]
      exact ConcreteCategory.congr_hom hcomp m
    have hright : Function.RightInverse invF toF := by
      intro v
      funext k
      dsimp only [toF, invF]
      set u0 : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) pbE.val.presheaf q₀) :=
        ∑ j : Fin r, isoQ₀.inv (v j) •
          PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀ (ιF j ≫ eInv).val oneU0
      have hspec_cancel : ∀ m1 : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) E'.val.presheaf (f₀.base q₀)),
          sp (E.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀.symm) m1) = m1 := by
        intro m1
        have hcomp :
            E.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀.symm) ≫
              E.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀) = 𝟙 _ := by
          rw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl]
        exact ConcreteCategory.congr_hom hcomp m1
      have hback :
          pEquiv (1 ⊗ₜ sp (E.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀.symm)
            (fromTensor (pEquiv.symm u0)))) = u0 := by
        rw [hspec_cancel]
        suffices hgen : ∀ z0 : S0 ⊗[R0] ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) E'.val.presheaf (f₀.base q₀)),
            (1 : S0) ⊗ₜ[R0] fromTensor z0 = z0 by
          erw [hgen (pEquiv.symm u0)]; rw [LinearEquiv.apply_symm_apply]
        intro z0
        induction z0 using TensorProduct.inductionOn with
        | tmul r0 m' =>
          let r' : R0 := X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀) (isoQ₀.hom r0)
          change (1 : S0) ⊗ₜ[R0] (r' • m') = r0 ⊗ₜ[R0] m'
          rw [← TensorProduct.smul_tmul r' (1 : S0) m', Algebra.smul_def, mul_one]
          congr 1
          change TauCeti.SheafOfModules.ringStalkMap f₀.toRingCatSheafHom q₀
            (X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀) (isoQ₀.hom r0)) = r0
          apply isoQ₀.commRingCatIsoToRingEquiv.injective
          exact hring_eq (isoQ₀.hom r0)
        | add z1 z2 h1 h2 =>
          rw [map_add, TensorProduct.tmul_add, h1, h2]
      rw [hback]
      dsimp only [u0]
      rw [map_sum, map_sum]
      have hterm : ∀ j : Fin r,
          unitStalkToRing
            (PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀
              (eHom ≫ πF k).val
              (isoQ₀.inv (v j) •
                PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀
                  (ιF j ≫ eInv).val oneU0)) =
            if j = k then isoQ₀.inv (v j) else 0 := by
        intro j
        rw [map_smul, map_smul, ← hsm_comp (M := U0) (N := pbE) (P := U0)
          (ιF j ≫ eInv) (eHom ≫ πF k)]
        have hcomp_eq : (ιF j ≫ eInv) ≫ (eHom ≫ πF k) = if j = k then 𝟙 U0 else 0 := by
          have heid : eInv ≫ eHom = 𝟙 F0 := e.inv_hom_id
          have hjk : ιF j ≫ πF k = if j = k then 𝟙 U0 else 0 := hιπ (Y := Spec A) j k
          rw [Category.assoc, ← Category.assoc eInv, heid, Category.id_comp, hjk]
        rw [hcomp_eq]
        split_ifs
        · rw [hsm_id (M := U0)]
          have h1 : unitStalkToRing oneU0 = 1 :=
            (hunit_germ ⊤ trivial (1 : Γ(Spec A, ⊤))).trans (map_one _)
          rw [h1, smul_eq_mul, mul_one]
        · rw [hsm_zero (M := U0) (N := U0), map_zero, smul_zero]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact ConcreteCategory.congr_hom isoQ₀.inv_hom_id (v k)
    let reprEquiv : E.presheaf.stalk x ≃ₗ[A] (Fin r → A) :=
      { toFun := toF
        invFun := invF
        left_inv := hleft
        right_inv := hright
        map_add' := fun m1 m2 => by
          funext j
          dsimp only [toF]
          have hadd : sp (m1 + m2) = sp m1 + sp m2 := map_add _ m1 m2
          rw [hadd, TensorProduct.tmul_add, map_add, map_add, map_add, map_add]
          rfl
        map_smul' := fun a m => by
          funext j
          dsimp only [toF]
          let a1 : R0 := X.presheaf.stalkSpecializes (specializes_of_eq hf₀q₀) a
          have hsm : sp (a • m) = a1 • sp m := hstalk_smul a m
          rw [hsm]
          let r1 : S0 := TauCeti.SheafOfModules.ringStalkMap f₀.toRingCatSheafHom q₀ a1
          have htm :
              (1 : S0) ⊗ₜ[R0] (a1 • sp m) = r1 • ((1 : S0) ⊗ₜ[R0] sp m) := by
            rw [← TensorProduct.smul_tmul a1 (1 : S0) (sp m), TensorProduct.smul_tmul',
              Algebra.smul_def, smul_eq_mul, mul_one, mul_one]
            rfl
          erw [htm, pEquiv.map_smul]
          let r1' : (Spec A).presheaf.stalk q₀ := r1
          change isoQ₀.hom (unitStalkToRing
            (PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀ (eHom ≫ πF j).val
              (r1' • _))) = a * isoQ₀.hom (unitStalkToRing _)
          rw [map_smul, map_smul, smul_eq_mul, map_mul]
          exact congrArg (· * _) (hring_eq a) }
    refine ⟨Module.Basis.ofEquivFun reprEquiv, fun j => ?_⟩
    rw [Module.Basis.ofEquivFun_repr_apply]
    dsimp only [reprEquiv, toF, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    let UX : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) :=
      SheafOfModules.unit X.ringCatSheaf
    let pbUX : SheafOfModules (Spec A).ringCatSheaf :=
      (SheafOfModules.pullback f₀.toRingCatSheafHom).obj UX
    let uInvF : U0 ⟶ pbUX := (Scheme.Modules.pullbackObjUnitIso f₀).inv
    let pbS : pbUX ⟶ pbE := (SheafOfModules.pullback f₀.toRingCatSheafHom).map (s : UX ⟶ E')
    have hgerm_s :
        sp (E.presheaf.germ ⊤ x (by simp) ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) s)) =
          PresheafOfModules.stalkMapCommRing (S := X.presheaf) (f₀.base q₀) s.val
            (TopCat.Presheaf.germ UX.val.presheaf ⊤ (f₀.base q₀) (TopologicalSpace.Opens.mem_top _) (1 : Γ(X, ⊤))) := by
      have h1 :
          sp (E.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) s)) =
          TopCat.Presheaf.germ E'.val.presheaf ⊤ (f₀.base q₀) (TopologicalSpace.Opens.mem_top _)
            ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) s) :=
        TopCat.Presheaf.germ_stalkSpecializes_apply E.presheaf (TopologicalSpace.Opens.mem_top x)
          (specializes_of_eq hf₀q₀) ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) s)
      have h2 := PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) (f₀.base q₀)
        s.val ⊤ (TopologicalSpace.Opens.mem_top _) (1 : Γ(X, ⊤))
      rw [h1, Scheme.Modules.unitHomEquivTop_apply]
      exact h2.symm
    rw [hgerm_s]
    have hnat := TauCeti.SheafOfModules.pullbackStalkEquiv_naturality_apply
      f₀.toRingCatSheafHom UX q₀ (s : UX ⟶ E') 1
      (TopCat.Presheaf.germ UX.val.presheaf ⊤ (f₀.base q₀) (TopologicalSpace.Opens.mem_top _) (1 : Γ(X, ⊤)))
    have htmul := TauCeti.SheafOfModules.pullbackStalkEquiv_tmul_germ
      f₀.toRingCatSheafHom UX q₀ 1 ⊤ (TopologicalSpace.Opens.mem_top _) (1 : Γ(X, ⊤))
    have hunit_one :
        TopCat.Presheaf.germ pbUX.val.presheaf
          ((TopologicalSpace.Opens.map f₀.base).obj ⊤) q₀ (TopologicalSpace.Opens.mem_top _)
          (TauCeti.SheafOfModules.pullbackUnitApp f₀.toRingCatSheafHom UX ⊤ (1 : Γ(X, ⊤))) =
          PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀ uInvF.val oneU0 := by
      have h0 := PresheafOfModules.stalkMapCommRing_germ (S := (Spec A).presheaf) q₀
        uInvF.val ⊤ (TopologicalSpace.Opens.mem_top q₀) (1 : Γ(Spec A, ⊤))
      have h1' :
          uInvF.val.app (op ⊤) (1 : Γ(Spec A, ⊤)) =
            TauCeti.SheafOfModules.pullbackUnitApp f₀.toRingCatSheafHom UX ⊤ (1 : Γ(X, ⊤)) :=
        (Scheme.Hom.pullbackObjUnitIso_inv_app_one (g := f₀)).trans
          (Scheme.Hom.pullbackSections_apply f₀ (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤)))
      refine (congrArg (TopCat.Presheaf.germ pbUX.val.presheaf ⊤ q₀ (TopologicalSpace.Opens.mem_top q₀)) h1'.symm).trans ?_
      exact h0.symm
    have hstep_nat :
        pEquiv (1 ⊗ₜ PresheafOfModules.stalkMapCommRing (S := X.presheaf) (f₀.base q₀) s.val
          (TopCat.Presheaf.germ UX.val.presheaf ⊤ (f₀.base q₀) (TopologicalSpace.Opens.mem_top _) (1 : Γ(X, ⊤)))) =
        PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀ pbS.val
          (PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀ uInvF.val oneU0) := by
      refine hnat.trans ?_
      refine congrArg (PresheafOfModules.stalkMapCommRing (S := (Spec A).presheaf) q₀ pbS.val) ?_
      exact htmul.trans ((one_smul _ _).trans hunit_one)
    rw [hstep_nat]
    rw [← hsm_comp (M := U0) (N := pbUX) (P := pbE) uInvF pbS]
    rw [← hsm_comp (M := U0) (N := pbE) (P := U0) (uInvF ≫ pbS) (eHom ≫ πF j)]
    have ht_eq : (uInvF ≫ pbS) ≫ (eHom ≫ πF j) = (t ≫ πFree j : U0 ⟶ U0) := by
      change ((Scheme.Modules.pullbackObjUnitIso f₀).inv ≫
        (Scheme.Modules.pullback f₀).map sM) ≫ (e.hom ≫ πFree j) = t ≫ πFree j
      simp [t, f₀, Category.assoc]
    rw [ht_eq]
    have hfin := PresheafOfModules.stalkMapCommRing_germ (S := (Spec A).presheaf) q₀
      (t ≫ πFree j : U0 ⟶ U0).val ⊤ (TopologicalSpace.Opens.mem_top q₀) (1 : Γ(Spec A, ⊤))
    refine (congrArg (fun v => isoQ₀.hom (unitStalkToRing v)) hfin).trans ?_
    refine (congrArg isoQ₀.hom (hunit_germ ⊤ (TopologicalSpace.Opens.mem_top q₀) _)).trans ?_
    have happ_top :
        ((t ≫ πFree j : U0 ⟶ U0).val.app (op ⊤) (1 : Γ(Spec A, ⊤)) : Γ(Spec A, ⊤)) =
          (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (𝟙_ (Spec A).Modules)) (t ≫ πFree j) :=
      (Scheme.Modules.unitHomEquivTop_apply (𝟙_ (Spec A).Modules) (t ≫ πFree j)).symm
    rw [happ_top]
    exact ConcreteCategory.congr_hom hgerm_isoQ₀ _
  -- Step 5: Deduce `z : Z` over `x` and `A ⧸ ofList (List.ofFn c) ≃+* Z.presheaf.stalk z`.
  obtain ⟨b, hb⟩ := hbasis
  let J : Ideal A := ofList (List.ofFn c)
  have hJ_le : J ≤ IsLocalRing.maximalIdeal A := by
    rw [Ideal.span_le]
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    change c j ∈ IsLocalRing.maximalIdeal A
    rw [← IsLocalRing.residue_eq_zero_iff, ← hb j]
    exact hx b j
  haveI : IsLocalRing (A ⧸ J) := IsLocalRing.isLocalRing_quotient_of_le_maximalIdeal hJ_le
  let qJ : A ⟶ CommRingCat.of (A ⧸ J) := CommRingCat.ofHom (Ideal.Quotient.mk J)
  have hqJ_zero : ∀ j : Fin r, qJ (c j) = 0 := by
    intro j
    change Ideal.Quotient.mk J (c j) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (List.mem_ofFn.mpr ⟨j, rfl⟩)
  obtain ⟨u, hu⟩ := (hzero (Spec (CommRingCat.of (A ⧸ J)))
    (Spec.map qJ ≫ X.fromSpecStalk x)).mpr ((hpull_zero qJ).mpr hqJ_zero)
  let p₀ : Spec (CommRingCat.of (A ⧸ J)) := IsLocalRing.closedPoint (A ⧸ J)
  let isoP₀ : (Spec (CommRingCat.of (A ⧸ J))).presheaf.stalk p₀ ≅ CommRingCat.of (A ⧸ J) :=
    stalkClosedPointIso (CommRingCat.of (A ⧸ J))
  have hgerm_isoP₀ :
      (Spec (CommRingCat.of (A ⧸ J))).presheaf.germ ⊤ p₀ trivial ≫ isoP₀.hom =
        (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ J))).hom :=
    germ_stalkClosedPointIso_hom (CommRingCat.of (A ⧸ J))
  have hp₀_map : (Spec.map qJ).base p₀ = q₀ := by
    apply PrimeSpectrum.ext
    change Ideal.comap (Ideal.Quotient.mk J) (IsLocalRing.maximalIdeal (A ⧸ J)) =
      IsLocalRing.maximalIdeal A
    rw [IsLocalRing.maximalIdeal_quotient_eq_map (R := A) J,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    have hker : Ideal.comap (Ideal.Quotient.mk J) ⊥ = J := by
      rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    rw [hker]
    exact sup_eq_left.mpr hJ_le
  let z : Z := u.base p₀
  have hxz : i.base z = x := by
    have h1 : i.base z = (Spec.map qJ ≫ X.fromSpecStalk x).base p₀ :=
      congrArg (fun g => g.base p₀) hu
    exact h1.trans (by
      change (X.fromSpecStalk x).base ((Spec.map qJ).base p₀) = x
      rw [hp₀_map]
      exact Scheme.fromSpecStalk_closedPoint)
  let ψ : A ⟶ Z.presheaf.stalk z :=
    X.presheaf.stalkSpecializes (specializes_of_eq hxz) ≫ i.stalkMap z
  have hψ_surj : Function.Surjective ψ.hom :=
    (i.stalkMap_surjective z).comp
      (X.presheaf.stalkCongr (Inseparable.of_eq hxz.symm)).commRingCatIsoToRingEquiv.surjective
  have hker_eq : RingHom.ker ψ.hom = J := by
    apply le_antisymm
    · -- `RingHom.ker ψ.hom ≤ J` via the stalk map of `u ≫ i = Spec.map qJ ≫ X.fromSpecStalk x` at `p₀`.
      have hfactor :
          ψ ≫ u.stalkMap p₀ ≫ isoP₀.hom = qJ := by
        apply X.presheaf.stalk_hom_ext
        intro V hxV
        have hV1 : i.base z ∈ V := by rwa [hxz]
        have hV2 : p₀ ∈ (u ≫ i) ⁻¹ᵁ V := hV1
        have hV3 : p₀ ∈ (Spec.map qJ ≫ X.fromSpecStalk x) ⁻¹ᵁ V := by rwa [← hu]
        have hV3' : p₀ ∈ (Spec.map qJ) ⁻¹ᵁ (X.fromSpecStalk x) ⁻¹ᵁ V := hV3
        have hcongr : ∀ {g₁ g₂ : Spec (CommRingCat.of (A ⧸ J)) ⟶ X} (hg : g₁ = g₂)
            (h₁ : p₀ ∈ g₁ ⁻¹ᵁ V) (h₂ : p₀ ∈ g₂ ⁻¹ᵁ V),
            g₁.app V ≫ (Spec (CommRingCat.of (A ⧸ J))).presheaf.germ (g₁ ⁻¹ᵁ V) p₀ h₁ =
              g₂.app V ≫ (Spec (CommRingCat.of (A ⧸ J))).presheaf.germ (g₂ ⁻¹ᵁ V) p₀ h₂ := by
          rintro g _ rfl _ _
          rfl
        have hstep1 :
            X.presheaf.germ V x hxV ≫ ψ ≫ u.stalkMap p₀ =
              (u ≫ i).app V ≫ (Spec (CommRingCat.of (A ⧸ J))).presheaf.germ ((u ≫ i) ⁻¹ᵁ V) p₀ hV2 := by
          dsimp only [ψ]
          rw [Category.assoc, TopCat.Presheaf.germ_stalkSpecializes_assoc,
            ← Scheme.Hom.stalkMap_comp u i p₀]
          exact Scheme.Hom.germ_stalkMap (u ≫ i) V p₀ hV2
        have hstep2 :
            (Spec.map qJ ≫ X.fromSpecStalk x).app V ≫
                (Spec (CommRingCat.of (A ⧸ J))).presheaf.germ
                  ((Spec.map qJ ≫ X.fromSpecStalk x) ⁻¹ᵁ V) p₀ hV3 =
              (X.fromSpecStalk x).app V ≫
                (Spec.map qJ).app ((X.fromSpecStalk x) ⁻¹ᵁ V) ≫
                (Spec (CommRingCat.of (A ⧸ J))).presheaf.germ
                  ((Spec.map qJ) ⁻¹ᵁ (X.fromSpecStalk x) ⁻¹ᵁ V) p₀ hV3' := by
          rw [Scheme.Hom.comp_app]
          exact Category.assoc _ _ _
        calc
          X.presheaf.germ V x hxV ≫
              ψ ≫ u.stalkMap p₀ ≫ isoP₀.hom
            = (X.presheaf.germ V x hxV ≫ ψ ≫ u.stalkMap p₀) ≫ isoP₀.hom := by
              simp [Category.assoc]
          _ = ((u ≫ i).app V ≫
                (Spec (CommRingCat.of (A ⧸ J))).presheaf.germ ((u ≫ i) ⁻¹ᵁ V) p₀ hV2) ≫
                isoP₀.hom := by
              rw [hstep1]
          _ = ((Spec.map qJ ≫ X.fromSpecStalk x).app V ≫
                (Spec (CommRingCat.of (A ⧸ J))).presheaf.germ
                  ((Spec.map qJ ≫ X.fromSpecStalk x) ⁻¹ᵁ V) p₀ hV3) ≫
                isoP₀.hom := by
              rw [hcongr hu hV2 hV3]
          _ = (X.fromSpecStalk x).app V ≫
                (Spec.map qJ).app ((X.fromSpecStalk x) ⁻¹ᵁ V) ≫
                (Spec (CommRingCat.of (A ⧸ J))).presheaf.germ
                  ((Spec.map qJ) ⁻¹ᵁ (X.fromSpecStalk x) ⁻¹ᵁ V) p₀ hV3' ≫
                isoP₀.hom := by
              rw [hstep2, Category.assoc, Category.assoc]
          _ = X.presheaf.germ V x hxV ≫ (Scheme.ΓSpecIso A).inv ≫
                (Spec.map qJ).appTop ≫
                (Spec (CommRingCat.of (A ⧸ J))).presheaf.germ ⊤ p₀ trivial ≫
                  isoP₀.hom := by
              rw [Scheme.fromSpecStalk_app hxV, Category.assoc, Category.assoc]
              congr 2
              have hnat :
                  (Spec A).presheaf.map (homOfLE le_top : (X.fromSpecStalk x) ⁻¹ᵁ V ⟶ ⊤).op ≫
                    (Spec.map qJ).app ((X.fromSpecStalk x) ⁻¹ᵁ V) =
                  (Spec.map qJ).appTop ≫
                    (Spec (CommRingCat.of (A ⧸ J))).presheaf.map
                      (homOfLE le_top : (Spec.map qJ) ⁻¹ᵁ (X.fromSpecStalk x) ⁻¹ᵁ V ⟶ ⊤).op :=
                ((Spec.map qJ).naturality (homOfLE le_top : (X.fromSpecStalk x) ⁻¹ᵁ V ⟶ ⊤).op).symm
              rw [← Category.assoc, ← Category.assoc, hnat, Category.assoc, Category.assoc,
                TopCat.Presheaf.germ_res_assoc]
          _ = X.presheaf.germ V x hxV ≫ qJ := by
              rw [hgerm_isoP₀, ← Scheme.ΓSpecIso_inv_naturality_assoc,
                Iso.inv_hom_id, Category.comp_id]
      intro a ha
      have h0 : qJ a = 0 := by
        rw [← hfactor]
        change isoP₀.hom ((u.stalkMap p₀) (ψ a)) = 0
        rw [show ψ a = 0 from ha, map_zero, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem).mp h0
    · -- `J ≤ RingHom.ker ψ.hom` from `Z.fromSpecStalk z ≫ i = Spec.map ψ ≫ X.fromSpecStalk x`.
      rw [Ideal.span_le]
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      have hspec : Z.fromSpecStalk z ≫ i = Spec.map ψ ≫ X.fromSpecStalk x := by
        dsimp [ψ]
        rw [Spec.map_comp, Category.assoc,
          Scheme.SpecMap_stalkSpecializes_fromSpecStalk (specializes_of_eq hxz),
          Scheme.SpecMap_stalkMap_fromSpecStalk i (x := z)]
      have hpull0 : (Scheme.Modules.pullback (Spec.map ψ ≫ X.fromSpecStalk x)).map sM = 0 :=
        (hzero (Spec (Z.presheaf.stalk z)) (Spec.map ψ ≫ X.fromSpecStalk x)).mp
          ⟨Z.fromSpecStalk z, hspec⟩
      exact (hpull_zero ψ).mp hpull0 j
  refine ⟨b, z, hxz, ⟨?_⟩⟩
  have hlist : (fun j : Fin r =>
      b.repr (E.presheaf.germ ⊤ x (by simp)
        ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) s)) j) = c := funext hb
  rw [hlist]
  exact (Ideal.quotEquivOfEq hker_eq.symm).trans
    (RingHom.quotientKerEquivOfSurjective hψ_surj)
