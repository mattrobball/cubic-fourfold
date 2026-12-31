module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulAugmentationChainMap

import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Localization.Basic
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulAugmentationChainMap.api
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulDegreeZeroAugmentation.api
import StacksFrontier.CategoryTheory.Abelian.Projective.ExtMapExactFunctor
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv

public section

open CategoryTheory

namespace HodgeAtoms

universe u

/-- Mapping the top Koszul cocycle class for `f` on `A ⧸ I` by the localization functor
`ModuleCat.localizedModuleFunctor S` agrees, under pullback along `eB.symm : Bg ≃ₗ[Bg] PgB`,
with the top Koszul cocycle class for `fg` on `Bg = Ag ⧸ Ig`. -/
@[blueprint "weakly_regular_top_ext_koszul_loc"]
theorem weaklyRegularTopExtKoszulLoc
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A) (S : Submonoid A)
    (L : Type u) [AddCommGroup L] [Module A L] :
    let I : Ideal A := Ideal.ofList (List.ofFn f)
    let B := A ⧸ I
    let Ag := Localization S
    let fg : Fin c → Ag := fun i => algebraMap A Ag (f i)
    let Ig : Ideal Ag := Ideal.ofList (List.ofFn fg)
    let Bg := Ag ⧸ Ig
    let F := ModuleCat.localizedModuleFunctor.{u} S
    let Lg := Shrink.{u} (LocalizedModule S L)
    let PgB := Shrink.{u} (LocalizedModule S B)
    let φ : Module.Dual A (Fin c → A) := dotProductEquiv A (Fin c) f
    let φg : Module.Dual Ag (Fin c → Ag) := dotProductEquiv Ag (Fin c) fg
    let Z := ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range φ)))
    let Zg := ModuleCat.of Ag (ULift.{u} (Ag ⧸ Ideal.span (Set.range φg)))
    let topS : Set.powersetCard (Fin c) c :=
      ⟨Finset.univ, by
        rw [Set.powersetCard.mem_iff]
        simp [Finset.card_univ, Fintype.card_fin]⟩
    ∀ (eIJ : (A ⧸ Ideal.span (Set.range φ)) ≃ₗ[A] B)
      (res : ProjectiveResolution Z) (isoK : res.complex ≅ TauCeti.koszulComplex φ)
      (_heIJ : ∀ a, eIJ (Ideal.Quotient.mk (Ideal.span (Set.range φ)) a) = Ideal.Quotient.mk I a)
      (_hres : res.π = isoK.hom ≫ koszulAugmentationChainMap A (Fin c → A) φ)
      (eIJg : (Ag ⧸ Ideal.span (Set.range φg)) ≃ₗ[Ag] Bg)
      (resg : ProjectiveResolution Zg) (isoKg : resg.complex ≅ TauCeti.koszulComplex φg)
      (_heIJg : ∀ a, eIJg (Ideal.Quotient.mk (Ideal.span (Set.range φg)) a) = Ideal.Quotient.mk Ig a)
      (_hresg : resg.π = isoKg.hom ≫ koszulAugmentationChainMap Ag (Fin c → Ag) φg)
      (hPB : Module.IsTorsionBySet Ag PgB Ig)
      (eB : letI : Module Bg PgB := Module.IsTorsionBySet.module hPB; PgB ≃ₗ[Bg] Bg)
      (_heB : ∀ a, eB ((Shrink.linearEquiv Ag (LocalizedModule S B)).symm
          (LocalizedModule.mk (Ideal.Quotient.mk I a) (1 : S))) =
        Ideal.Quotient.mk Ig (algebraMap A Ag a))
      (l : L)
      (hf0 : res.complex.d (c + 1) c ≫
        (isoK.hom.f c ≫ ModuleCat.ofHom
          (LinearMap.smulRight
            (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0)
      (hf0g : resg.complex.d (c + 1) c ≫
        (isoKg.hom.f c ≫ ModuleCat.ofHom
          (LinearMap.smulRight
            (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS)
            ((Shrink.linearEquiv Ag (LocalizedModule S L)).symm
              (LocalizedModule.mk l (1 : S))))) = 0),
      letI : Module Bg PgB := Module.IsTorsionBySet.module hPB
      let eBsymmA : Bg →ₗ[Ag] PgB :=
        { toFun := eB.symm
          map_add' := eB.symm.map_add
          map_smul' := fun r x => eB.symm.map_smul (Ideal.Quotient.mk Ig r) x }
      Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom eBsymmA))
        Ag (ModuleCat.of Ag Lg) (zero_add c)
        (Abelian.Ext.mapExactFunctor F
          (Abelian.Ext.precompOfLinear
            (Abelian.Ext.mk₀ (ModuleCat.ofHom
              ((ULift.moduleEquiv (R := A)
                  (M := A ⧸ Ideal.span (Set.range φ))).symm.toLinearMap.comp
                eIJ.symm.toLinearMap)))
            A (ModuleCat.of A L) (zero_add c)
            (res.extMk
              (isoK.hom.f c ≫ ModuleCat.ofHom
                (LinearMap.smulRight
                  (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l))
              (c + 1) rfl hf0))) =
        Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom
            ((ULift.moduleEquiv (R := Ag)
                (M := Ag ⧸ Ideal.span (Set.range φg))).symm.toLinearMap.comp
              eIJg.symm.toLinearMap)))
          Ag (ModuleCat.of Ag Lg) (zero_add c)
          (resg.extMk
            (isoKg.hom.f c ≫ ModuleCat.ofHom
              (LinearMap.smulRight
                (exteriorPower.ιMultiDual Ag c (Pi.basisFun Ag (Fin c)) topS)
                ((Shrink.linearEquiv Ag (LocalizedModule S L)).symm
                  (LocalizedModule.mk l (1 : S)))))
            (c + 1) rfl hf0g) := by
  intro I B Ag fg Ig Bg F Lg PgB φ φg Z Zg topS
    eIJ res isoK heIJ hres eIJg resg isoKg heIJg hresg hPB eB heB l hf0 hf0g
  let : Module Bg PgB := Module.IsTorsionBySet.module hPB
  let mkLoc {M : Type u} [AddCommGroup M] [Module A M] :
      M →ₗ[A] (ModuleCat.of A M).localizedModule S :=
    (ModuleCat.of A M).localizedModuleMkLinearMap S
  have hFmap {X Y : ModuleCat.{u} A} (g : X ⟶ Y) (x : X) :
      (F.map g).hom (X.localizedModuleMkLinearMap S x) =
        Y.localizedModuleMkLinearMap S (g.hom x) := by
    have := ModuleCat.localizedModule_isLocalizedModule X S
    have := ModuleCat.localizedModule_isLocalizedModule Y S
    exact (ModuleCat.localizedModuleMap_hom_apply S g (X.localizedModuleMkLinearMap S x)).trans
      (IsLocalizedModule.map_apply S (X.localizedModuleMkLinearMap S)
        (Y.localizedModuleMkLinearMap S) g.hom x)
  -- Define `ψf n : ⋀[Ag]^n (Fin c → Ag) →ₗ[Ag] (ModuleCat.of A (⋀[A]^n (Fin c → A))).localizedModule S`.
  let bA := Pi.basisFun A (Fin c)
  let bAg := Pi.basisFun Ag (Fin c)
  let ψf (n : ℕ) : (⋀[Ag]^n (Fin c → Ag)) →ₗ[Ag]
      (ModuleCat.of A (⋀[A]^n (Fin c → A))).localizedModule S :=
    (bAg.exteriorPower n).constr Ag (fun s => mkLoc (exteriorPower.ιMulti_family A n bA s))
  have hψf_family (n : ℕ) (s : Set.powersetCard (Fin c) n) :
      ψf n (exteriorPower.ιMulti_family Ag n bAg s) =
        mkLoc (exteriorPower.ιMulti_family A n bA s) := by
    rw [← exteriorPower.basis_apply Ag n bAg s]
    exact Module.Basis.constr_basis (bAg.exteriorPower n) Ag _ s
  have hψf_seq (n : ℕ) (k : Fin n → Fin c) :
      ψf n (exteriorPower.ιMulti Ag n (fun i => bAg (k i))) =
        mkLoc (exteriorPower.ιMulti A n (fun i => bA (k i))) := by
    by_cases hk : Function.Injective k
    · let s : Finset (Fin c) := Finset.univ.image k
      have hs : s.card = n := by
        rw [Finset.card_image_of_injective _ hk, Finset.card_univ, Fintype.card_fin]
      let sp : Set.powersetCard (Fin c) n := ⟨s, by rwa [Set.powersetCard.mem_iff]⟩
      let e : Fin n ↪o Fin c := Set.powersetCard.ofFinEmbEquiv.symm sp
      have he_mem : ∀ i : Fin n, e i ∈ s := fun i =>
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sp (e i)).mp ⟨i, rfl⟩
      have hk_mem : ∀ i : Fin n, k i ∈ s := fun i => Finset.mem_image_of_mem k (Finset.mem_univ i)
      let ek : Fin n ≃ s := Equiv.ofBijective (fun i => ⟨k i, hk_mem i⟩)
        ⟨fun i j hij => hk (congrArg Subtype.val hij),
         fun ⟨x, hx⟩ => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, rfl⟩⟩
      let ee : Fin n ≃ s := Equiv.ofBijective (fun i => ⟨e i, he_mem i⟩)
        ⟨fun i j hij => e.injective (congrArg Subtype.val hij),
         fun ⟨x, hx⟩ => by
           obtain ⟨i, hi⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sp x).mpr hx
           exact ⟨i, Subtype.ext hi⟩⟩
      let σ : Equiv.Perm (Fin n) := ek.trans ee.symm
      have hke : k = fun i => e (σ i) := by
        funext i
        have := ee.apply_symm_apply (ek i)
        exact (congrArg Subtype.val this).symm
      have hL : exteriorPower.ιMulti Ag n (fun i => bAg (k i)) =
          Equiv.Perm.sign σ • exteriorPower.ιMulti_family Ag n bAg sp := by
        have := (exteriorPower.ιMulti Ag n (M := Fin c → Ag)).map_perm (bAg ∘ e) σ
        simpa [hke, exteriorPower.ιMulti_family, e, Function.comp_def] using this
      have hR : exteriorPower.ιMulti A n (fun i => bA (k i)) =
          Equiv.Perm.sign σ • exteriorPower.ιMulti_family A n bA sp := by
        have := (exteriorPower.ιMulti A n (M := Fin c → A)).map_perm (bA ∘ e) σ
        simpa [hke, exteriorPower.ιMulti_family, e, Function.comp_def] using this
      rw [hL, hR, Units.smul_def, Units.smul_def, map_zsmul, map_zsmul, hψf_family]
    · simp only [Function.Injective, not_forall] at hk
      obtain ⟨i, j, hij, hne⟩ := hk
      have h1 : exteriorPower.ιMulti Ag n (fun m => bAg (k m)) = 0 :=
        AlternatingMap.map_eq_zero_of_eq _ _ (by simp [hij]) hne
      have h2 : exteriorPower.ιMulti A n (fun m => bA (k m)) = 0 :=
        AlternatingMap.map_eq_zero_of_eq _ _ (by simp [hij]) hne
      rw [h1, h2, map_zero, map_zero]
  have hφ_basis (j : Fin c) : φ (bA j) = f j := by
    simp [φ, bA, Pi.basisFun_apply, dotProductEquiv_apply_apply, dotProduct, Pi.single_apply]
  have hφg_basis (j : Fin c) : φg (bAg j) = algebraMap A Ag (f j) := by
    simp [φg, bAg, fg, Pi.basisFun_apply, dotProductEquiv_apply_apply, dotProduct, Pi.single_apply]
  have hmk_smul (a : A) {M : Type u} [AddCommGroup M] [Module A M] (x : M) :
      mkLoc (a • x) = algebraMap A Ag a • mkLoc x := by
    rw [map_smul]
    exact (IsScalarTower.algebraMap_smul Ag a (mkLoc x)).symm
  -- Chain map `ψ : koszulComplex φg ⟶ F.mapHomologicalComplex.obj (koszulComplex φ)`.
  let ψ : TauCeti.koszulComplex φg ⟶
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (TauCeti.koszulComplex φ) :=
    { f := fun n => ModuleCat.ofHom (ψf n)
      comm' := fun m n hmn => by
        simp only [ComplexShape.down_Rel] at hmn
        subst hmn
        apply ModuleCat.hom_ext
        apply (bAg.exteriorPower (n + 1)).ext
        intro s
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
        let k : Fin (n + 1) → Fin c := Set.powersetCard.ofFinEmbEquiv.symm s
        change (F.map ((TauCeti.koszulComplex φ).d (n + 1) n)).hom
            (ψf (n + 1) (exteriorPower.ιMulti Ag (n + 1) (fun i => bAg (k i)))) =
          ψf n (((TauCeti.koszulComplex φg).d (n + 1) n).hom
            (exteriorPower.ιMulti Ag (n + 1) (fun i => bAg (k i))))
        symm
        rw [hψf_seq]
        rw [show (F.map ((TauCeti.koszulComplex φ).d (n + 1) n)).hom
              (mkLoc (exteriorPower.ιMulti A (n + 1) (fun i => bA (k i)))) =
            mkLoc (((TauCeti.koszulComplex φ).d (n + 1) n).hom
              (exteriorPower.ιMulti A (n + 1) (fun i => bA (k i)))) from
            hFmap ((TauCeti.koszulComplex φ).d (n + 1) n) _]
        rw [TauCeti.koszulComplex_d_apply, TauCeti.koszulComplex_d_apply,
          TauCeti.koszulDifferential_ιMulti, TauCeti.koszulDifferential_ιMulti,
          map_sum]
        refine (Finset.sum_congr rfl fun i _ => ?_).trans
          (map_sum (mkLoc (M := ⋀[A]^n (Fin c → A))) _ Finset.univ).symm
        rw [map_smul, hφg_basis, hφ_basis, hmk_smul, map_mul, map_pow, map_neg, map_one]
        congr 1
        exact hψf_seq n (i.removeNth k) }
  -- Lift `resg.complex ⟶ F.mapHomologicalComplex.obj res.complex`.
  let liftRes : resg.complex ⟶
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj res.complex :=
    isoKg.hom ≫ ψ ≫ (F.mapHomologicalComplex (ComplexShape.down ℕ)).map isoK.inv
  let eBsymmA : Bg →ₗ[Ag] PgB :=
    { toFun := eB.symm
      map_add' := eB.symm.map_add
      map_smul' := fun r x => eB.symm.map_smul (Ideal.Quotient.mk Ig r) x }
  let uA : ModuleCat.of A B ⟶ Z :=
    ModuleCat.ofHom ((ULift.moduleEquiv (R := A)
      (M := A ⧸ Ideal.span (Set.range φ))).symm.toLinearMap.comp eIJ.symm.toLinearMap)
  let uAg : ModuleCat.of Ag Bg ⟶ Zg :=
    ModuleCat.ofHom ((ULift.moduleEquiv (R := Ag)
      (M := Ag ⧸ Ideal.span (Set.range φg))).symm.toLinearMap.comp eIJg.symm.toLinearMap)
  let uAgInv : Zg ⟶ ModuleCat.of Ag Bg :=
    ModuleCat.ofHom (eIJg.toLinearMap.comp (ULift.moduleEquiv (R := Ag)
      (M := Ag ⧸ Ideal.span (Set.range φg))).toLinearMap)
  let eBsymmHom : ModuleCat.of Ag Bg ⟶ F.obj (ModuleCat.of A B) :=
    ModuleCat.ofHom eBsymmA
  let aMap : Zg ⟶ F.obj Z := uAgInv ≫ eBsymmHom ≫ F.map uA
  have hcompat : liftRes.f 0 ≫ F.map (res.π.f 0) = resg.π.f 0 ≫ aMap := by
    have hL0 : liftRes.f 0 ≫ F.map (res.π.f 0) =
        isoKg.hom.f 0 ≫ ψ.f 0 ≫ F.map ((koszulAugmentationChainMap A (Fin c → A) φ).f 0) := by
      dsimp only [liftRes, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
      rw [hres, HomologicalComplex.comp_f, F.map_comp, Category.assoc, Category.assoc,
        ← F.map_comp_assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
        HomologicalComplex.id_f, F.map_id, Category.id_comp]
    rw [hL0, hresg, HomologicalComplex.comp_f, Category.assoc]
    congr 1
    apply ModuleCat.hom_ext
    apply (bAg.exteriorPower 0).ext
    intro s
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    change (F.map ((koszulAugmentationChainMap A (Fin c → A) φ).f 0)).hom
        (ψf 0 (exteriorPower.ιMulti Ag 0 (fun i => bAg (Set.powersetCard.ofFinEmbEquiv.symm s i)))) =
      aMap.hom (((koszulAugmentationChainMap Ag (Fin c → Ag) φg).f 0).hom
        (exteriorPower.ιMulti Ag 0 (bAg ∘ Set.powersetCard.ofFinEmbEquiv.symm s)))
    rw [hψf_seq]
    rw [show (F.map ((koszulAugmentationChainMap A (Fin c → A) φ).f 0)).hom
          (mkLoc (exteriorPower.ιMulti A 0 (fun i => bA (Set.powersetCard.ofFinEmbEquiv.symm s i)))) =
        mkLoc (((koszulAugmentationChainMap A (Fin c → A) φ).f 0).hom
          (exteriorPower.ιMulti A 0 (fun i => bA (Set.powersetCard.ofFinEmbEquiv.symm s i)))) from
        hFmap ((koszulAugmentationChainMap A (Fin c → A) φ).f 0) _]
    have haugA : ((koszulAugmentationChainMap A (Fin c → A) φ).f 0).hom
        (exteriorPower.ιMulti A 0 (fun i => bA (Set.powersetCard.ofFinEmbEquiv.symm s i))) =
        ULift.up (Ideal.Quotient.mk _ 1) := by
      apply ULift.ext
      rw [koszulAugmentationChainMap_f_zero_down_apply, koszulDegreeZeroAugmentation_def]
      simp [Ideal.Quotient.mkₐ_eq_mk]
    have haugAg : ((koszulAugmentationChainMap Ag (Fin c → Ag) φg).f 0).hom
        (exteriorPower.ιMulti Ag 0 (bAg ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) =
        ULift.up (Ideal.Quotient.mk _ 1) := by
      apply ULift.ext
      rw [koszulAugmentationChainMap_f_zero_down_apply, koszulDegreeZeroAugmentation_def]
      simp [Ideal.Quotient.mkₐ_eq_mk]
    rw [haugA, haugAg]
    have huA1 : uA.hom (Ideal.Quotient.mk I 1) = ULift.up (Ideal.Quotient.mk _ 1) := by
      apply ULift.ext
      change eIJ.symm (Ideal.Quotient.mk I 1) = Ideal.Quotient.mk _ 1
      apply eIJ.injective
      rw [eIJ.apply_symm_apply, heIJ]
    have heB1 : eBsymmA (Ideal.Quotient.mk Ig 1) = mkLoc (Ideal.Quotient.mk I 1) := by
      change eB.symm (Ideal.Quotient.mk Ig 1) = mkLoc (Ideal.Quotient.mk I 1)
      apply eB.injective
      rw [eB.apply_symm_apply]
      exact ((heB 1).trans (by rw [map_one])).symm
    change mkLoc (ULift.up (Ideal.Quotient.mk _ 1)) =
      (F.map uA).hom (eBsymmA (eIJg (Ideal.Quotient.mk _ 1)))
    rw [heIJg 1, heB1]
    exact ((hFmap uA (Ideal.Quotient.mk I 1)).trans (congrArg mkLoc huA1)).symm
  let cocycA : (TauCeti.koszulComplex φ).X c ⟶ ModuleCat.of A L :=
    ModuleCat.ofHom (LinearMap.smulRight (exteriorPower.ιMultiDual A c bA topS) l)
  let cocycAg : (TauCeti.koszulComplex φg).X c ⟶ F.obj (ModuleCat.of A L) :=
    ModuleCat.ofHom (LinearMap.smulRight (exteriorPower.ιMultiDual Ag c bAg topS) (mkLoc l))
  have hcocyc : liftRes.f c ≫ F.map (isoK.hom.f c ≫ cocycA) = isoKg.hom.f c ≫ cocycAg := by
    have hLc : liftRes.f c ≫ F.map (isoK.hom.f c ≫ cocycA) =
        isoKg.hom.f c ≫ ψ.f c ≫ F.map cocycA := by
      dsimp only [liftRes, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
      rw [F.map_comp, Category.assoc, Category.assoc, ← F.map_comp_assoc,
        ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f,
        F.map_id, Category.id_comp]
    rw [hLc]
    congr 1
    apply ModuleCat.hom_ext
    apply (bAg.exteriorPower c).ext
    intro s
    have hs : s = topS := by
      apply Subtype.ext
      have hsc : s.val.card = c := Set.powersetCard.mem_iff.mp s.property
      exact Finset.eq_univ_of_card s.val (by rw [hsc]; simp [Fintype.card_fin])
    subst hs
    rw [exteriorPower.basis_apply]
    change (F.map cocycA).hom (ψf c (exteriorPower.ιMulti_family Ag c bAg topS)) =
      cocycAg.hom (exteriorPower.ιMulti_family Ag c bAg topS)
    rw [hψf_family]
    rw [show (F.map cocycA).hom (mkLoc (exteriorPower.ιMulti_family A c bA topS)) =
        mkLoc (cocycA.hom (exteriorPower.ιMulti_family A c bA topS)) from hFmap cocycA _]
    change mkLoc (exteriorPower.ιMultiDual A c bA topS (exteriorPower.ιMulti_family A c bA topS) • l) =
      exteriorPower.ιMultiDual Ag c bAg topS (exteriorPower.ιMulti_family Ag c bAg topS) • mkLoc l
    rw [exteriorPower.ιMultiDual_apply_diag, exteriorPower.ιMultiDual_apply_diag,
      one_smul, one_smul]
  have hmain := Stacks.ExtProjective.mk₀_comp_mapExactFunctor_extMk F res resg liftRes aMap
    hcompat (isoK.hom.f c ≫ cocycA) (c + 1) rfl hf0
  have huAg_a : uAg ≫ aMap = eBsymmHom ≫ F.map uA := by
    have : uAg ≫ uAgInv = 𝟙 (ModuleCat.of Ag Bg) := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact eIJg.apply_symm_apply x
    rw [show aMap = uAgInv ≫ eBsymmHom ≫ F.map uA from rfl,
      ← Category.assoc, this, Category.id_comp]
  change (Abelian.Ext.mk₀ eBsymmHom).comp
      (Abelian.Ext.mapExactFunctor F
        ((Abelian.Ext.mk₀ uA).comp (res.extMk (isoK.hom.f c ≫ cocycA) (c + 1) rfl hf0) (zero_add c)))
      (zero_add c) =
    (Abelian.Ext.mk₀ uAg).comp (resg.extMk (isoKg.hom.f c ≫ cocycAg) (c + 1) rfl hf0g) (zero_add c)
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀]
  rw [Abelian.Ext.mk₀_comp_mk₀_assoc, ← huAg_a, ← Abelian.Ext.mk₀_comp_mk₀_assoc, hmain]
  congr 1
  simp only [hcocyc]

end HodgeAtoms
