module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import TauCeti.Algebra.Homology.DerivedCategory.MappingCone

public section

open CategoryTheory CategoryTheory.Limits Preadditive
open HomologicalComplex
open CochainComplex.HomComplex

universe u v w

namespace HodgeAtoms

open CochainComplex

/-- Connecting identity for the chase: after inverting the cone-map quasi-isomorphism,
`Q(descR) ≫ inv(Q ι₃) ≫ singleδ ≫ (Q ι₁)⟦1⟧` equals `Q(mor₃)` up to the comm-shift
iso of `Q`. -/
theorem extMk_comp_extClass_connecting
    {C : Type v} [Category.{w} C] [Abelian C] [HasExt.{u} C] [HasDerivedCategory C]
    {S : ShortComplex C} (hS : S.ShortExact)
    (R₁ : InjectiveResolution S.X₁) (R₂ : InjectiveResolution S.X₂)
    (R₃ : InjectiveResolution S.X₃)
    (fI : R₁.Hom R₂ S.f) (gI : R₂.Hom R₃ S.g)
    (hw' : fI.hom' ≫ gI.hom' = 0) :
    DerivedCategory.Q.map
          (mappingCone.descShortComplex (ShortComplex.mk fI.hom' gI.hom' hw')) ≫
        inv (DerivedCategory.Q.map R₃.ι') ≫
          hS.singleδ ≫
            (DerivedCategory.Q.map R₁.ι')⟦(1 : ℤ)⟧' =
      DerivedCategory.Q.map
          (mappingCone.triangle (ShortComplex.mk fI.hom' gI.hom' hw').f).mor₃ ≫
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app R₁.cochainComplex := by
  let RS : ShortComplex (CochainComplex C ℤ) :=
    ShortComplex.mk fI.hom' gI.hom' hw'
  let Ssingle : ShortComplex (CochainComplex C ℤ) :=
    S.map (HomologicalComplex.single C (.up ℤ) 0)
  have hSsingle : Ssingle.ShortExact :=
    hS.map_of_exact (HomologicalComplex.single C (.up ℤ) 0)
  have hcomm₁₂ : R₁.ι' ≫ RS.f = Ssingle.f ≫ R₂.ι' := by
    simp [RS, Ssingle, fI.ι'_comp_hom']
  have hcomm₂₃ : R₂.ι' ≫ RS.g = Ssingle.g ≫ R₃.ι' := by
    simp [RS, Ssingle, gI.ι'_comp_hom']
  let aug : Ssingle ⟶ RS :=
    { τ₁ := R₁.ι'
      τ₂ := R₂.ι'
      τ₃ := R₃.ι'
      comm₁₂ := hcomm₁₂
      comm₂₃ := hcomm₂₃ }
  let coneMap : mappingCone Ssingle.f ⟶ mappingCone RS.f :=
    mappingCone.map Ssingle.f RS.f aug.τ₁ aug.τ₂ aug.comm₁₂.symm
  have : QuasiIso coneMap := mappingCone.quasiIso_map _ _ _ _ _
  let descSingle := mappingCone.descShortComplex Ssingle
  let descR := mappingCone.descShortComplex RS
  have hdesc : coneMap ≫ descR = descSingle ≫ R₃.ι' :=
    mappingCone.map_descShortComplex Ssingle RS aug
  have : QuasiIso descSingle := mappingCone.quasiIso_descShortComplex hSsingle
  -- Goal uses the inline ShortComplex.mk; unfold to the local RS/descR spelling.
  change DerivedCategory.Q.map descR ≫
      inv (DerivedCategory.Q.map R₃.ι') ≫
        hS.singleδ ≫
          (DerivedCategory.Q.map R₁.ι')⟦(1 : ℤ)⟧' =
    DerivedCategory.Q.map (mappingCone.triangle RS.f).mor₃ ≫
      (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app R₁.cochainComplex
  refine (cancel_epi (asIso (DerivedCategory.Q.map coneMap)).hom).1 ?_
  have htri :
      coneMap ≫ (mappingCone.triangle RS.f).mor₃ =
        (mappingCone.triangle Ssingle.f).mor₃ ≫ R₁.ι'⟦(1 : ℤ)⟧' := by
    dsimp only [coneMap, aug]
    rw [mappingCone.map_eq_mapOfHomotopy]
    exact mappingCone.triangleMapOfHomotopy_comm₃
      (Homotopy.ofEq aug.comm₁₂.symm)
  have hL :
      DerivedCategory.Q.map coneMap ≫
          DerivedCategory.Q.map descR ≫
            inv (DerivedCategory.Q.map R₃.ι') ≫
              hS.singleδ ≫
                (DerivedCategory.Q.map R₁.ι')⟦(1 : ℤ)⟧' =
        DerivedCategory.Q.map (mappingCone.triangle Ssingle.f).mor₃ ≫
          DerivedCategory.Q.map (R₁.ι'⟦(1 : ℤ)⟧') ≫
            (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app R₁.cochainComplex := by
    rw [← Functor.map_comp_assoc, hdesc, Functor.map_comp_assoc,
      IsIso.hom_inv_id_assoc]
    rw [hS.descShortComplex_singleδ_assoc]
    simp only [mappingCone.triangle_obj₁]
    rw [← Functor.commShiftIso_hom_naturality DerivedCategory.Q R₁.ι' (1 : ℤ)]
    simp [Ssingle]
  have hR :
      DerivedCategory.Q.map coneMap ≫
          DerivedCategory.Q.map (mappingCone.triangle RS.f).mor₃ ≫
            (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app R₁.cochainComplex =
        DerivedCategory.Q.map (mappingCone.triangle Ssingle.f).mor₃ ≫
          DerivedCategory.Q.map (R₁.ι'⟦(1 : ℤ)⟧') ≫
            (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app R₁.cochainComplex := by
    rw [← Functor.map_comp_assoc, htri, Functor.map_comp_assoc]
  exact hL.trans hR.symm

/-- Wire the cone cocycle γ through the connecting identity: the ShiftedHom composite
`(Q c₃).comp (mk₀ inv ι₃).comp singleδ.comp (mk₀ Q ι₁)` equals `Q c₁` (up to a trailing
identity). -/
theorem extMk_comp_extClass_gamma
    {C : Type v} [Category.{w} C] [Abelian C] [HasExt.{u} C] [HasDerivedCategory C]
    {S : ShortComplex C} (hS : S.ShortExact) {Y : C} (q : ℕ)
    (R₁ : InjectiveResolution S.X₁) (R₂ : InjectiveResolution S.X₂)
    (R₃ : InjectiveResolution S.X₃)
    (fI : R₁.Hom R₂ S.f) (gI : R₂.Hom R₃ S.g)
    (hw' : fI.hom' ≫ gI.hom' = 0)
    (γ : Cocycle ((singleFunctor C 0).obj Y)
      (mappingCone (ShortComplex.mk fI.hom' gI.hom' hw').f) (q : ℤ))
    (c₁Z : Y ⟶ R₁.cochainComplex.X (q + 1 : ℤ))
    (c₃Z : Y ⟶ R₃.cochainComplex.X (q : ℤ))
    (hc₁Zcoc : c₁Z ≫ R₁.cochainComplex.d (q + 1 : ℤ) (q + 2 : ℤ) = 0)
    (hc₃Zcoc : c₃Z ≫ R₃.cochainComplex.d (q : ℤ) (q + 1 : ℤ) = 0)
    (hγdesc :
      γ.val.comp
          (Cochain.ofHom (mappingCone.descShortComplex
            (ShortComplex.mk fI.hom' gI.hom' hw')))
          (add_zero _) =
        Cochain.fromSingleMk c₃Z (zero_add _))
    (hγnegFst :
      γ.val.comp
          (-(mappingCone.fst (ShortComplex.mk fI.hom' gI.hom' hw').f).val) rfl =
        Cochain.fromSingleMk c₁Z (zero_add _)) :
    (((ShiftedHom.map
            (Cocycle.equivHomShift.symm
              (Cocycle.fromSingleMk c₃Z (zero_add _) (↑(q + 1 : ℕ)) (by lia) hc₃Zcoc))
            DerivedCategory.Q).comp
          (ShiftedHom.mk₀ (0 : ℤ) rfl (inv (DerivedCategory.Q.map R₃.ι')))
          (zero_add _)).comp
        hS.singleδ (show (1 : ℤ) + (q : ℤ) = (q + 1 : ℤ) by lia)).comp
      (ShiftedHom.mk₀ (0 : ℤ) rfl (DerivedCategory.Q.map R₁.ι')) (zero_add _) =
      ShiftedHom.map
          (Cocycle.equivHomShift.symm
            (Cocycle.fromSingleMk c₁Z (zero_add _) (↑(q + 1 + 1 : ℕ)) (by lia) hc₁Zcoc))
          DerivedCategory.Q ≫
        𝟙 (DerivedCategory.Q.obj R₁.cochainComplex⟦((q + 1 : ℕ) : ℤ)⟧) := by
  let RS : ShortComplex (CochainComplex C ℤ) :=
    ShortComplex.mk fI.hom' gI.hom' hw'
  let descR := mappingCone.descShortComplex RS
  have hconn := extMk_comp_extClass_connecting hS R₁ R₂ R₃ fI gI hw'
  -- Match local RS/descR spelling with the inline ShortComplex.mk in hconn/hγ*.
  change
      DerivedCategory.Q.map descR ≫
          inv (DerivedCategory.Q.map R₃.ι') ≫
            hS.singleδ ≫
              (DerivedCategory.Q.map R₁.ι')⟦(1 : ℤ)⟧' =
        DerivedCategory.Q.map (mappingCone.triangle RS.f).mor₃ ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app R₁.cochainComplex at hconn
  have hc₃γ :
      Cocycle.fromSingleMk c₃Z (zero_add _) (↑(q + 1 : ℕ)) (by lia) hc₃Zcoc =
        γ.postcomp descR := by
    refine Cocycle.ext ?_
    simpa [Cocycle.postcomp_coe, descR, RS] using hγdesc.symm
  have hmor₃ :
      (mappingCone.triangle RS.f).mor₃ =
        Cocycle.equivHomShift.symm (-mappingCone.fst RS.f) := by
    dsimp [mappingCone.triangle]
    rfl
  have hc₁γ :
      Cocycle.fromSingleMk c₁Z (zero_add _) (↑(q + 1 + 1 : ℕ)) (by lia) hc₁Zcoc =
        γ.comp (-mappingCone.fst RS.f) (show (q : ℤ) + 1 = (q + 1 : ℤ) by lia) := by
    refine Cocycle.ext ?_
    simpa [Cocycle.comp_coe, Cocycle.coe_neg, RS] using hγnegFst.symm
  let shB : ShiftedHom (DerivedCategory.Q.obj R₃.cochainComplex)
      ((DerivedCategory.singleFunctor C 0).obj S.X₃) (0 : ℤ) :=
    ShiftedHom.mk₀ (0 : ℤ) rfl (inv (DerivedCategory.Q.map R₃.ι'))
  let shδ : ShiftedHom ((DerivedCategory.singleFunctor C 0).obj S.X₃)
      ((DerivedCategory.singleFunctor C 0).obj S.X₁) (1 : ℤ) :=
    hS.singleδ
  let shD : ShiftedHom ((DerivedCategory.singleFunctor C 0).obj S.X₁)
      (DerivedCategory.Q.obj R₁.cochainComplex) (0 : ℤ) :=
    ShiftedHom.mk₀ (0 : ℤ) rfl (DerivedCategory.Q.map R₁.ι')
  let connect₁ : ShiftedHom (DerivedCategory.Q.obj R₃.cochainComplex)
      (DerivedCategory.Q.obj R₁.cochainComplex) (1 : ℤ) :=
    ShiftedHom.comp (ShiftedHom.comp shB shδ (add_zero (1 : ℤ))) shD (zero_add (1 : ℤ))
  have hblock :
      ShiftedHom.comp
          (ShiftedHom.mk₀ (0 : ℤ) rfl (DerivedCategory.Q.map descR))
          connect₁ (add_zero (1 : ℤ)) =
        ShiftedHom.map (mappingCone.triangle RS.f).mor₃ DerivedCategory.Q := by
    dsimp only [connect₁, shB, shδ, shD]
    rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp]
    simpa [ShiftedHom.map, mappingCone.triangle_obj₁, mappingCone.triangle_obj₃] using hconn
  have hγpost :
      ShiftedHom.map (Cocycle.equivHomShift.symm (γ.postcomp descR)) DerivedCategory.Q =
        ShiftedHom.comp
          (ShiftedHom.map (Cocycle.equivHomShift.symm γ) DerivedCategory.Q)
          (ShiftedHom.mk₀ (0 : ℤ) rfl (DerivedCategory.Q.map descR)) (zero_add _) := by
    rw [Cocycle.equivHomShift_symm_postcomp]
    rw [← ShiftedHom.comp_mk₀ (Cocycle.equivHomShift.symm γ) (0 : ℤ) rfl descR]
    rw [ShiftedHom.map_comp (Cocycle.equivHomShift.symm γ)
        (ShiftedHom.mk₀ (0 : ℤ) rfl descR) (zero_add _) DerivedCategory.Q,
      ShiftedHom.map_mk₀]
  have hsymmcomp :
      ShiftedHom.comp
          (Cocycle.equivHomShift.symm γ)
          (Cocycle.equivHomShift.symm (-mappingCone.fst RS.f))
          (show (1 : ℤ) + (q : ℤ) = (q + 1 : ℤ) by lia) =
        Cocycle.equivHomShift.symm
          (γ.comp (-mappingCone.fst RS.f)
            (show (q : ℤ) + 1 = (q + 1 : ℤ) by lia)) := by
    simpa only [AddEquiv.apply_symm_apply] using
      (Cocycle.shiftedHomComp_equivHomShift_symm (-mappingCone.fst RS.f)
        (Cocycle.equivHomShift.symm γ)
        (show (1 : ℤ) + (q : ℤ) = (q + 1 : ℤ) by lia))
  have hmain :
      ShiftedHom.comp
          (ShiftedHom.map
            (Cocycle.equivHomShift.symm
              (Cocycle.fromSingleMk c₃Z (zero_add _) (↑(q + 1 : ℕ)) (by lia) hc₃Zcoc))
            DerivedCategory.Q)
          connect₁ (show (1 : ℤ) + (q : ℤ) = (q + 1 : ℤ) by lia) =
        ShiftedHom.map
          (Cocycle.equivHomShift.symm
            (Cocycle.fromSingleMk c₁Z (zero_add _) (↑(q + 1 + 1 : ℕ)) (by lia) hc₁Zcoc))
          DerivedCategory.Q := by
    rw [hc₃γ, hγpost]
    rw [ShiftedHom.comp_assoc
        (ShiftedHom.map (Cocycle.equivHomShift.symm γ) DerivedCategory.Q)
        (ShiftedHom.mk₀ (0 : ℤ) rfl (DerivedCategory.Q.map descR)) connect₁
        (zero_add _) (add_zero (1 : ℤ)) (by lia)]
    rw [hblock, ← ShiftedHom.map_comp, hmor₃, hsymmcomp, hc₁γ]
  rw [ShiftedHom.comp_assoc (a₂₃ := (1 : ℤ)) _ shB shδ (zero_add _) (add_zero _) (by lia)]
  rw [ShiftedHom.comp_assoc (a₂₃ := (1 : ℤ)) _ (ShiftedHom.comp shB shδ (add_zero _)) shD
      (by lia) (zero_add _) (by lia)]
  convert hmain.trans (Category.comp_id _).symm; lia

/-- Covariant Ext boundary via injective resolutions: postcomposition with the extension
class of a short exact sequence sends the class of a cocycle in the third resolution to
the class of the chase cocycle (lift the cocycle to the middle resolution, take the
differential, then read in the first resolution) in the first resolution. -/
theorem extMk_comp_extClass_of_chase
    {C : Type v} [Category.{w} C] [Abelian C] [HasExt.{u} C]
    {S : ShortComplex C} (hS : S.ShortExact) {Y : C} (q : ℕ)
    (R₁ : InjectiveResolution S.X₁) (R₂ : InjectiveResolution S.X₂)
    (R₃ : InjectiveResolution S.X₃)
    (fI : R₁.Hom R₂ S.f) (gI : R₂.Hom R₃ S.g) (wI : fI.hom ≫ gI.hom = 0)
    (c₃ : Y ⟶ R₃.cocomplex.X q) (hc₃ : c₃ ≫ R₃.cocomplex.d q (q + 1) = 0)
    (c₂ : Y ⟶ R₂.cocomplex.X q) (hc₂ : c₂ ≫ gI.hom.f q = c₃)
    (c₁ : Y ⟶ R₁.cocomplex.X (q + 1))
    (hc₁ : c₁ ≫ fI.hom.f (q + 1) = c₂ ≫ R₂.cocomplex.d q (q + 1))
    (hc₁coc : c₁ ≫ R₁.cocomplex.d (q + 1) (q + 1 + 1) = 0) :
    (R₃.extMk c₃ (q + 1) rfl hc₃).comp hS.extClass rfl =
      R₁.extMk c₁ (q + 1 + 1) rfl hc₁coc := by
  let := HasDerivedCategory.standard C
  have hw' : fI.hom' ≫ gI.hom' = 0 := by
    change extendMap fI.hom _ ≫ extendMap gI.hom _ = 0
    rw [← extendMap_comp, wI, extendMap_zero]
  let RS : ShortComplex (CochainComplex C ℤ) :=
    ShortComplex.mk fI.hom' gI.hom' hw'
  let Ssingle : ShortComplex (CochainComplex C ℤ) :=
    S.map (HomologicalComplex.single C (.up ℤ) 0)
  have hSsingle : Ssingle.ShortExact :=
    hS.map_of_exact (HomologicalComplex.single C (.up ℤ) 0)
  have hcomm₁₂ : R₁.ι' ≫ RS.f = Ssingle.f ≫ R₂.ι' := by
    simp [RS, Ssingle, fI.ι'_comp_hom']
  have hcomm₂₃ : R₂.ι' ≫ RS.g = Ssingle.g ≫ R₃.ι' := by
    simp [RS, Ssingle, gI.ι'_comp_hom']
  let aug : Ssingle ⟶ RS :=
    { τ₁ := R₁.ι'
      τ₂ := R₂.ι'
      τ₃ := R₃.ι'
      comm₁₂ := hcomm₁₂
      comm₂₃ := hcomm₂₃ }
  let coneMap : mappingCone Ssingle.f ⟶ mappingCone RS.f :=
    mappingCone.map Ssingle.f RS.f aug.τ₁ aug.τ₂ aug.comm₁₂.symm
  have : QuasiIso coneMap := mappingCone.quasiIso_map _ _ _ _ _
  let descSingle := mappingCone.descShortComplex Ssingle
  let descR := mappingCone.descShortComplex RS
  have hdesc : coneMap ≫ descR = descSingle ≫ R₃.ι' :=
    mappingCone.map_descShortComplex Ssingle RS aug
  have : QuasiIso descSingle := mappingCone.quasiIso_descShortComplex hSsingle
  have : QuasiIso (descSingle ≫ R₃.ι') := inferInstance
  have hDescR : QuasiIso descR := by
    have hqi : QuasiIso (coneMap ≫ descR) := by
      rw [hdesc]; infer_instance
    exact quasiIso_of_comp_left coneMap descR
  -- Transport ℕ-indexed morphisms to ℤ-indexed complexes.
  let c₁Z : Y ⟶ R₁.cochainComplex.X (q + 1 : ℤ) :=
    c₁ ≫ (R₁.cochainComplexXIso (q + 1 : ℤ) (q + 1) rfl).inv
  let c₂Z : Y ⟶ R₂.cochainComplex.X (q : ℤ) :=
    c₂ ≫ (R₂.cochainComplexXIso (q : ℤ) q rfl).inv
  let c₃Z : Y ⟶ R₃.cochainComplex.X (q : ℤ) :=
    c₃ ≫ (R₃.cochainComplexXIso (q : ℤ) q rfl).inv
  have hc₁Zcoc : c₁Z ≫ R₁.cochainComplex.d (q + 1 : ℤ) (q + 2 : ℤ) = 0 := by
    dsimp only [c₁Z]
    rw [R₁.cochainComplex_d (q + 1 : ℤ) (q + 2 : ℤ) (q + 1) (q + 2) rfl (by lia),
      Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hc₁coc, zero_comp]
  have hc₃Zcoc : c₃Z ≫ R₃.cochainComplex.d (q : ℤ) (q + 1 : ℤ) = 0 := by
    dsimp only [c₃Z]
    rw [R₃.cochainComplex_d (q : ℤ) (q + 1 : ℤ) q (q + 1) rfl (by lia),
      Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hc₃, zero_comp]
  -- Chase identity in ℤ indices: c₁Z ≫ fI.hom' = c₂Z ≫ d.
  have hc₁Z : c₁Z ≫ RS.f.f (q + 1 : ℤ) = c₂Z ≫ R₂.cochainComplex.d (q : ℤ) (q + 1 : ℤ) := by
    dsimp only [c₁Z, c₂Z, RS]
    rw [fI.hom'_f (q + 1 : ℤ) (q + 1) rfl,
      R₂.cochainComplex_d (q : ℤ) (q + 1 : ℤ) q (q + 1) rfl (by lia),
      Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id_assoc,
      reassoc_of% hc₁]
  -- α = -c₁ cocycle; β = c₂ cochain; liftCocycle into cone(fI).
  let α : Cocycle ((singleFunctor C 0).obj Y) R₁.cochainComplex (q + 1 : ℤ) :=
    Cocycle.fromSingleMk (-c₁Z) (zero_add _) (q + 2 : ℤ) (by lia) (by simp [hc₁Zcoc])
  let β : Cochain ((singleFunctor C 0).obj Y) R₂.cochainComplex (q : ℤ) :=
    Cochain.fromSingleMk c₂Z (zero_add _)
  have hαβ : δ (q : ℤ) (q + 1 : ℤ) β +
      α.val.comp (Cochain.ofHom RS.f) (add_zero _) = 0 := by
    dsimp only [β, α]
    have hαval : α.val = Cochain.fromSingleMk (-c₁Z) (zero_add _) := rfl
    rw [Cochain.δ_fromSingleMk c₂Z (zero_add _) (q + 1 : ℤ) (q + 1 : ℤ) (by lia),
      hαval, ← Cochain.fromSingleMk_postcomp (-c₁Z) (zero_add _) RS.f,
      ← Cochain.fromSingleMk_add]
    have hsum :
        c₂Z ≫ R₂.cochainComplex.d (q : ℤ) (q + 1 : ℤ) +
          ((-c₁Z) ≫ RS.f.f (q + 1 : ℤ)) = 0 := by
      rw [neg_comp, ← sub_eq_add_neg, sub_eq_zero, hc₁Z]
    rw [hsum, Cochain.fromSingleMk_zero]
  let γ : Cocycle ((singleFunctor C 0).obj Y) (mappingCone RS.f) (q : ℤ) :=
    mappingCone.liftCocycle RS.f α β rfl hαβ
  -- c₂ ≫ gI = c₃ in ℤ indices.
  have hc₂Z : c₂Z ≫ RS.g.f (q : ℤ) = c₃Z := by
    dsimp only [c₂Z, c₃Z, RS]
    rw [gI.hom'_f (q : ℤ) q rfl, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hc₂]
  -- ofHom descR = snd.comp (ofHom g) as 0-cochains (descShortComplex uses α=0).
  have hdescSnd :
      Cochain.ofHom descR =
        (mappingCone.snd RS.f).comp (Cochain.ofHom RS.g) (add_zero 0) := by
    dsimp only [descR, mappingCone.descShortComplex]
    rw [mappingCone.ofHom_desc]
    simp [mappingCone.descCochain]
  -- γ through descR recovers the c₃ cocycle.
  have hγdesc :
      γ.val.comp (Cochain.ofHom descR) (add_zero _) =
        Cochain.fromSingleMk c₃Z (zero_add _) := by
    have hγ : γ.val = mappingCone.liftCochain RS.f α.val β rfl := rfl
    rw [hγ, hdescSnd, ← Cochain.comp_assoc_of_second_is_zero_cochain,
      mappingCone.liftCochain_snd]
    dsimp only [β]
    rw [← Cochain.fromSingleMk_postcomp c₂Z (zero_add _) RS.g, hc₂Z]
  -- γ ≫ (-fst) recovers +c₁ as a cochain of degree q+1.
  have hγnegFst :
      γ.val.comp (-(mappingCone.fst RS.f).val) rfl =
        Cochain.fromSingleMk c₁Z (zero_add _) := by
    have hγ : γ.val = mappingCone.liftCochain RS.f α.val β rfl := rfl
    rw [hγ, Cochain.comp_neg, mappingCone.liftCochain_fst]
    dsimp only [α]
    -- -↑(Cocycle.fromSingleMk (-c₁Z)) = Cochain.fromSingleMk c₁Z
    change -(Cochain.fromSingleMk (-c₁Z) (zero_add _)) = Cochain.fromSingleMk c₁Z (zero_add _)
    rw [Cochain.fromSingleMk_neg, neg_neg]
  -- Glue: Ext.ext, unfold homs, peel via descShortComplex_singleδ and coneMap.
  refine CategoryTheory.Abelian.Ext.ext ?_
  simp only [CategoryTheory.Abelian.Ext.comp_hom, ShortComplex.ShortExact.extClass_hom,
    InjectiveResolution.extMk_hom, DerivedCategory.singleFunctorIsoCompQ_hom_app,
    ShiftedHom.mk₀_id_comp]
  -- Postcompose both sides with Q(R₁.ι') to clear inv(Q(R₁.ι')) on the RHS.
  refine (ShiftedHom.postcompIsoEquiv
      (asIso (DerivedCategory.Q.map R₁.ι'))).injective ?_
  simp only [ShiftedHom.postcompIsoEquiv_apply, asIso_hom,
    DerivedCategory.singleFunctorIsoCompQ, Iso.refl_inv, NatTrans.id_app]
  -- RHS only: (Q(c₁).comp mk₀(inv)).comp mk₀(Q ι₁) → Q(c₁).
  conv_rhs =>
    rw [ShiftedHom.comp_mk₀, ShiftedHom.comp_mk₀]
    rw [Category.assoc, ← Functor.map_comp]
  have hι₁ :
      (inv (DerivedCategory.Q.map R₁.ι') ≫
          𝟙 ((DerivedCategory.singleFunctor C 0).obj S.X₁)) ≫
        DerivedCategory.Q.map R₁.ι' = 𝟙 _ := by
    -- Objects of the two singles are defeq (Q_obj_single_obj = rfl); use erw.
    erw [Category.assoc, Category.id_comp, IsIso.inv_hom_id]
  -- After hι₁: RHS is Q(c₁) ≫ 𝟙⟦↑(q+1)⟧' = Q(c₁).
  rw [hι₁]
  -- Lead: cancel trailing 𝟙⟦↑(q+1)⟧' (not q+1+1) via CategoryTheory.shiftFunctor.map_id.
  change _ =
    ShiftedHom.map
        (Cocycle.equivHomShift.symm
          (Cocycle.fromSingleMk c₁Z (zero_add _) (↑(q + 1 + 1 : ℕ)) (by lia) hc₁Zcoc))
        DerivedCategory.Q ≫
      (𝟙 (DerivedCategory.Q.obj R₁.cochainComplex))⟦((q + 1 : ℕ) : ℤ)⟧'
  erw [(CategoryTheory.shiftFunctor (DerivedCategory C) ((q + 1 : ℕ) : ℤ)).map_id _,
    Category.comp_id]
  -- Gamma wire (connecting is invoked inside it).
  exact extMk_comp_extClass_gamma hS q R₁ R₂ R₃ fI gI hw' γ c₁Z c₃Z
    hc₁Zcoc hc₃Zcoc hγdesc hγnegFst

end HodgeAtoms
