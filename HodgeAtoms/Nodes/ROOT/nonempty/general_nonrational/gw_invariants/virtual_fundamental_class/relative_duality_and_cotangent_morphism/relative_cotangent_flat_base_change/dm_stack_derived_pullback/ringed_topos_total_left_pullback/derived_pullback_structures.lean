module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
import Mathlib.CategoryTheory.Functor.Derived.LeftDerivedTriangulated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.kflat_flat_terms_left_derivability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_quasi_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.subcategory_localization

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Structures carried by the total left derived module pullback `Lφ*` of a
ringed-topos morphism `φ`, i.e. Mathlib's `Functor.totalLeftDerived` of the degreewise
module pullback along `DerivedCategory.Qh` (the functor `ringedToposTotalLeftPullback`): it commutes with the integer shift and is triangulated;
it sends `D^{≤ n}` of the canonical t-structure (`DerivedCategory.TStructure.t`) into
`D^{≤ n}`; and when the ordinary module pullback `φ*` is exact, the canonical
comparison `φ*.mapDerivedCategory ⟶ Lφ*` given by the universal property of the left
derived functor is an isomorphism, and `H^i(Lφ* K) ≅ φ* H^i(K)` for every cochain
complex `K` and every integer `i`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures"]
theorem ringedToposTotalLeftPullback_structures
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
    letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
    letI : (SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint :=
      (SheafOfModules.PullbackConstruction.adjunction.{w}
        (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
    letI : (modulePullback R S φ).Additive :=
      Classical.choose (modulePullback_preserves_kflat_and_quasi_iso R S φ)
    letI : Functor.HasLeftDerivedFunctor
        ((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ)) :=
      (Classical.choose_spec (modulePullback_preserves_kflat_and_quasi_iso R S φ)).2
    let LF := Functor.totalLeftDerived
      ((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    (∃ _ : LF.CommShift ℤ, LF.IsTriangulated) ∧
      (∀ (n : ℤ) (X : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))),
        X.IsLE n → (LF.obj X).IsLE n) ∧
      (∀ [PreservesFiniteLimits (modulePullback R S φ)]
          [PreservesFiniteColimits (modulePullback R S φ)],
        ∃ hIso : IsIso (Functor.leftDerivedLift LF
            (Functor.totalLeftDerivedCounit _ _ _)
            (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
              (ComplexShape.up ℤ))
            (modulePullback R S φ).mapDerivedCategory
            (modulePullback R S φ).mapDerivedCategoryFactorsh.hom),
          ∀ (L : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) (i : ℤ),
            ∃ e : (DerivedCategory.homologyFunctor _ i).obj
                  (LF.obj (DerivedCategory.Q.obj L)) ≅
                (modulePullback R S φ).obj (L.homology i),
              e = (by
                letI : IsIso (Functor.leftDerivedLift LF
                    (Functor.totalLeftDerivedCounit _ _ _)
                    (HomotopyCategory.quasiIso
                      (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
                    (modulePullback R S φ).mapDerivedCategory
                    (modulePullback R S φ).mapDerivedCategoryFactorsh.hom) := hIso
                exact (DerivedCategory.homologyFunctor _ i).mapIso
                    (asIso ((Functor.leftDerivedLift LF
                      (Functor.totalLeftDerivedCounit _ _ _)
                      (HomotopyCategory.quasiIso
                        (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
                      (modulePullback R S φ).mapDerivedCategory
                      (modulePullback R S φ).mapDerivedCategoryFactorsh.hom).app
                        (DerivedCategory.Q.obj L))).symm ≪≫
                  (DerivedCategory.homologyFunctor _ i).mapIso
                    ((modulePullback R S φ).mapDerivedCategoryFactors.app L) ≪≫
                  (DerivedCategory.homologyFunctorFactors
                    (SheafOfModules.{w} (ringCatSheaf S)) i).app
                    (((modulePullback R S φ).mapHomologicalComplex
                      (ComplexShape.up ℤ)).obj L) ≪≫
                  (L.sc i).mapHomologyIso (modulePullback R S φ)) ) := by
  let αRing := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
  let : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) αRing.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) αRing.hom)
  let : (SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) αRing).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) αRing).isRightAdjoint
  let : (modulePullback R S φ).Additive :=
    Classical.choose (modulePullback_preserves_kflat_and_quasi_iso R S φ)
  let : Functor.HasLeftDerivedFunctor
      ((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)) :=
    (Classical.choose_spec (modulePullback_preserves_kflat_and_quasi_iso R S φ)).2
  let F := modulePullback R S φ
  let W := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)
  let Fder := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh (C := SheafOfModules.{w} (ringCatSheaf S))
  let QhR := DerivedCategory.Qh (C := SheafOfModules.{w} (ringCatSheaf R))
  let LF := Functor.totalLeftDerived Fder QhR W
  let α := Functor.totalLeftDerivedCounit Fder QhR W
  let P_prop : ObjectProperty
      (HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    fun X => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k)
  let Φ := LocalizerMorphism.ofEq (W₁ := W.inverseImage P_prop.ι) (W₂ := W) (F := P_prop.ι) rfl
  have : Φ.IsLeftDerivabilityStructure := kflatFlatTerms_isLeftDerivabilityStructure R
  have hDer : Φ.Derives Fder := by
    intro X Y f hf
    have hQ : QuasiIso f.hom.out :=
      (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1 <| by
        rw [HomotopyCategory.quotient_map_out]
        exact hf
    have hPull : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom.out) :=
      modulePullback_preserves_quasiIso R S φ _ _ X.property.2 Y.property.2
        X.property.1 Y.property.1 _ hQ
    have hIso : IsIso (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient _ _).map
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom.out))) :=
      Localization.inverts DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)) _
        ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hPull)
    dsimp only [Φ, Fder]
    rw [LocalizerMorphism.ofEq_functor, Functor.comp_map, Functor.comp_map,
      ObjectProperty.ι_map, ← HomotopyCategory.quotient_map_out f.hom]
    exact hIso
  have hα_iso : ∀ (X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)),
      P_prop X → IsIso (α.app X) := fun X hX =>
    hDer.isIso' α ⟨X, hX⟩
  refine ⟨?shiftTri, ?preservesLE, ?exactCmp⟩
  · -- `LF` commutes with the integer shift and is triangulated.
    let preNT (a : ℤ) :
        QhR ⋙ shiftFunctor (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) a ⋙ LF ⟶
          shiftFunctor (HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R))
            (ComplexShape.up ℤ)) a ⋙ Fder :=
      (Functor.associator QhR (shiftFunctor _ a) LF).inv ≫
        Functor.whiskerRight (QhR.commShiftIso a).inv LF ≫
        (Functor.associator (shiftFunctor _ a) QhR LF).hom ≫
        Functor.whiskerLeft (shiftFunctor _ a) α
    let postNT (a : ℤ) :
        QhR ⋙ LF ⋙ shiftFunctor (DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))) a ⟶
          Fder ⋙ shiftFunctor (DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))) a :=
      (Functor.associator QhR LF (shiftFunctor _ a)).inv ≫
        Functor.whiskerRight α (shiftFunctor _ a)
    have hPre : ∀ a : ℤ, (shiftFunctor _ a ⋙ LF).IsLeftDerivedFunctor (preNT a) W := by
      intro a
      rw [← (W.shiftLocalizerMorphism a).isLeftDerivedFunctor_iff_precomp
        QhR QhR (shiftFunctor _ a) (QhR.commShiftIso a)
        (preNT a) α (Iso.refl _) (Iso.refl _)]
      infer_instance
    have hPost : ∀ a : ℤ, (LF ⋙ shiftFunctor _ a).IsLeftDerivedFunctor (postNT a) W := by
      intro a
      have : (shiftFunctor (DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))) a).IsRightAdjoint :=
        (shiftEquiv' _ (-a) a (neg_add_cancel a)).isRightAdjoint_inverse
      dsimp only [postNT]
      infer_instance
    let instCommShift : LF.CommShift ℤ := {
      commShiftIso := fun a =>
        have := hPre a
        have := hPost a
        Functor.leftDerivedNatIso (shiftFunctor _ a ⋙ LF) (LF ⋙ shiftFunctor _ a)
          (preNT a) (postNT a) W (Fder.commShiftIso a)
      commShiftIso_zero := by
        have := hPre 0
        have := hPost 0
        ext : 1
        apply Functor.leftDerived_ext _ (postNT 0) W
        ext X
        simp only [Functor.comp_obj, Functor.leftDerivedNatIso_hom, Functor.leftDerivedNatTrans_fac,
          NatTrans.comp_app, preNT, postNT, Functor.whiskerLeft_app, Functor.whiskerRight_app,
          Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp, Category.assoc]
        rw [QhR.commShiftIso_zero ℤ, Fder.commShiftIso_zero ℤ]
        simp only [Functor.CommShift.isoZero_inv_app, Functor.CommShift.isoZero_hom_app,
          Functor.map_comp, Category.assoc]
        have hnat := α.naturality ((shiftFunctorZero _ ℤ).inv.app X)
        simp only [Functor.comp_map, Functor.id_obj] at hnat
        rw [reassoc_of% hnat]
        simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app,
          Functor.id_obj, Functor.map_id, Category.id_comp]
        have hnat0 :=
          (shiftFunctorZero (DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))) ℤ).inv.naturality
            (α.app X)
        simp only [Functor.comp_obj, Functor.id_obj, Functor.id_map] at hnat0
        rw [hnat0]
      commShiftIso_add := fun a b => by
        have := hPre a
        have := hPost a
        have := hPre b
        have := hPost b
        have := hPre (a + b)
        have := hPost (a + b)
        ext : 1
        apply Functor.leftDerived_ext _ (postNT (a + b)) W
        ext X
        let eA := Functor.leftDerivedNatIso (shiftFunctor _ a ⋙ LF) (LF ⋙ shiftFunctor _ a)
          (preNT a) (postNT a) W (Fder.commShiftIso a)
        let eB := Functor.leftDerivedNatIso (shiftFunctor _ b ⋙ LF) (LF ⋙ shiftFunctor _ b)
          (preNT b) (postNT b) W (Fder.commShiftIso b)
        have hfacA : eA.hom.app (QhR.obj X) ≫ (α.app X)⟦a⟧' =
            LF.map ((QhR.commShiftIso a).inv.app X) ≫ α.app (X⟦a⟧) ≫
              (Fder.commShiftIso a).hom.app X := by
          have h := NatTrans.congr_app
            (Functor.leftDerivedNatTrans_fac (shiftFunctor _ a ⋙ LF) (LF ⋙ shiftFunctor _ a)
              (preNT a) (postNT a) W (Fder.commShiftIso a).hom) X
          simp only [Functor.comp_obj, NatTrans.comp_app, preNT, postNT, Functor.whiskerLeft_app,
            Functor.whiskerRight_app, Functor.associator_inv_app, Functor.associator_hom_app,
            Category.id_comp, Category.assoc] at h
          exact h
        have hfacB : eB.hom.app (QhR.obj (X⟦a⟧)) ≫ (α.app (X⟦a⟧))⟦b⟧' =
            LF.map ((QhR.commShiftIso b).inv.app (X⟦a⟧)) ≫ α.app ((X⟦a⟧)⟦b⟧) ≫
              (Fder.commShiftIso b).hom.app (X⟦a⟧) := by
          have h := NatTrans.congr_app
            (Functor.leftDerivedNatTrans_fac (shiftFunctor _ b ⋙ LF) (LF ⋙ shiftFunctor _ b)
              (preNT b) (postNT b) W (Fder.commShiftIso b).hom) (X⟦a⟧)
          simp only [Functor.comp_obj, NatTrans.comp_app, preNT, postNT, Functor.whiskerLeft_app,
            Functor.whiskerRight_app, Functor.associator_inv_app, Functor.associator_hom_app,
            Category.id_comp, Category.assoc] at h
          exact h
        have hfacAB := NatTrans.congr_app
          (Functor.leftDerivedNatTrans_fac (shiftFunctor _ (a + b) ⋙ LF)
            (LF ⋙ shiftFunctor _ (a + b))
            (preNT (a + b)) (postNT (a + b)) W (Fder.commShiftIso (a + b)).hom) X
        simp only [Functor.comp_obj, Functor.leftDerivedNatIso_hom, NatTrans.comp_app,
          Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_inv_app,
          Functor.associator_hom_app, Category.id_comp, Category.assoc,
          preNT, postNT] at hfacAB ⊢
        rw [hfacAB, QhR.commShiftIso_add a b, Fder.commShiftIso_add a b]
        simp only [Functor.CommShift.isoAdd_inv_app, Functor.CommShift.isoAdd_hom_app,
          Functor.map_comp, Category.assoc]
        have hnatC := α.naturality ((shiftFunctorAdd _ a b).inv.app X)
        simp only [Functor.comp_map] at hnatC
        rw [reassoc_of% hnatC]
        simp only [← Fder.map_comp_assoc, Iso.inv_hom_id_app]
        erw [Fder.map_id, Category.id_comp]
        have hnatH := (shiftFunctorAdd _ a b).inv.naturality (α.app X)
        simp only [Functor.comp_obj, Functor.comp_map] at hnatH
        rw [← hnatH]
        have hnatB := eB.hom.naturality ((QhR.commShiftIso a).inv.app X)
        simp only [Functor.comp_map] at hnatB
        dsimp only [eA, preNT, postNT] at hfacA
        dsimp only [eB, preNT, postNT] at hfacB hnatB
        rw [← (shiftFunctor _ b).map_comp_assoc, hfacA]
        simp only [Functor.map_comp, Category.assoc]
        rw [← reassoc_of% hnatB, reassoc_of% hfacB]
    }
    let : LF.CommShift ℤ := instCommShift
    have : NatTrans.CommShift α ℤ := ⟨fun a => by
      have := hPre a
      have := hPost a
      ext X
      have hfac := NatTrans.congr_app
        (Functor.leftDerivedNatTrans_fac (shiftFunctor _ a ⋙ LF) (LF ⋙ shiftFunctor _ a)
          (preNT a) (postNT a) W (Fder.commShiftIso a).hom) X
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp,
        Category.assoc, preNT, postNT] at hfac
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.comp_obj, Functor.commShiftIso_comp_hom_app, Category.assoc]
      change LF.map ((QhR.commShiftIso a).hom.app X) ≫
        (Functor.leftDerivedNatIso (shiftFunctor _ a ⋙ LF) (LF ⋙ shiftFunctor _ a)
          (preNT a) (postNT a) W (Fder.commShiftIso a)).hom.app (QhR.obj X) ≫
        (α.app X)⟦a⟧' = α.app (X⟦a⟧) ≫ (Fder.commShiftIso a).hom.app X
      rw [Functor.leftDerivedNatIso_hom, hfac, ← LF.map_comp_assoc, Iso.hom_inv_id_app,
        LF.map_id, Category.id_comp]⟩
    have hLift : ∀ ⦃X Y : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))⦄ (f : X ⟶ Y),
        ∃ (T : Triangle
            (HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)))
          (_ : T ∈ distTriang _)
          (_ : IsIso (α.app T.obj₁)) (_ : IsIso (α.app T.obj₂)) (_ : IsIso (α.app T.obj₃)),
          Nonempty (Arrow.mk (QhR.map T.mor₁) ≅ Arrow.mk f) := by
      intro X Y f
      let X₀ := QhR.objPreimage X
      let eX : QhR.obj X₀ ≅ X := QhR.objObjPreimageIso X
      let Y₀ := QhR.objPreimage Y
      let eY : QhR.obj Y₀ ≅ Y := QhR.objObjPreimageIso Y
      obtain ⟨SY⟩ := (FlatKResolution.exists R).1 Y₀.as
      let QY : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) :=
        (HomotopyCategory.quotient _ _).obj SY.P
      let qY : QY ⟶ Y₀ := (HomotopyCategory.quotient _ _).map SY.toK
      have hqY : W qY := (HomotopyCategory.quotient_map_mem_quasiIso_iff SY.toK).2 SY.quasi_iso
      have : IsIso (QhR.map qY) := Localization.inverts QhR W qY hqY
      let eY' : QhR.obj QY ≅ Y := asIso (QhR.map qY) ≪≫ eY
      let f' : QhR.obj X₀ ⟶ QhR.obj QY := eX.hom ≫ f ≫ eY'.inv
      have : W.HasRightCalculusOfFractions := by
        dsimp only [W]
        rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
        infer_instance
      obtain ⟨rf, hrf⟩ := Localization.exists_rightFraction (L := QhR) (W := W) f'
      obtain ⟨SZ⟩ := (FlatKResolution.exists R).1 rf.X'.as
      let QZ : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) :=
        (HomotopyCategory.quotient _ _).obj SZ.P
      let qZ : QZ ⟶ rf.X' := (HomotopyCategory.quotient _ _).map SZ.toK
      have hqZ : W qZ := (HomotopyCategory.quotient_map_mem_quasiIso_iff SZ.toK).2 SZ.quasi_iso
      have : IsIso (QhR.map qZ) := Localization.inverts QhR W qZ hqZ
      let u : QZ ⟶ QY := qZ ≫ rf.f
      obtain ⟨u_ch, hu_ch⟩ := (HomotopyCategory.quotient _ _).map_surjective u
      let T := CochainComplex.mappingCone.triangleh u_ch
      have hT : T ∈ distTriang _ := HomotopyCategory.mappingCone_triangleh_distinguished u_ch
      have h1 : IsIso (α.app T.obj₁) := hα_iso _ ⟨SZ.kFlat, SZ.flat_terms⟩
      have h2 : IsIso (α.app T.obj₂) := hα_iso _ ⟨SY.kFlat, SY.flat_terms⟩
      have h3 : IsIso (α.app T.obj₃) :=
        hα_iso _ ((FlatKResolution.subcategory_localization.{w, w} R).2.1 u_ch
          SZ.kFlat SY.kFlat SZ.flat_terms SY.flat_terms)
      refine ⟨T, hT, h1, h2, h3, ⟨Arrow.isoMk
        (asIso (QhR.map qZ) ≪≫ asIso (QhR.map rf.s) ≪≫ eX) eY' ?_⟩⟩
      simp only [Iso.trans_hom, asIso_hom, Arrow.mk_hom, Category.assoc]
      have hrf' : QhR.map rf.s ≫ f' = QhR.map rf.f := by
        rw [hrf]
        dsimp only [MorphismProperty.RightFraction.map]
        simp
      have hrf'' : QhR.map rf.f ≫ eY'.hom = QhR.map rf.s ≫ eX.hom ≫ f := by
        rw [← hrf']
        simp [f', Category.assoc]
      have hmor : T.mor₁ = u := hu_ch
      rw [hmor, Functor.map_comp, Category.assoc, hrf'']
    exact ⟨instCommShift, Functor.isTriangulated_of_rightExtension LF α hLift⟩
  · -- `LF` sends `D^{≤ n}` into `D^{≤ n}`.
    intro n X hX
    have : X.IsLE n := hX
    obtain ⟨K, hK, ⟨eX⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE X n
    have hKzero : ∀ i, n < i → IsZero (K.X i) := (CochainComplex.isStrictlyLE_iff K n).1 hK
    obtain ⟨S_res, hPzero⟩ := (FlatKResolution.exists R).2 K n hKzero
    have : IsIso (DerivedCategory.Q.map S_res.toK) := by
      have := S_res.quasi_iso
      infer_instance
    have : IsIso (α.app ((HomotopyCategory.quotient _ _).obj S_res.P)) :=
      hα_iso _ ⟨S_res.kFlat, S_res.flat_terms⟩
    let eLF : LF.obj X ≅
        DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S_res.P) :=
      LF.mapIso eX ≪≫
        LF.mapIso (asIso (DerivedCategory.Q.map S_res.toK)).symm ≪≫
        LF.mapIso ((DerivedCategory.quotientCompQhIso _).symm.app S_res.P) ≪≫
        asIso (α.app ((HomotopyCategory.quotient _ _).obj S_res.P)) ≪≫
        DerivedCategory.Qh.mapIso ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app S_res.P) ≪≫
        (DerivedCategory.quotientCompQhIso _).app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S_res.P)
    have hFPstrict : CochainComplex.IsStrictlyLE
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S_res.P) n :=
      (CochainComplex.isStrictlyLE_iff _ n).2 fun i hi =>
        F.map_isZero (hPzero i hi)
    have : CochainComplex.IsStrictlyLE
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S_res.P) n := hFPstrict
    have : (DerivedCategory.Q.obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S_res.P)).IsLE n :=
      inferInstance
    rw [DerivedCategory.isLE_iff]
    intro i hi
    exact (DerivedCategory.isZero_of_isLE _ n i hi).of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso eLF)
  · intro _ _
    have : (modulePullback R S φ).Additive :=
      Classical.choose (modulePullback_preserves_kflat_and_quasi_iso R S φ)
    have : Functor.HasLeftDerivedFunctor
        ((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ)) :=
      (Classical.choose_spec (modulePullback_preserves_kflat_and_quasi_iso R S φ)).2
    let F := modulePullback R S φ
    let W := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)
    let LF := Functor.totalLeftDerived
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) DerivedCategory.Qh W
    let α := Functor.totalLeftDerivedCounit
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) DerivedCategory.Qh W
    let β := F.mapDerivedCategoryFactorsh.hom
    -- Exact `F` induces `mapDerivedCategory`, and the factors isomorphism says it is a
    -- left derived functor of `mapHomotopyCategory ⋙ Qh`, hence the comparison is an iso.
    have hLD : F.mapDerivedCategory.IsLeftDerivedFunctor β W :=
      Functor.isLeftDerivedFunctor_of_inverts (L := DerivedCategory.Qh)
        (F := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        W F.mapDerivedCategory F.mapDerivedCategoryFactorsh
    have hIso : IsIso (Functor.leftDerivedLift LF α W F.mapDerivedCategory β) :=
      (Functor.isLeftDerivedFunctor_iff_isIso_leftDerivedLift LF α W
        F.mapDerivedCategory β).mp hLD
    refine ⟨hIso, ?_⟩
    let : IsIso (Functor.leftDerivedLift LF α W F.mapDerivedCategory β) := hIso
    intro L i
    have := hIso
    let eLift : F.mapDerivedCategory.obj (DerivedCategory.Q.obj L) ≅
        LF.obj (DerivedCategory.Q.obj L) :=
      asIso ((LF.leftDerivedLift α W F.mapDerivedCategory β).app (DerivedCategory.Q.obj L))
    let eFac := F.mapDerivedCategoryFactors.app L
    let eHom := (DerivedCategory.homologyFunctorFactors
      (SheafOfModules.{w} (ringCatSheaf S)) i).app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)
    let eSc := (L.sc i).mapHomologyIso F
    refine ⟨(DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) i).mapIso
        eLift.symm ≪≫
      (DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) i).mapIso eFac ≪≫
      eHom ≪≫ eSc, ?_⟩
    rfl

end CategoryTheory.Sheaf
