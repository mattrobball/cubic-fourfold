module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

local notation "pback" => Scheme.Modules.pullback

-- The linearization of the dual uses the inverse of the original action on sheaves.
local notation "dualMap[" f "," X "]" =>
  NatTrans.app (MonoidalClosed.pre f) (𝟙_ (Scheme.Modules X))

/-- The pullback of the dual of an invertible sheaf is canonically isomorphic to
the dual of its pullback, via the finite locally free pullback-dual comparison. -/
noncomputable def pullbackDualCompare {U V : Scheme} (f : U ⟶ V) (Q : InvertibleSheaf V) :
    (pback f).obj (SheafOfModules.dual Q.obj) ≅
      SheafOfModules.dual ((pback f).obj Q.obj) :=
  eqToIso (by
      rw [ObjectProperty.ι_obj, InvertibleSheaf.pullback_obj_obj, InvertibleSheaf.dual_obj]) ≪≫
    (ObjectProperty.ι _).mapIso (InvertibleSheaf.pullbackDualIso f Q) ≪≫
  eqToIso (by
      rw [ObjectProperty.ι_obj, InvertibleSheaf.dual_obj, InvertibleSheaf.pullback_obj_obj])

/-- The forward map of `pullbackDualCompare` is the finite locally free
pullback-dual comparison between the two `eqToHom` identifications. -/
theorem pullbackDualCompare_hom {U V : Scheme} (f : U ⟶ V) (Q : InvertibleSheaf V) :
    (pullbackDualCompare f Q).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
        ((InvertibleSheaf.toFiniteLocallyFree V).obj Q).dual).symm ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f
          ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)).hom.hom ≫
        eqToHom (congrArg SheafOfModules.dual
          (FiniteLocallyFreeSheaf.pullback_obj_obj f
            ((InvertibleSheaf.toFiniteLocallyFree V).obj Q))) := by
  unfold pullbackDualCompare
  erw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, Functor.mapIso_hom,
    ObjectProperty.ι_map, InvertibleSheaf.pullbackDualIso_hom_hom,
    Category.assoc (eqToHom _) _ (eqToHom _),
    Category.assoc (FiniteLocallyFreeSheaf.pullbackDualIso f
      ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)).hom.hom (eqToHom _) (eqToHom _),
    eqToHom_trans, eqToHom_trans_assoc] <;> rfl

/-- Naturality of the pullback-dual comparison for invertible sheaves: dualizing a
morphism and pulling back agrees, via `pullbackDualCompare`, with pulling back and
dualizing. -/
theorem pullbackDualCompare_naturality {U V : Scheme} (f : U ⟶ V)
    {Q Q' : InvertibleSheaf V} (u : Q.obj ⟶ Q'.obj) :
    (pback f).map (dualMap[u, V]) ≫ (pullbackDualCompare f Q).hom =
      (pullbackDualCompare f Q').hom ≫ dualMap[(pback f).map u, U] := by
  have hhom : ∀ (R : InvertibleSheaf V), (pullbackDualCompare f R).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
        ((InvertibleSheaf.toFiniteLocallyFree V).obj R).dual).symm ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso f
        ((InvertibleSheaf.toFiniteLocallyFree V).obj R)).hom.hom ≫
      eqToHom (congrArg SheafOfModules.dual
        (FiniteLocallyFreeSheaf.pullback_obj_obj f
          ((InvertibleSheaf.toFiniteLocallyFree V).obj R))) := fun R => by
    unfold pullbackDualCompare
    erw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, Functor.mapIso_hom,
      ObjectProperty.ι_map, InvertibleSheaf.pullbackDualIso_hom_hom,
      Category.assoc (eqToHom _) _ (eqToHom _),
      Category.assoc (FiniteLocallyFreeSheaf.pullbackDualIso f
        ((InvertibleSheaf.toFiniteLocallyFree V).obj R)).hom.hom (eqToHom _) (eqToHom _),
      eqToHom_trans, eqToHom_trans_assoc] <;> rfl
  have hFLF := FiniteLocallyFreeSheaf.pullbackDualIso_naturality f
    (ObjectProperty.homMk u :
      (InvertibleSheaf.toFiniteLocallyFree V).obj Q ⟶
        (InvertibleSheaf.toFiniteLocallyFree V).obj Q')
  have e1 : FiniteLocallyFreeSheaf.dualFunctor.map
        (ObjectProperty.homMk u :
          (InvertibleSheaf.toFiniteLocallyFree V).obj Q ⟶
            (InvertibleSheaf.toFiniteLocallyFree V).obj Q').op =
      ObjectProperty.homMk ((MonoidalClosed.pre u).app (𝟙_ V.Modules)) := by
    apply ObjectProperty.hom_ext
    exact (FiniteLocallyFreeSheaf.dualFunctor_map_hom _).trans
      (ObjectProperty.homMk_hom
        (P := Scheme.Modules.isFiniteLocallyFree V)
        (X := FiniteLocallyFreeSheaf.dualFunctor.obj
          (Opposite.op ((InvertibleSheaf.toFiniteLocallyFree V).obj Q')))
        (Y := FiniteLocallyFreeSheaf.dualFunctor.obj
          (Opposite.op ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)))
        ((MonoidalClosed.pre u).app (𝟙_ V.Modules))).symm
  have e2 : FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullback f).map
          (ObjectProperty.homMk u :
            (InvertibleSheaf.toFiniteLocallyFree V).obj Q ⟶
              (InvertibleSheaf.toFiniteLocallyFree V).obj Q')).op =
      ObjectProperty.homMk ((MonoidalClosed.pre
        ((FiniteLocallyFreeSheaf.pullback f).map
          (ObjectProperty.homMk u :
            (InvertibleSheaf.toFiniteLocallyFree V).obj Q ⟶
              (InvertibleSheaf.toFiniteLocallyFree V).obj Q')).hom).app
        (𝟙_ U.Modules)) := by
    apply ObjectProperty.hom_ext
    exact (FiniteLocallyFreeSheaf.dualFunctor_map_hom _).trans
      (ObjectProperty.homMk_hom
        (P := Scheme.Modules.isFiniteLocallyFree U)
        (X := FiniteLocallyFreeSheaf.dualFunctor.obj
          (Opposite.op ((FiniteLocallyFreeSheaf.pullback f).obj
            ((InvertibleSheaf.toFiniteLocallyFree V).obj Q'))))
        (Y := FiniteLocallyFreeSheaf.dualFunctor.obj
          (Opposite.op ((FiniteLocallyFreeSheaf.pullback f).obj
            ((InvertibleSheaf.toFiniteLocallyFree V).obj Q))))
        ((MonoidalClosed.pre
          ((FiniteLocallyFreeSheaf.pullback f).map
            (ObjectProperty.homMk u :
              (InvertibleSheaf.toFiniteLocallyFree V).obj Q ⟶
                (InvertibleSheaf.toFiniteLocallyFree V).obj Q')).hom).app
          (𝟙_ U.Modules))).symm
  rw [e1, e2] at hFLF
  have key : ((FiniteLocallyFreeSheaf.pullback f).map
        (ObjectProperty.homMk ((MonoidalClosed.pre u).app (𝟙_ V.Modules)))).hom ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso f
        ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)).hom.hom =
    (FiniteLocallyFreeSheaf.pullbackDualIso f
        ((InvertibleSheaf.toFiniteLocallyFree V).obj Q')).hom.hom ≫
      (ObjectProperty.homMk ((MonoidalClosed.pre
        ((FiniteLocallyFreeSheaf.pullback f).map
          (ObjectProperty.homMk u :
            (InvertibleSheaf.toFiniteLocallyFree V).obj Q ⟶
              (InvertibleSheaf.toFiniteLocallyFree V).obj Q')).hom).app
        (𝟙_ U.Modules))).hom :=
    congrArg (fun φ => φ.hom) hFLF
  simp only [FiniteLocallyFreeSheaf.pullback_map_hom,
    CategoryTheory.MonoidalClosed.pre_map, NatTrans.comp_app,
    CategoryTheory.MonoidalClosed.pre_eqToHom_app, Category.assoc] at key
  rw [ObjectProperty.homMk_hom] at key
  rw [ObjectProperty.homMk_hom] at key
  have hd : eqToHom (congrArg (fun A => (ihom A).obj (𝟙_ U.Modules))
        (FiniteLocallyFreeSheaf.pullback_obj_obj f
          ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)).symm) ≫
      eqToHom (congrArg SheafOfModules.dual
        (FiniteLocallyFreeSheaf.pullback_obj_obj f
          ((InvertibleSheaf.toFiniteLocallyFree V).obj Q))) = 𝟙 _ := by
    erw [eqToHom_trans]
    exact @eqToHom_refl _ _ _ _
  have step : ((pback f).map (dualMap[u, V]) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
          ((InvertibleSheaf.toFiniteLocallyFree V).obj Q).dual).symm) ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso f
        ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)).hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
          (FiniteLocallyFreeSheaf.dual
            ((InvertibleSheaf.toFiniteLocallyFree V).obj Q'))).symm ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f
            ((InvertibleSheaf.toFiniteLocallyFree V).obj Q')).hom.hom ≫
          eqToHom (congrArg (fun A => (ihom A).obj (𝟙_ U.Modules))
            (FiniteLocallyFreeSheaf.pullback_obj_obj f
              ((InvertibleSheaf.toFiniteLocallyFree V).obj Q'))) ≫
          dualMap[(pback f).map u, U] ≫
          eqToHom (congrArg (fun A => (ihom A).obj (𝟙_ U.Modules))
            (FiniteLocallyFreeSheaf.pullback_obj_obj f
              ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)).symm) := by
    rw [← cancel_epi (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
      (FiniteLocallyFreeSheaf.dual ((InvertibleSheaf.toFiniteLocallyFree V).obj Q'))))]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact key
  rw [hhom Q, hhom Q']
  rw [← Category.assoc ((pback f).map (dualMap[u, V]))
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
        ((InvertibleSheaf.toFiniteLocallyFree V).obj Q).dual).symm)
      ((FiniteLocallyFreeSheaf.pullbackDualIso f
          ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)).hom.hom ≫
        eqToHom (congrArg SheafOfModules.dual
          (FiniteLocallyFreeSheaf.pullback_obj_obj f
            ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)))),
    ← Category.assoc ((pback f).map (dualMap[u, V]) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
          ((InvertibleSheaf.toFiniteLocallyFree V).obj Q).dual).symm)
      ((FiniteLocallyFreeSheaf.pullbackDualIso f
          ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)).hom.hom)
      (eqToHom (congrArg SheafOfModules.dual
        (FiniteLocallyFreeSheaf.pullback_obj_obj f
          ((InvertibleSheaf.toFiniteLocallyFree V).obj Q))))]
  rw [step]
  rw [Category.assoc
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
          (FiniteLocallyFreeSheaf.dual
            ((InvertibleSheaf.toFiniteLocallyFree V).obj Q'))).symm)
      ((FiniteLocallyFreeSheaf.pullbackDualIso f
            ((InvertibleSheaf.toFiniteLocallyFree V).obj Q')).hom.hom ≫
          eqToHom (congrArg (fun A => (ihom A).obj (𝟙_ U.Modules))
            (FiniteLocallyFreeSheaf.pullback_obj_obj f
              ((InvertibleSheaf.toFiniteLocallyFree V).obj Q'))) ≫
          dualMap[(pback f).map u, U] ≫
          eqToHom (congrArg (fun A => (ihom A).obj (𝟙_ U.Modules))
            (FiniteLocallyFreeSheaf.pullback_obj_obj f
              ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)).symm))
      (eqToHom (congrArg SheafOfModules.dual
        (FiniteLocallyFreeSheaf.pullback_obj_obj f
          ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)))),
    Category.assoc
      ((FiniteLocallyFreeSheaf.pullbackDualIso f
            ((InvertibleSheaf.toFiniteLocallyFree V).obj Q')).hom.hom)
      (eqToHom (congrArg (fun A => (ihom A).obj (𝟙_ U.Modules))
          (FiniteLocallyFreeSheaf.pullback_obj_obj f
            ((InvertibleSheaf.toFiniteLocallyFree V).obj Q'))) ≫
        dualMap[(pback f).map u, U] ≫
        eqToHom (congrArg (fun A => (ihom A).obj (𝟙_ U.Modules))
          (FiniteLocallyFreeSheaf.pullback_obj_obj f
            ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)).symm))
      (eqToHom (congrArg SheafOfModules.dual
        (FiniteLocallyFreeSheaf.pullback_obj_obj f
          ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)))),
    Category.assoc
      (eqToHom (congrArg (fun A => (ihom A).obj (𝟙_ U.Modules))
          (FiniteLocallyFreeSheaf.pullback_obj_obj f
            ((InvertibleSheaf.toFiniteLocallyFree V).obj Q'))))
      (dualMap[(pback f).map u, U] ≫
        eqToHom (congrArg (fun A => (ihom A).obj (𝟙_ U.Modules))
          (FiniteLocallyFreeSheaf.pullback_obj_obj f
            ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)).symm))
      (eqToHom (congrArg SheafOfModules.dual
        (FiniteLocallyFreeSheaf.pullback_obj_obj f
          ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)))),
    Category.assoc (dualMap[(pback f).map u, U])
      (eqToHom (congrArg (fun A => (ihom A).obj (𝟙_ U.Modules))
          (FiniteLocallyFreeSheaf.pullback_obj_obj f
            ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)).symm))
      (eqToHom (congrArg SheafOfModules.dual
        (FiniteLocallyFreeSheaf.pullback_obj_obj f
          ((InvertibleSheaf.toFiniteLocallyFree V).obj Q))))]
  rw [hd]
  erw [Category.comp_id]
  erw [Category.assoc
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
        ((InvertibleSheaf.toFiniteLocallyFree V).obj Q').dual).symm)
      ((FiniteLocallyFreeSheaf.pullbackDualIso f
            ((InvertibleSheaf.toFiniteLocallyFree V).obj Q')).hom.hom ≫
          eqToHom (congrArg SheafOfModules.dual
            (FiniteLocallyFreeSheaf.pullback_obj_obj f
              ((InvertibleSheaf.toFiniteLocallyFree V).obj Q'))))
      (dualMap[(pback f).map u, U])]

/-- Abstract diagram chase for dual equivariance: in abstract categories, given
contravariant dual functors `Ex` and `Ey`, functors `Fa` and `Fq`, the intertwining
square for an isomorphism, the two comparison squares, and the two naturality
squares for the dualized inverse, the conjugated morphism is an isomorphism
intertwining the linearizations. The inverse square and the dualized inverse
square are derived inside this lemma from functoriality of `Ey` and `Ex`. -/
theorem pureDual {C0 C1 : Type 1} [Category.{0, 1} C0] [Category.{0, 1} C1]
    (Fa Fq : C0 ⥤ C1) (Ex : C0ᵒᵖ ⥤ C0) (Ey : C1ᵒᵖ ⥤ C1)
    {IMo IAo Ko Bo : C0}
    (dK : Ko ≅ Ex.obj (Opposite.op IMo)) (dB : Bo ≅ Ex.obj (Opposite.op IAo)) (isoM : IMo ≅ IAo)
    (linM : Fa.obj IMo ≅ Fq.obj IMo) (linA : Fa.obj IAo ≅ Fq.obj IAo)
    (linK : Fa.obj Ko ≅ Fq.obj Ko) (linB : Fa.obj Bo ≅ Fq.obj Bo)
    (DCaM : Fa.obj (Ex.obj (Opposite.op IMo)) ≅ Ey.obj (Opposite.op (Fa.obj IMo)))
    (DCqM : Fq.obj (Ex.obj (Opposite.op IMo)) ≅ Ey.obj (Opposite.op (Fq.obj IMo)))
    (DCaA : Fa.obj (Ex.obj (Opposite.op IAo)) ≅ Ey.obj (Opposite.op (Fa.obj IAo)))
    (DCqA : Fq.obj (Ex.obj (Opposite.op IAo)) ≅ Ey.obj (Opposite.op (Fq.obj IAo)))
    (hiso : Fa.map isoM.hom ≫ linA.hom = linM.hom ≫ Fq.map isoM.hom)
    (hK : ((Fa.map dK.hom ≫ DCaM.hom) ≫ Ey.map (Quiver.Hom.op linM.inv) =
      linK.hom ≫ Fq.map dK.hom ≫ DCqM.hom))
    (hB : ((Fa.map dB.hom ≫ DCaA.hom) ≫ Ey.map (Quiver.Hom.op linA.inv) =
      linB.hom ≫ Fq.map dB.hom ≫ DCqA.hom))
    (hnata : Fa.map (Ex.map (Quiver.Hom.op isoM.inv)) ≫ DCaA.hom =
      DCaM.hom ≫ Ey.map (Quiver.Hom.op (Fa.map isoM.inv)))
    (hnatq : Fq.map (Ex.map (Quiver.Hom.op isoM.inv)) ≫ DCqA.hom =
      DCqM.hom ≫ Ey.map (Quiver.Hom.op (Fq.map isoM.inv))) :
    IsIso (dK.hom ≫ Ex.map (Quiver.Hom.op isoM.inv) ≫ dB.inv) ∧
      Fa.map (dK.hom ≫ Ex.map (Quiver.Hom.op isoM.inv) ≫ dB.inv) ≫ linB.hom =
        linK.hom ≫ Fq.map (dK.hom ≫ Ex.map (Quiver.Hom.op isoM.inv) ≫ dB.inv) := by
  have hinv : Fa.map isoM.inv ≫ linM.hom = linA.hom ≫ Fq.map isoM.inv := by
    rw [← cancel_epi (Fa.map isoM.hom)]
    simp only [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id,
      Category.id_comp, Category.comp_id]
    rw [hiso]
    simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Category.comp_id]
    simp
  have hinv' : linA.inv ≫ Fa.map isoM.inv = Fq.map isoM.inv ≫ linM.inv := by
    calc linA.inv ≫ Fa.map isoM.inv
        = linA.inv ≫ (Fa.map isoM.inv ≫ linM.hom) ≫ linM.inv := by
          simp [Category.assoc]
      _ = linA.inv ≫ (linA.hom ≫ Fq.map isoM.inv) ≫ linM.inv := by rw [hinv]
      _ = Fq.map isoM.inv ≫ linM.inv := by simp [Category.assoc]
  have hdual' : Ey.map (Quiver.Hom.op (Fa.map isoM.inv)) ≫ Ey.map (Quiver.Hom.op linA.inv) =
      Ey.map (Quiver.Hom.op linM.inv) ≫ Ey.map (Quiver.Hom.op (Fq.map isoM.inv)) := by
    rw [← Ey.map_comp (Quiver.Hom.op (Fa.map isoM.inv)) (Quiver.Hom.op linA.inv),
      ← Ey.map_comp (Quiver.Hom.op linM.inv) (Quiver.Hom.op (Fq.map isoM.inv)), ← op_comp, ← op_comp, hinv']
  have hDinv : IsIso (Ex.map (Quiver.Hom.op isoM.inv)) := by
    refine ⟨Ex.map (Quiver.Hom.op isoM.hom), ?_, ?_⟩ <;> simp
  set Dinv := Ex.map (Quiver.Hom.op isoM.inv) with hDinv_def
  set δa := Ey.map (Quiver.Hom.op (Fa.map isoM.inv)) with hδa_def
  set δq := Ey.map (Quiver.Hom.op (Fq.map isoM.inv)) with hδq_def
  set DlMinv := Ey.map (Quiver.Hom.op linM.inv) with hDlMinv_def
  set DlAinv := Ey.map (Quiver.Hom.op linA.inv) with hDlAinv_def
  have hB' : Fa.map dB.inv ≫ linB.hom =
      DCaA.hom ≫ DlAinv ≫ DCqA.inv ≫ Fq.map dB.inv := by
    calc Fa.map dB.inv ≫ linB.hom
        = Fa.map dB.inv ≫ (linB.hom ≫ (Fq.map dB.hom ≫
            (DCqA.hom ≫ (DCqA.inv ≫ Fq.map dB.inv)))) := by
          simp
      _ = Fa.map dB.inv ≫ ((((Fa.map dB.hom ≫ DCaA.hom) ≫ DlAinv) ≫
            DCqA.inv) ≫ Fq.map dB.inv) := by
          rw [← Category.assoc (Fq.map dB.hom) DCqA.hom (DCqA.inv ≫ Fq.map dB.inv),
            ← Category.assoc linB.hom (Fq.map dB.hom ≫ DCqA.hom)
              (DCqA.inv ≫ Fq.map dB.inv), ← hB,
            ← Category.assoc ((Fa.map dB.hom ≫ DCaA.hom) ≫ DlAinv) DCqA.inv
              (Fq.map dB.inv)]
      _ = DCaA.hom ≫ DlAinv ≫ DCqA.inv ≫ Fq.map dB.inv := by
          simp
  have EqNq : δq ≫ DCqA.inv = DCqM.inv ≫ Fq.map Dinv := by
    haveI : Mono DCqA.hom := IsIso.mono_of_iso _
    haveI : Epi DCqM.hom := IsIso.epi_of_iso _
    rw [← cancel_epi DCqM.hom, ← cancel_mono DCqA.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Iso.hom_inv_id, Category.id_comp,
      Category.comp_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
    simpa only [Category.assoc] using hnatq.symm
  have hK' : ((Fa.map dK.hom ≫ DCaM.hom) ≫ DlMinv) ≫ DCqM.inv =
      linK.hom ≫ Fq.map dK.hom := by
    haveI : Mono DCqM.hom := IsIso.mono_of_iso _
    rw [← cancel_mono DCqM.hom]
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hK
  have hK'' : ∀ {W : C1} (w : Fq.obj (Ex.obj (Opposite.op IMo)) ⟶ W),
      Fa.map dK.hom ≫ DCaM.hom ≫ DlMinv ≫ DCqM.inv ≫ w =
        linK.hom ≫ Fq.map dK.hom ≫ w := by
    intro W w
    simp only [← Category.assoc]
    rw [hK']
  haveI : IsIso Dinv := hDinv
  refine ⟨IsIso.comp_isIso' inferInstance
    (IsIso.comp_isIso' inferInstance inferInstance), ?_⟩
  calc Fa.map (dK.hom ≫ Dinv ≫ dB.inv) ≫ linB.hom
      = Fa.map dK.hom ≫ Fa.map Dinv ≫ (Fa.map dB.inv ≫ linB.hom) := by
        simp only [Functor.map_comp, Category.assoc]
    _ = Fa.map dK.hom ≫ Fa.map Dinv ≫
          (DCaA.hom ≫ DlAinv ≫ DCqA.inv ≫ Fq.map dB.inv) := by
        rw [hB']
    _ = Fa.map dK.hom ≫ ((Fa.map Dinv ≫ DCaA.hom) ≫
          (DlAinv ≫ DCqA.inv ≫ Fq.map dB.inv)) := by
        rw [← Category.assoc (Fa.map Dinv) DCaA.hom
          (DlAinv ≫ DCqA.inv ≫ Fq.map dB.inv)]
    _ = Fa.map dK.hom ≫ ((DCaM.hom ≫ δa) ≫
          (DlAinv ≫ DCqA.inv ≫ Fq.map dB.inv)) := by
        rw [hnata]
    _ = Fa.map dK.hom ≫
          (DCaM.hom ≫ ((δa ≫ DlAinv) ≫ (DCqA.inv ≫ Fq.map dB.inv))) := by
        rw [Category.assoc DCaM.hom δa (DlAinv ≫ DCqA.inv ≫ Fq.map dB.inv),
          ← Category.assoc δa DlAinv (DCqA.inv ≫ Fq.map dB.inv)]
    _ = Fa.map dK.hom ≫
          (DCaM.hom ≫ ((DlMinv ≫ δq) ≫ (DCqA.inv ≫ Fq.map dB.inv))) := by
        rw [hdual']
    _ = Fa.map dK.hom ≫
          (DCaM.hom ≫ (DlMinv ≫ ((δq ≫ DCqA.inv) ≫ Fq.map dB.inv))) := by
        rw [Category.assoc DlMinv δq (DCqA.inv ≫ Fq.map dB.inv),
          ← Category.assoc δq DCqA.inv (Fq.map dB.inv)]
    _ = Fa.map dK.hom ≫
          (DCaM.hom ≫ (DlMinv ≫ ((DCqM.inv ≫ Fq.map Dinv) ≫ Fq.map dB.inv))) := by
        rw [EqNq]
    _ = Fa.map dK.hom ≫ DCaM.hom ≫ DlMinv ≫ DCqM.inv ≫
          Fq.map Dinv ≫ Fq.map dB.inv := by
        rw [Category.assoc DCqM.inv (Fq.map Dinv) (Fq.map dB.inv)]
    _ = linK.hom ≫ Fq.map dK.hom ≫ Fq.map Dinv ≫ Fq.map dB.inv := by
        rw [hK'']
    _ = linK.hom ≫ Fq.map (dK.hom ≫ Dinv ≫ dB.inv) := by
        simp only [← Functor.map_comp, Category.assoc]


/-- Final dual equivariance: from the intertwining square for an isomorphism of
invertible sheaves, naturality of the pullback-dual comparison, and the two
linearization comparison squares for the dual identifications, the conjugated
dual isomorphism is an isomorphism intertwining the dual linearizations. -/
@[blueprint "equivariant_exceptional_normal_line_final_dual"]
theorem equivariantExceptionalNormalLineFinalDual
    {X Y : Scheme} (a q : Y ⟶ X)
    (IM IA : InvertibleSheaf X) (K B : X.Modules)
    (dK : K ≅ SheafOfModules.dual IM.obj) (dB : B ≅ SheafOfModules.dual IA.obj)
    (isoM : IM.obj ≅ IA.obj)
    (linM : (pback a).obj IM.obj ≅ (pback q).obj IM.obj)
    (linA : (pback a).obj IA.obj ≅ (pback q).obj IA.obj)
    (linK : (pback a).obj K ≅ (pback q).obj K)
    (linB : (pback a).obj B ≅ (pback q).obj B)
    (hiso : (pback a).map isoM.hom ≫ linA.hom = linM.hom ≫ (pback q).map isoM.hom)
    (hK : ((pback a).map dK.hom ≫ (pullbackDualCompare a IM).hom) ≫
        dualMap[linM.inv, Y] =
      linK.hom ≫ (pback q).map dK.hom ≫ (pullbackDualCompare q IM).hom)
    (hB : ((pback a).map dB.hom ≫ (pullbackDualCompare a IA).hom) ≫
        dualMap[linA.inv, Y] =
      linB.hom ≫ (pback q).map dB.hom ≫ (pullbackDualCompare q IA).hom) :
    IsIso (dK.hom ≫ dualMap[isoM.inv, X] ≫ dB.inv) ∧
      (pback a).map (dK.hom ≫ dualMap[isoM.inv, X] ≫ dB.inv) ≫ linB.hom =
        linK.hom ≫ (pback q).map (dK.hom ≫ dualMap[isoM.inv, X] ≫ dB.inv) := by
  -- Naturality of the pullback-dual comparison: the landed theorem.
  have hnat : ∀ {U V : Scheme} (f : U ⟶ V) {Q Q' : InvertibleSheaf V}
      (u : Q.obj ⟶ Q'.obj),
      (pback f).map (dualMap[u, V]) ≫ (pullbackDualCompare f Q).hom =
        (pullbackDualCompare f Q').hom ≫ dualMap[(pback f).map u, U] := by
    intro U V f Q Q' u
    exact pullbackDualCompare_naturality f u
  let Ey : Y.Modulesᵒᵖ ⥤ Y.Modules :=
    { obj := fun P => (ihom P.unop).obj (𝟙_ Y.Modules)
      map := fun φ => dualMap[φ.unop, Y]
      map_id := fun P => by simp
      map_comp := fun φ ψ => by
        simp only [CategoryTheory.unop_comp, CategoryTheory.MonoidalClosed.pre_map,
          NatTrans.comp_app] }
  let Ex : X.Modulesᵒᵖ ⥤ X.Modules :=
    { obj := fun P => (ihom P.unop).obj (𝟙_ X.Modules)
      map := fun φ => dualMap[φ.unop, X]
      map_id := fun P => by simp
      map_comp := fun φ ψ => by
        simp only [CategoryTheory.unop_comp, CategoryTheory.MonoidalClosed.pre_map,
          NatTrans.comp_app] }
  exact pureDual (pback a) (pback q) Ex Ey dK dB isoM linM linA linK linB
    (pullbackDualCompare a IM) (pullbackDualCompare q IM)
    (pullbackDualCompare a IA) (pullbackDualCompare q IA)
    hiso hK hB (hnat a isoM.inv) (hnat q isoM.inv)

end HodgeAtoms
