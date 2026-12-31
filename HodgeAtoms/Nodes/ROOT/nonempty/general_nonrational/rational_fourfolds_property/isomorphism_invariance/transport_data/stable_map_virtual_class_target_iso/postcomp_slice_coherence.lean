module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_natural
import HodgeAtoms.Nodes.def.stack_layer.marked_map_slice_pseudofunctor.is_prestack

noncomputable section

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open AlgebraicTopology AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- The identity coherence of the postcomposition strong transformation. -/
theorem markedMapPostcompSlice_naturality_id
    {Y Y' : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (sY' : Y' ⟶ Spec (.of ℂ))
    (e : Y ≅ Y') (he : e.hom ≫ sY' = sY) (n : ℕ)
    (U : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) :
    (Cat.Hom.isoMk (NatIso.ofComponents
      (fun η => markedMapPostcompNatObj sY sY' e he n (𝟙 U) η)
      (fun φ => markedMapPostcompNatObj_naturality sY sY' e he n (𝟙 U) φ))).hom ≫
        (markedMapPostcompApp sY sY' e he n U.as.unop).toCatHom ◁
          ((markedMapSlicePseudofunctor sY' n).mapId U).hom =
      ((markedMapSlicePseudofunctor sY n).mapId U).hom ▷
          (markedMapPostcompApp sY sY' e he n U.as.unop).toCatHom ≫
        (λ_ ((markedMapPostcompApp sY sY' e he n U.as.unop).toCatHom)).hom ≫
        (ρ_ ((markedMapPostcompApp sY sY' e he n U.as.unop).toCatHom)).inv := by
  have markedMapPullId_curve : ∀ {Y0 S : Scheme.{0}} (s : Y0 ⟶ S) (m : ℕ)
      (T : Over S) (X : MarkedMapObject s T.hom m),
      ((markedMapPullId s m T).hom.app X).iso.hom.hom.curve.hom =
        Limits.pullback.fst X.of.obj.curve.toBase (𝟙 T.left) := by
    intro Y0 S s m T X
    simp only [markedMapPullId]
    erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
      TauCeti.AlgebraicGeometry.PrestableMap.isoMk_hom_curve]
    simp
    rfl
  have pullback_fst_heq : ∀ {C₁ C₂ S : Scheme.{0}} (p₁ : C₁ ⟶ S) (p₂ : C₂ ⟶ S)
      (hC : C₁ = C₂) (hp : HEq p₁ p₂),
      HEq (Limits.pullback.fst p₁ (𝟙 S)) (Limits.pullback.fst p₂ (𝟙 S)) := by
    intro C₁ C₂ S p₁ p₂ hC hp
    subst hC
    cases hp
    exact HEq.rfl
  have toBase_heq : ∀ {S : Scheme.{0}} {m : ℕ} {P Q : PointedPrestableFamily S m},
      P = Q → HEq P.toBase Q.toBase := by
    intro S m P Q h
    cases h
    exact HEq.rfl
  have id_comp_heq_eq : ∀ {D : Type 1} [Category.{0, 1} D] {A B C T : D}
      (h : A ⟶ B) (f : B ⟶ C) (k : A ⟶ C)
      (hAT : A = T) (hBT : B = T) (hh : HEq h (𝟙 T)) (hfk : HEq f k),
      h ≫ f = k := by
    intro D _ A B C T h f k hAT hBT hh hfk
    subst hAT
    subst hBT
    have hh' := eq_of_heq hh
    have hfk' := eq_of_heq hfk
    rw [hh', hfk']
    exact Category.id_comp _
  let idU : U ⟶ U := 𝟙 U
  have hFcurve : ∀ η : MarkedMapObject sY U.as.unop.hom n,
      (((markedMapPull sY n idU.as.unop ⋙
        markedMapPostcompApp sY sY' e he n U.as.unop).obj η).of.obj.curve) =
        η.of.obj.curve.pullback idU.as.unop.left := by
    intro η
    rw [Functor.comp_obj]
    refine (markedMapPostcompApp_obj_curve sY sY' e he n U.as.unop
      ((markedMapPull sY n idU.as.unop).obj η)).trans ?_
    refine (congrArg TauCeti.AlgebraicGeometry.PrestableMap.curve
      (markedMapPull_obj_of_obj sY n idU.as.unop η)).trans ?_
    rw [TauCeti.AlgebraicGeometry.PrestableMap.postcomp_curve,
      TauCeti.AlgebraicGeometry.PrestableMap.pullback_curve]
  have hGcurve : ∀ η : MarkedMapObject sY U.as.unop.hom n,
      (((markedMapPostcompApp sY sY' e he n U.as.unop ⋙
        markedMapPull sY' n idU.as.unop).obj η).of.obj.curve) =
        η.of.obj.curve.pullback idU.as.unop.left := by
    intro η
    rw [Functor.comp_obj]
    refine (congrArg TauCeti.AlgebraicGeometry.PrestableMap.curve
      (markedMapPull_obj_of_obj sY' n idU.as.unop
        ((markedMapPostcompApp sY sY' e he n U.as.unop).obj η))).trans ?_
    rw [TauCeti.AlgebraicGeometry.PrestableMap.postcomp_curve,
      TauCeti.AlgebraicGeometry.PrestableMap.pullback_curve]
    rw [markedMapPostcompApp_obj_curve sY sY' e he n U.as.unop η]
  apply Cat.Hom₂.ext
  ext x
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply PrestableMap.hom_ext
  apply PointedPrestableFamily.hom_ext
  have hf_eq :
      (((markedMapSlicePseudofunctor sY' n).mapId U).hom.toNatTrans.app
          ((markedMapPostcompApp sY sY' e he n U.as.unop).obj x)).iso.hom.hom.curve.hom =
        Limits.pullback.fst
          ((markedMapPostcompApp sY sY' e he n U.as.unop).obj x).of.obj.curve.toBase
          (𝟙 U.as.unop.left) := by
    have hmap := markedMapSlicePseudofunctor_mapId_app sY' n U
      ((markedMapPostcompApp sY sY' e he n U.as.unop).obj x)
    exact (congrArg (fun ψ => ψ.iso.hom.hom.curve.hom) hmap).trans
      (markedMapPullId_curve sY' n U.as.unop
        ((markedMapPostcompApp sY sY' e he n U.as.unop).obj x))
  have hk_heq :
      HEq (((markedMapPostcompApp sY sY' e he n U.as.unop).map
          (((markedMapSlicePseudofunctor sY n).mapId U).hom.toNatTrans.app x)).iso.hom.hom.curve.hom)
        (Limits.pullback.fst x.of.obj.curve.toBase (𝟙 U.as.unop.left)) := by
    refine (markedMapPostcompApp_map_curve_heq sY sY' e he n U.as.unop
      (((markedMapSlicePseudofunctor sY n).mapId U).hom.toNatTrans.app x)).trans ?_
    have hmap := markedMapSlicePseudofunctor_mapId_app sY n U x
    have hcurve := (congrArg (fun ψ => ψ.iso.hom.hom.curve.hom) hmap).trans
      (markedMapPullId_curve sY n U.as.unop x)
    exact heq_of_eq hcurve
  have hfk_heq :
      HEq (((markedMapSlicePseudofunctor sY' n).mapId U).hom.toNatTrans.app
          ((markedMapPostcompApp sY sY' e he n U.as.unop).obj x)).iso.hom.hom.curve.hom
        (((markedMapPostcompApp sY sY' e he n U.as.unop).map
          (((markedMapSlicePseudofunctor sY n).mapId U).hom.toNatTrans.app x)).iso.hom.hom.curve.hom) := by
    refine (heq_of_eq hf_eq).trans ?_
    refine ?_
    have hcurveApp := markedMapPostcompApp_obj_curve sY sY' e he n U.as.unop x
    have hfst := pullback_fst_heq
      ((markedMapPostcompApp sY sY' e he n U.as.unop).obj x).of.obj.curve.toBase
      x.of.obj.curve.toBase
      (congrArg PointedPrestableFamily.total hcurveApp)
      (toBase_heq hcurveApp)
    exact hfst.trans hk_heq.symm
  exact id_comp_heq_eq
    (markedMapPostcompNatObj sY sY' e he n (𝟙 U) x).hom.iso.hom.hom.curve.hom
    (((markedMapSlicePseudofunctor sY' n).mapId U).hom.toNatTrans.app
      ((markedMapPostcompApp sY sY' e he n U.as.unop).obj x)).iso.hom.hom.curve.hom
    (((markedMapPostcompApp sY sY' e he n U.as.unop).map
      (((markedMapSlicePseudofunctor sY n).mapId U).hom.toNatTrans.app x)).iso.hom.hom.curve.hom)
    (congrArg PointedPrestableFamily.total (hFcurve x))
    (congrArg PointedPrestableFamily.total (hGcurve x))
    (markedMapPostcompNatObj_hom_curve_heq sY sY' e he n (𝟙 U) x)
    hfk_heq

/-- The composition coherence of the postcomposition strong transformation. -/
theorem markedMapPostcompSlice_naturality_comp
    {Y Y' : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (sY' : Y' ⟶ Spec (.of ℂ))
    (e : Y ≅ Y') (he : e.hom ≫ sY' = sY) (n : ℕ)
    {A B C : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ C) :
    (Cat.Hom.isoMk (NatIso.ofComponents
      (fun η => markedMapPostcompNatObj sY sY' e he n (f ≫ g) η)
      (fun φ => markedMapPostcompNatObj_naturality sY sY' e he n (f ≫ g) φ))).hom ≫
        (markedMapPostcompApp sY sY' e he n A.as.unop).toCatHom ◁
          ((markedMapSlicePseudofunctor sY' n).mapComp f g).hom =
      ((markedMapSlicePseudofunctor sY n).mapComp f g).hom ▷
          (markedMapPostcompApp sY sY' e he n C.as.unop).toCatHom ≫
        (α_ ((markedMapSlicePseudofunctor sY n).map f)
            ((markedMapSlicePseudofunctor sY n).map g)
            (markedMapPostcompApp sY sY' e he n C.as.unop).toCatHom).hom ≫
        ((markedMapSlicePseudofunctor sY n).map f) ◁
          (Cat.Hom.isoMk (NatIso.ofComponents
            (fun η => markedMapPostcompNatObj sY sY' e he n g η)
            (fun φ => markedMapPostcompNatObj_naturality sY sY' e he n g φ))).hom ≫
        (α_ ((markedMapSlicePseudofunctor sY n).map f)
            (markedMapPostcompApp sY sY' e he n B.as.unop).toCatHom
            ((markedMapSlicePseudofunctor sY' n).map g)).inv ≫
        (Cat.Hom.isoMk (NatIso.ofComponents
          (fun η => markedMapPostcompNatObj sY sY' e he n f η)
          (fun φ => markedMapPostcompNatObj_naturality sY sY' e he n f φ))).hom ▷
            ((markedMapSlicePseudofunctor sY' n).map g) ≫
        (α_ ((markedMapPostcompApp sY sY' e he n A.as.unop).toCatHom)
            ((markedMapSlicePseudofunctor sY' n).map f)
            ((markedMapSlicePseudofunctor sY' n).map g)).hom := by
  have hcurve_pull : ∀ {Y0 : Scheme.{0}} (s : Y0 ⟶ Spec (.of ℂ))
      {T T' : Over (Spec (.of ℂ))} (a : T ⟶ T') (η : MarkedMapObject s T'.hom n),
      ((markedMapPull s n a).obj η).of.obj.curve =
        η.of.obj.curve.pullback a.left := by
    intro Y0 s T T' a η
    exact (congrArg TauCeti.AlgebraicGeometry.PrestableMap.curve
        (markedMapPull_obj_of_obj s n a η)).trans (by
      rw [TauCeti.AlgebraicGeometry.PrestableMap.postcomp_curve,
        TauCeti.AlgebraicGeometry.PrestableMap.pullback_curve])
  have toBase_heq : ∀ {S : Scheme.{0}} {m : ℕ} {P Q : PointedPrestableFamily S m},
      P = Q → HEq P.toBase Q.toBase := by
    intro S m P Q h
    cases h
    exact HEq.rfl
  have hpull : ∀ {C₁ C₂ C₁' C₂' T S : Scheme.{0}}
      (p₁ : C₁ ⟶ S) (p₂ : C₂ ⟶ S) (p₁' : C₁' ⟶ S) (p₂' : C₂' ⟶ S)
      (a : T ⟶ S) (u : C₁ ⟶ C₂) (u' : C₁' ⟶ C₂')
      (w : u ≫ p₂ = p₁) (w' : u' ≫ p₂' = p₁')
      (h1 : C₁ = C₁') (h2 : C₂ = C₂')
      (hp1 : HEq p₁ p₁') (hp2 : HEq p₂ p₂') (hu : HEq u u'),
      HEq
        (Limits.pullback.map p₁ a p₂ a u (𝟙 T) (𝟙 S)
          (by rw [Category.comp_id, w]) (by simp))
        (Limits.pullback.map p₁' a p₂' a u' (𝟙 T) (𝟙 S)
          (by rw [Category.comp_id, w']) (by simp)) := by
    intro C₁ C₂ C₁' C₂' T S p₁ p₂ p₁' p₂' a u u' w w' h1 h2 hp1 hp2 hu
    subst h1
    subst h2
    cases hp1
    cases hp2
    cases hu
    exact HEq.rfl
  have hinv_gen : ∀ {X X' Z Y W : Scheme.{0}} (q : X ⟶ Z) (q' : X' ⟶ Z)
      (a : Y ⟶ Z) (b : W ⟶ Y), X = X' →
      HEq q q' → HEq (Limits.pullbackLeftPullbackSndIso q a b).inv
        (Limits.pullbackLeftPullbackSndIso q' a b).inv := by
    intro X X' Z Y W q q' a b hX hq
    subst hX
    cases hq
    exact HEq.rfl
  have comp_id_heq : ∀ {D : Type 1} [Category.{0, 1} D] {A' B' C' T₁ T₂ : D}
      (u : A' ⟶ B') (v : B' ⟶ C')
      (hA : A' = T₁) (hB₁ : B' = T₁) (hB₂ : B' = T₂) (hC : C' = T₂)
      (hu : HEq u (𝟙 T₁)) (hv : HEq v (𝟙 T₂)),
      HEq (u ≫ v) (𝟙 T₁) := by
    intro D _ A' B' C' T₁ T₂ u v hA hB₁ hB₂ hC hu hv
    subst hA
    subst hB₁
    subst hB₂
    subst hC
    have hu' := eq_of_heq hu
    have hv' := eq_of_heq hv
    rw [hu', hv', Category.id_comp]
  have comp_eq_of_id_heq_square : ∀ {D : Type 1} [Category.{0, 1} D]
      {A₀ B₀ C₀ D₀ Tf Tk : D}
      (f₀ : A₀ ⟶ B₀) (g₀ : B₀ ⟶ C₀) (h₀ : A₀ ⟶ D₀) (k₀ : D₀ ⟶ C₀)
      (eAf : A₀ = Tf) (eBf : B₀ = Tf)
      (eDk : D₀ = Tk) (eCk : C₀ = Tk)
      (hf : HEq f₀ (𝟙 Tf)) (hk : HEq k₀ (𝟙 Tk)) (hg : HEq g₀ h₀),
      f₀ ≫ g₀ = h₀ ≫ k₀ := by
    intro D _ A₀ B₀ C₀ D₀ Tf Tk f₀ g₀ h₀ k₀ eAf eBf eDk eCk hf hk hg
    subst eAf
    subst eBf
    subst eDk
    subst eCk
    have hf' := eq_of_heq hf
    have hk' := eq_of_heq hk
    have hg' := eq_of_heq hg
    rw [hf', hk', hg']
    simp
  apply Cat.Hom₂.ext
  ext x
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply PrestableMap.hom_ext
  apply PointedPrestableFamily.hom_ext
  let xA : MarkedMapObject sY' A.as.unop.hom n :=
    (markedMapPostcompApp sY sY' e he n A.as.unop).obj x
  let y : MarkedMapObject sY B.as.unop.hom n :=
    (markedMapPull sY n f.as.unop).obj x
  let yA : MarkedMapObject sY' B.as.unop.hom n :=
    (markedMapPostcompApp sY sY' e he n B.as.unop).obj y
  let xA_pull : MarkedMapObject sY' B.as.unop.hom n :=
    (markedMapPull sY' n f.as.unop).obj xA
  let NatF := markedMapPostcompNatObj sY sY' e he n f x
  let NatG := markedMapPostcompNatObj sY sY' e he n g y
  let Ctf : PointedPrestableFamily B.as.unop.left n :=
    x.of.obj.curve.pullback f.as.unop.left
  have hxA_curve : xA.of.obj.curve = x.of.obj.curve :=
    markedMapPostcompApp_obj_curve sY sY' e he n A.as.unop x
  have hcy : y.of.obj.curve = Ctf := hcurve_pull sY f.as.unop x
  have hxA_pull_curve : xA_pull.of.obj.curve = Ctf :=
    (hcurve_pull sY' f.as.unop xA).trans
      (congrArg (fun C => C.pullback f.as.unop.left) hxA_curve)
  have hyA_curve : yA.of.obj.curve = Ctf :=
    (markedMapPostcompApp_obj_curve sY sY' e he n B.as.unop y).trans hcy
  have hmapG := MarkedMapPrestack.pull_map_curve g.as.unop NatF.hom
  have hmain := hpull
    yA.of.obj.curve.toBase xA_pull.of.obj.curve.toBase
    Ctf.toBase Ctf.toBase g.as.unop.left
    NatF.hom.iso.hom.hom.curve.hom (𝟙 Ctf.total)
    NatF.hom.iso.hom.hom.curve.hom_comp_toBase
    (by simp)
    (congrArg PointedPrestableFamily.total hyA_curve)
    (congrArg PointedPrestableFamily.total hxA_pull_curve)
    (toBase_heq hyA_curve)
    (toBase_heq hxA_pull_curve)
    (markedMapPostcompNatObj_hom_curve_heq sY sY' e he n f x)
  have hmap_id :
      Limits.pullback.map Ctf.toBase g.as.unop.left Ctf.toBase g.as.unop.left
        (𝟙 Ctf.total) (𝟙 C.as.unop.left) (𝟙 B.as.unop.left)
        (by simp) (by simp) = 𝟙 (Limits.pullback Ctf.toBase g.as.unop.left) := by
    simp
  have hv : HEq
      ((markedMapPull sY' n g.as.unop).map NatF.hom).iso.hom.hom.curve.hom
      (𝟙 (y.of.obj.curve.pullback g.as.unop.left).total) := by
    refine (heq_of_eq hmapG).trans ?_
    refine hmain.trans ?_
    exact heq_of_eq hmap_id
  have hNatG_source :
      (((markedMapPostcompApp sY sY' e he n C.as.unop).obj
        ((markedMapPull sY n g.as.unop).obj y)).of.obj.curve) =
        y.of.obj.curve.pullback g.as.unop.left :=
    (markedMapPostcompApp_obj_curve sY sY' e he n C.as.unop
      ((markedMapPull sY n g.as.unop).obj y)).trans
      (hcurve_pull sY g.as.unop y)
  have hNatG_target :
      (((markedMapPull sY' n g.as.unop).obj yA).of.obj.curve) =
        y.of.obj.curve.pullback g.as.unop.left := by
    refine (hcurve_pull sY' g.as.unop yA).trans ?_
    refine (congrArg (fun C => C.pullback g.as.unop.left)
      ((markedMapPostcompApp_obj_curve sY sY' e he n B.as.unop y).trans hcy)).trans ?_
    exact (congrArg (fun C => C.pullback g.as.unop.left) hcy).symm
  have hMapG_target :
      (((markedMapPull sY' n g.as.unop).obj xA_pull).of.obj.curve) =
        y.of.obj.curve.pullback g.as.unop.left := by
    refine (hcurve_pull sY' g.as.unop xA_pull).trans ?_
    refine (congrArg (fun C => C.pullback g.as.unop.left) hxA_pull_curve).trans ?_
    exact (congrArg (fun C => C.pullback g.as.unop.left) hcy).symm
  have hk_heq : HEq
      (NatG.hom.iso.hom.hom.curve.hom ≫
        ((markedMapPull sY' n g.as.unop).map NatF.hom).iso.hom.hom.curve.hom)
      (𝟙 (y.of.obj.curve.pullback g.as.unop.left).total) :=
    comp_id_heq
      NatG.hom.iso.hom.hom.curve.hom
      ((markedMapPull sY' n g.as.unop).map NatF.hom).iso.hom.hom.curve.hom
      (congrArg PointedPrestableFamily.total hNatG_source)
      (congrArg PointedPrestableFamily.total hNatG_target)
      (congrArg PointedPrestableFamily.total hNatG_target)
      (congrArg PointedPrestableFamily.total hMapG_target)
      (markedMapPostcompNatObj_hom_curve_heq sY sY' e he n g y)
      hv
  let xF := ((markedMapSlicePseudofunctor sY n).mapComp f g).hom.toNatTrans.app x
  let xG := ((markedMapSlicePseudofunctor sY' n).mapComp f g).hom.toNatTrans.app xA
  have hcompF_curve : xF.iso.hom.hom.curve.hom =
      (Limits.pullbackLeftPullbackSndIso
        x.of.obj.curve.toBase f.as.unop.left g.as.unop.left).inv :=
    (congrArg (fun ψ => ψ.iso.hom.hom.curve.hom)
      (markedMapSlicePseudofunctor_mapComp_hom_app sY n f g x)).trans
      (MarkedMapPrestack.pullComp_hom_curve f.as.unop g.as.unop x)
  have hcompG_curve : xG.iso.hom.hom.curve.hom =
      (Limits.pullbackLeftPullbackSndIso
        xA.of.obj.curve.toBase f.as.unop.left g.as.unop.left).inv :=
    (congrArg (fun ψ => ψ.iso.hom.hom.curve.hom)
      (markedMapSlicePseudofunctor_mapComp_hom_app sY' n f g xA)).trans
      (MarkedMapPrestack.pullComp_hom_curve f.as.unop g.as.unop xA)
  have hAppCompF_heq :=
    markedMapPostcompApp_map_curve_heq sY sY' e he n C.as.unop xF
  have hinv_heq := hinv_gen
    xA.of.obj.curve.toBase x.of.obj.curve.toBase
    f.as.unop.left g.as.unop.left
    (congrArg PointedPrestableFamily.total hxA_curve)
    (toBase_heq hxA_curve)
  have hg_heq : HEq xG.iso.hom.hom.curve.hom
      (((markedMapPostcompApp sY sY' e he n C.as.unop).map xF).iso.hom.hom.curve.hom) := by
    refine (heq_of_eq hcompG_curve).trans ?_
    refine hinv_heq.trans ?_
    exact (heq_of_eq hcompF_curve).symm.trans hAppCompF_heq.symm
  have hFg_source_curve :
      (((markedMapPostcompApp sY sY' e he n C.as.unop).obj
        ((markedMapPull sY n (f ≫ g).as.unop).obj x)).of.obj.curve) =
        x.of.obj.curve.pullback (f ≫ g).as.unop.left :=
    (markedMapPostcompApp_obj_curve sY sY' e he n C.as.unop
      ((markedMapPull sY n (f ≫ g).as.unop).obj x)).trans
      (hcurve_pull sY (f ≫ g).as.unop x)
  have hFg_target_curve :
      (((markedMapPull sY' n (f ≫ g).as.unop).obj xA).of.obj.curve) =
        x.of.obj.curve.pullback (f ≫ g).as.unop.left :=
    (hcurve_pull sY' (f ≫ g).as.unop xA).trans
      (congrArg (fun C => C.pullback (f ≫ g).as.unop.left) hxA_curve)
  exact comp_eq_of_id_heq_square
    (markedMapPostcompNatObj sY sY' e he n (f ≫ g) x).hom.iso.hom.hom.curve.hom
    xG.iso.hom.hom.curve.hom
    (((markedMapPostcompApp sY sY' e he n C.as.unop).map xF).iso.hom.hom.curve.hom)
    (NatG.hom.iso.hom.hom.curve.hom ≫
      ((markedMapPull sY' n g.as.unop).map NatF.hom).iso.hom.hom.curve.hom)
    (congrArg PointedPrestableFamily.total hFg_source_curve)
    (congrArg PointedPrestableFamily.total hFg_target_curve)
    (congrArg PointedPrestableFamily.total hNatG_source)
    (congrArg PointedPrestableFamily.total hMapG_target)
    (markedMapPostcompNatObj_hom_curve_heq sY sY' e he n (f ≫ g) x)
    hk_heq hg_heq

/-- Postcomposition with an isomorphism of targets as a strong transformation of the
marked-map slice pseudofunctors. -/
def markedMapPostcompSlice
    {Y Y' : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (sY' : Y' ⟶ Spec (.of ℂ))
    (e : Y ≅ Y') (he : e.hom ≫ sY' = sY) (n : ℕ) :
    (markedMapSlicePseudofunctor sY n) ⟶ (markedMapSlicePseudofunctor sY' n) where
  app U := (markedMapPostcompApp sY sY' e he n U.as.unop).toCatHom
  naturality {A B} f :=
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun η => markedMapPostcompNatObj sY sY' e he n f η)
      (fun φ => markedMapPostcompNatObj_naturality sY sY' e he n f φ))
  naturality_naturality {A B} f g η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    have hη : η = 𝟙 f := Subsingleton.elim _ _
    subst hη
    simp only [PrelaxFunctor.map₂_id]
    exact CategoryTheory.Bicategory.id_whiskerRight_comp_eq_comp_whiskerLeft_id _ _ _ _ _
  naturality_id U := markedMapPostcompSlice_naturality_id sY sY' e he n U
  naturality_comp f g := markedMapPostcompSlice_naturality_comp sY sY' e he n f g

end HodgeAtoms
