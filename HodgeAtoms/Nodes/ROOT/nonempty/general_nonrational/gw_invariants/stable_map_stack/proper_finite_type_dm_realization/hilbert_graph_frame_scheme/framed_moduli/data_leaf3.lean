module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.iso_pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology
import HodgeAtoms.Nodes.def.stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.fibrewise_very_ample_rigidity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.fibrewise_very_ample_rigidity_public

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalClosed
open scoped MonoidalCategory

namespace HodgeAtoms

/-- On every geometric fibre, the stable-map polarization is isomorphic to a very ample
invertible sheaf with the expected cohomology. -/
private theorem framedModuli_fiberData
    (Y : Over (Spec (.of ℂ)))
    (H : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of ℂ)),
      letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
      IsVeryAmple K (Limits.pullback Y.hom s)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H))
    (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    (S : Over (Spec (.of ℂ)))
    (ξ : ObjectProperty.FullSubcategory fun v : Stack.MarkedMapObject Y.hom S.hom n =>
      PrestableMap.IsStableMap v.of.obj)
    (h_deg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let C_s := Limits.pullback ξ.obj.of.obj.curve.toBase s
      let p_C : C_s ⟶ ξ.obj.of.obj.curve.total := Limits.pullback.fst ξ.obj.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd ξ.obj.of.obj.curve.toBase s⟩
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (p_C ≫ (ξ.obj.of.obj.map ≫ Limits.pullback.fst _ _))).obj H) = (d : ℤ)) :
    let π := ξ.obj.of.obj.curve.toBase
    let f := ξ.obj.of.obj.map ≫ Limits.pullback.fst _ _
    let A := stableMapPolarization ξ.obj.of.obj.curve f H
    ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let Cₛ := Limits.pullback π s
      letI : Cₛ.Over (Spec (.of K)) := ⟨Limits.pullback.snd π s⟩
      ∃ L : InvertibleSheaf Cₛ, IsVeryAmple K Cₛ L ∧
        Nonempty (L ≅ (InvertibleSheaf.pullback (Limits.pullback.fst π s)).obj A) ∧
        Subsingleton (Scheme.Modules.Cohomology L.obj 1) ∧
        Module.finrank K (Scheme.Modules.Cohomology L.obj 0) = 3 * d + n - 2 + 1 := by
  dsimp only
  intro K _ _ s
  set π := ξ.obj.of.obj.curve.toBase
  set f := ξ.obj.of.obj.map ≫ Limits.pullback.fst Y.hom S.hom
  set A := stableMapPolarization ξ.obj.of.obj.curve f H
  let Cₛ := Limits.pullback π s
  let : Cₛ.Over (Spec (.of K)) := ⟨Limits.pullback.snd π s⟩
  let Yₛ := Limits.pullback Y.hom (s ≫ S.hom)
  let : Yₛ.Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom (s ≫ S.hom)⟩
  let p_Y0 : Yₛ ⟶ Y.left := Limits.pullback.fst Y.hom (s ≫ S.hom)
  let Yₛ' := Limits.pullback (Limits.pullback.snd Y.hom S.hom) s
  let : Yₛ'.Over (Spec (.of K)) := ⟨Limits.pullback.snd (Limits.pullback.snd Y.hom S.hom) s⟩
  let p_Y' : Yₛ' ⟶ Y.left :=
    Limits.pullback.fst (Limits.pullback.snd Y.hom S.hom) s ≫ Limits.pullback.fst Y.hom S.hom
  have hp_Y : IsPullback p_Y' (Yₛ' ↘ Spec (.of K)) Y.hom (s ≫ S.hom) :=
    (IsPullback.of_hasPullback (Limits.pullback.snd Y.hom S.hom) s).paste_horiz
      (IsPullback.of_hasPullback Y.hom S.hom)
  let eY : Yₛ ≅ Yₛ' := hp_Y.isoPullback.symm
  have heYinv_fst : eY.inv ≫ p_Y0 = p_Y' := hp_Y.isoPullback_hom_fst
  have heYinv_snd : eY.inv ≫ (Yₛ ↘ Spec (.of K)) = (Yₛ' ↘ Spec (.of K)) :=
    hp_Y.isoPullback_hom_snd
  let Hₛ : InvertibleSheaf Yₛ := (InvertibleSheaf.pullback p_Y0).obj H
  have hHₛ : IsVeryAmple K Yₛ Hₛ := hH K (s ≫ S.hom)
  let ξₛ := ξ.obj.of.obj.pullback s
  have hStableₛ : PrestableMap.IsStableMap ξₛ := ξ.property.pullback s
  have hGenusₛ : Stack.GenusZero ξₛ.curve.toBase :=
    ξ.obj.of.property.of_isPullback (IsPullback.of_hasPullback π s)
  let fₛ := ξₛ.map ≫ eY.inv
  have hfₛ : fₛ ≫ (Yₛ ↘ Spec (.of K)) = ξₛ.curve.toBase := by
    rw [Category.assoc, heYinv_snd]
    exact ξₛ.w
  have hfₛ_eq : fₛ ≫ p_Y0 = Limits.pullback.fst π s ≫ f := by
    have hev : fₛ ≫ p_Y0 = ξₛ.map ≫ p_Y' := by
      rw [Category.assoc, heYinv_fst]
    rw [hev]
    exact (PrestableMap.pullback_map_fst_assoc ξ.obj.of.obj s _).trans (Category.assoc _ _ _)
  have hStableₛ' : PrestableMap.IsStableMap ⟨ξₛ.curve, fₛ, hfₛ⟩ := by
    have h1 := (PrestableMap.isStableMap_postcomp_iff ξₛ eY.inv
      heYinv_snd).mpr hStableₛ
    exact h1
  have hDegₛ : PrestableMap.degree K ⟨ξₛ.curve, fₛ, hfₛ⟩ (LineBundleClass.mk Hₛ) = (d : ℤ) := by
    have h1 := h_deg K s
    rw [PrestableMap.degree_def, LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
    have hiso : ((InvertibleSheaf.pullback fₛ).obj Hₛ).obj ≅
        ((InvertibleSheaf.pullback (Limits.pullback.fst π s ≫ f)).obj H).obj :=
      (Scheme.Modules.pullbackComp fₛ p_Y0).app H.obj ≪≫
        (Scheme.Modules.pullbackCongr hfₛ_eq).app H.obj
    rw [InvertibleSheaf.eulerDegree_congr K hiso]
    exact h1
  have hFormula : 3 * d + n - 2 + 2 = 3 * d + n := by omega
  have he1 : 1 ≤ 3 * d + n - 2 := by omega
  have hCoh := fiberCohomology (K := K) (Y := Yₛ) n d (3 * d + n - 2) ξₛ.curve fₛ hfₛ Hₛ hHₛ
    hDegₛ hFormula he1 hGenusₛ hStableₛ'
  have hPolIso : stableMapPolarization ξₛ.curve fₛ Hₛ ≅
      (InvertibleSheaf.pullback (Limits.pullback.fst π s)).obj A := by
    have h1 : (InvertibleSheaf.pullback (Limits.pullback.fst π s)).obj A ≅
        stableMapPolarization ξₛ.curve (Limits.pullback.fst π s ≫ f) H :=
      Stack.stableMapPolarizationPullbackIso ξ.obj.of.obj.curve ξₛ.curve
        (IsPullback.of_hasPullback π s)
        (fun idx => PointedPrestableFamily.pullback_marking_fst ξ.obj.of.obj.curve s idx)
        rfl H
    have h2 : stableMapPolarization ξₛ.curve fₛ Hₛ ≅
        stableMapPolarization ξₛ.curve (Limits.pullback.fst π s ≫ f) H := by
      dsimp only [stableMapPolarization]
      refine InvertibleSheaf.tensorProductCongrRight ?_
      let H₃ := InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
      have hHₛ3 : InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct Hₛ Hₛ) Hₛ ≅
          (InvertibleSheaf.pullback p_Y0).obj H₃ :=
        (InvertibleSheaf.tensorProductCongrLeft
          (InvertibleSheaf.pullbackTensorProductIso p_Y0 H H).symm) ≪≫
          (InvertibleSheaf.pullbackTensorProductIso p_Y0
            (InvertibleSheaf.tensorProduct H H) H).symm
      let ePull3 : ((InvertibleSheaf.pullback fₛ).obj
          ((InvertibleSheaf.pullback p_Y0).obj H₃)).obj ≅
          ((InvertibleSheaf.pullback (Limits.pullback.fst π s ≫ f)).obj H₃).obj :=
        (Scheme.Modules.pullbackComp fₛ p_Y0).app H₃.obj ≪≫
          (Scheme.Modules.pullbackCongr hfₛ_eq).app H₃.obj
      let ePull3Inv : (InvertibleSheaf.pullback fₛ).obj
          ((InvertibleSheaf.pullback p_Y0).obj H₃) ≅
          (InvertibleSheaf.pullback (Limits.pullback.fst π s ≫ f)).obj H₃ :=
        { hom := ObjectProperty.homMk ePull3.hom
          inv := ObjectProperty.homMk ePull3.inv
          hom_inv_id := by apply ObjectProperty.hom_ext; exact ePull3.hom_inv_id
          inv_hom_id := by apply ObjectProperty.hom_ext; exact ePull3.inv_hom_id }
      exact ((InvertibleSheaf.pullback fₛ).mapIso hHₛ3) ≪≫ ePull3Inv
    exact h2 ≪≫ h1.symm
  exact ⟨stableMapPolarization ξₛ.curve fₛ Hₛ, hCoh.2.2, ⟨hPolIso⟩, hCoh.1, hCoh.2.1⟩

/-- An automorphism of a degree-`d` stable map that preserves a frame of the pushforward of
the canonical stable-map polarization is the identity. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.data_leaf3"]
theorem framedModuliDataLeaf3
    (Y : Over (Spec (.of ℂ)))
    (H : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of ℂ)),
      letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
      IsVeryAmple K (Limits.pullback Y.hom s)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H))
    (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    (S : Over (Spec (.of ℂ)))
    (ξ : ObjectProperty.FullSubcategory fun v : Stack.MarkedMapObject Y.hom S.hom n =>
      PrestableMap.IsStableMap v.of.obj)
    (h_deg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let C_s := Limits.pullback ξ.obj.of.obj.curve.toBase s
      let p_C : C_s ⟶ ξ.obj.of.obj.curve.total := Limits.pullback.fst ξ.obj.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd ξ.obj.of.obj.curve.toBase s⟩
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (p_C ≫ (ξ.obj.of.obj.map ≫ Limits.pullback.fst _ _))).obj H) = (d : ℤ))
    :
    let P := ξ.obj.of.obj.curve
    let π := P.toBase
    let f := ξ.obj.of.obj.map ≫ Limits.pullback.fst _ _
    let A := stableMapPolarization P f H
    ∀ (φ : SheafOfModules.free (R := S.left.ringCatSheaf) (ULift.{0} (Fin (3 * d + n - 1))) ≅
      (Scheme.Modules.pushforward π).obj A.obj) (a : ξ ≅ ξ),
    let m := a.inv.hom.iso.hom.hom
    let c := m.curve.hom
    let h_base : c ≫ π = π := m.curve.hom_comp_toBase
    let α : (Scheme.Modules.pullback c).obj A.obj ≅ A.obj := by
      have : IsIso m :=
        inferInstanceAs (IsIso ((ObjectProperty.ι _).map a.inv.hom.iso.hom))
      have : IsIso c := (PrestableMap.isIso_iff_isIso_hom m).mp (inferInstance : IsIso m)
      let ω := (schemeNodalDualizingDescent (𝟙 S.left) π π (Category.comp_id π)).1
      let αω := (schemeNodalDualizingLine_iso_pullback π π c h_base).exists.choose
      let I := ∏ i : Fin n, (P.marking i).ker
      let hI : I.IsEffectiveCartier :=
        P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier
      have h_comap : I.comap c = I := by
        dsimp only [I]
        rw [Scheme.IdealSheafData.comap_prod]
        apply Finset.prod_congr rfl
        intro i _
        have hi : IsPullback (P.marking i) (𝟙 S.left) c (P.marking i) :=
          IsPullback.of_vert_isIso ⟨m.curve.marking_comp_hom i⟩
        exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ hi).symm
      have : IsIso (I.pullbackSheafHom c) :=
        I.isIso_pullbackSheafHom c hI (h_comap.symm ▸ hI)
      let αI : (Scheme.Modules.pullback c).obj I.sheaf ≅ I.sheaf :=
        asIso (I.pullbackSheafHom c) ≪≫ eqToIso (congrArg Scheme.IdealSheafData.sheaf h_comap)
      let J := hI.toInvertibleSheaf
      let D := InvertibleSheaf.dual J
      letI : TauCeti.SheafOfModules.IsInvertible
          (R := P.total.ringCatSheaf) I.sheaf := hI.isInvertible_sheaf
      let J' : FiniteLocallyFreeSheaf P.total :=
        ⟨I.sheaf,
          TauCeti.SheafOfModules.IsInvertible.isLocallyFree I.sheaf,
          TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := I.sheaf)⟩
      have h_dual : D.obj = (ihom I.sheaf).obj (𝟙_ P.total.Modules) := by
        dsimp only [D, J]
        rw [InvertibleSheaf.dual_obj, hI.toInvertibleSheaf_obj]
        rfl
      let αD : (Scheme.Modules.pullback c).obj D.obj ≅ D.obj :=
        (Scheme.Modules.pullback c).mapIso (eqToIso h_dual) ≪≫
          (FiniteLocallyFreeSheaf.pullbackIhomIso J' c).app (𝟙_ P.total.Modules) ≪≫
          (ihom ((Scheme.Modules.pullback c).obj I.sheaf)).mapIso
            (Scheme.Modules.pullbackObjUnitIso c) ≪≫
          (internalHom.mapIso αI.symm.op).app (𝟙_ P.total.Modules) ≪≫
          eqToIso h_dual.symm
      let H₃ := InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
      let F := (InvertibleSheaf.pullback f).obj H₃
      have h_f : c ≫ f = f := m.hom_comp_map_assoc _
      let αF : (Scheme.Modules.pullback c).obj F.obj ≅ F.obj :=
        (Scheme.Modules.pullbackComp c f).app H₃.obj ≪≫
          (Scheme.Modules.pullbackCongr h_f).app H₃.obj
      let tensorPullback (L K : InvertibleSheaf P.total)
          (αL : (Scheme.Modules.pullback c).obj L.obj ≅ L.obj)
          (αK : (Scheme.Modules.pullback c).obj K.obj ≅ K.obj) :
          (Scheme.Modules.pullback c).obj (InvertibleSheaf.tensorProduct L K).obj ≅
            (InvertibleSheaf.tensorProduct L K).obj :=
        let e := InvertibleSheaf.tensorProductObjIso L K
        (Scheme.Modules.pullback c).mapIso e ≪≫
          asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback c) L.obj K.obj) ≪≫
          MonoidalCategory.tensorIso αL αK ≪≫ e.symm
      exact tensorPullback (InvertibleSheaf.tensorProduct ω D) F
        (tensorPullback ω D αω αD) αF
    let action :=
      (Scheme.Modules.pushforward π).map
        ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app A.obj ≫
          (Scheme.Modules.pushforward c).map α.hom) ≫
        (Scheme.Modules.pushforwardComp c π).hom.app A.obj ≫
        (Scheme.Modules.pushforwardCongr h_base).hom.app A.obj
    φ.hom ≫ action = φ.hom → a = Iso.refl ξ := by
  intro P π f A φ a m c h_base α action hfix
  haveI : IsIso φ.hom := Iso.isIso_hom φ
  haveI : Epi φ.hom := IsIso.epi_of_iso φ.hom
  have hact : action = 𝟙 ((Scheme.Modules.pushforward π).obj A.obj) :=
    (cancel_epi φ.hom).mp (hfix.trans (Category.comp_id φ.hom).symm)
  have hfib := framedModuli_fiberData Y H hH n d hd S ξ h_deg
  dsimp only at hfib
  haveI : IsIso α.hom := Iso.isIso_hom α
  have hc_id : c = 𝟙 ξ.obj.of.obj.curve.total :=
    eq_id_of_fibrewiseVeryAmple_pushforward_action P A _ hfib c h_base α.hom hact
  have hmcurve : m.curve = 𝟙 ξ.obj.of.obj.curve := by
    apply PointedPrestableFamily.hom_ext
    exact hc_id
  have hm : m = 𝟙 ξ.obj.of.obj := by
    apply PrestableMap.hom_ext
    exact hmcurve
  have h1 : a.inv.hom.iso.hom = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    exact hm
  have h2 : a.inv.hom = 𝟙 ξ.obj := CategoryTheory.Core.hom_ext h1
  have hinvmor : a.inv = 𝟙 ξ := by
    apply ObjectProperty.hom_ext
    exact h2
  have hahom : a.hom = 𝟙 ξ := by
    have h : a.inv ≫ a.hom = 𝟙 ξ := a.inv_hom_id
    rw [hinvmor, Category.id_comp] at h
    exact h
  exact Iso.ext hahom

/-- The pushforward of the stable-map polarization of a degree-`d` stable map commutes with every
base change. -/
theorem framedModuli_isIso_pushforwardBaseChange
    (Y : Over (Spec (.of ℂ)))
    (H : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of ℂ)),
      letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
      IsVeryAmple K (Limits.pullback Y.hom s)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H))
    (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    (S : Over (Spec (.of ℂ)))
    (ξ : ObjectProperty.FullSubcategory fun v : Stack.MarkedMapObject Y.hom S.hom n =>
      PrestableMap.IsStableMap v.of.obj)
    (h_deg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let C_s := Limits.pullback ξ.obj.of.obj.curve.toBase s
      let p_C : C_s ⟶ ξ.obj.of.obj.curve.total := Limits.pullback.fst ξ.obj.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd ξ.obj.of.obj.curve.toBase s⟩
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (p_C ≫ (ξ.obj.of.obj.map ≫ Limits.pullback.fst _ _))).obj H) = (d : ℤ))
    (A : InvertibleSheaf ξ.obj.of.obj.curve.total)
    (hA : A = stableMapPolarization ξ.obj.of.obj.curve
      (ξ.obj.of.obj.map ≫ Limits.pullback.fst _ _) H)
    (T : Scheme.{0}) (g : T ⟶ S.left) :
    IsIso ((Scheme.Modules.pushforwardBaseChange
      (CommSq.mk (pullback.condition (f := ξ.obj.of.obj.curve.toBase) (g := g)))).app A.obj) := by
  subst hA
  exact (fibrewiseVeryAmple_pushforwardBaseChange ξ.obj.of.obj.curve _ (3 * d + n - 2 + 1)
    (framedModuli_fiberData Y H hH n d hd S ξ h_deg)).2 T g

/-- On a degree-`d` stable map, a morphism `c` of the total space over the base with an
isomorphism `c^* A ≅ A` inducing the identity of `π_* A`, for the stable-map polarization `A`,
is the identity. -/
theorem framedModuli_eq_id_of_pushforward_action
    (Y : Over (Spec (.of ℂ)))
    (H : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of ℂ)),
      letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
      IsVeryAmple K (Limits.pullback Y.hom s)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H))
    (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    (S : Over (Spec (.of ℂ)))
    (ξ : ObjectProperty.FullSubcategory fun v : Stack.MarkedMapObject Y.hom S.hom n =>
      PrestableMap.IsStableMap v.of.obj)
    (h_deg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let C_s := Limits.pullback ξ.obj.of.obj.curve.toBase s
      let p_C : C_s ⟶ ξ.obj.of.obj.curve.total := Limits.pullback.fst ξ.obj.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd ξ.obj.of.obj.curve.toBase s⟩
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (p_C ≫ (ξ.obj.of.obj.map ≫ Limits.pullback.fst _ _))).obj H) = (d : ℤ))
    (A : InvertibleSheaf ξ.obj.of.obj.curve.total)
    (hA : A = stableMapPolarization ξ.obj.of.obj.curve
      (ξ.obj.of.obj.map ≫ Limits.pullback.fst _ _) H)
    (c : ξ.obj.of.obj.curve.total ⟶ ξ.obj.of.obj.curve.total)
    (h : c ≫ ξ.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase)
    (α : (Scheme.Modules.pullback c).obj A.obj ⟶ A.obj) [IsIso α]
    (hact : (Scheme.Modules.pushforward ξ.obj.of.obj.curve.toBase).map
        ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app A.obj ≫
          (Scheme.Modules.pushforward c).map α) ≫
        (Scheme.Modules.pushforwardComp c ξ.obj.of.obj.curve.toBase).hom.app A.obj ≫
        (Scheme.Modules.pushforwardCongr h).hom.app A.obj =
      𝟙 ((Scheme.Modules.pushforward ξ.obj.of.obj.curve.toBase).obj A.obj)) :
    c = 𝟙 ξ.obj.of.obj.curve.total := by
  subst hA
  exact eq_id_of_fibrewiseVeryAmple_pushforward_action ξ.obj.of.obj.curve _ (3 * d + n - 2 + 1)
    (framedModuli_fiberData Y H hH n d hd S ξ h_deg) c h α hact

end HodgeAtoms
