module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import Hironaka.Scheme.ProjectiveBundle.Affine.BaseChange

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- Formation of the projective bundle commutes with base change: for a morphism of schemes
`f : Y ⟶ X`, a quasi-coherent `𝒪_X`-module `F` and an `𝒪_Y`-module `G` isomorphic to the
pullback `f^* F`, the module `G` is quasi-coherent and `P(G) = Proj_Y (Sym G)` is isomorphic over
`Y` to the fibre product `P(F) ×_X Y`, i.e. the isomorphism followed by the second projection is the
structure morphism of `P(G)` (Stacks, Tags 01O3 and 01OB). -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change"]
theorem HodgeAtoms.projective_bundle_base_change
    {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) [F.IsQuasicoherent]
    (G : Y.Modules) (φ : G ≅ (Scheme.Modules.pullback f).obj F) :
    ∃ hG : G.IsQuasicoherent,
      ∃ e : @Scheme.Modules.projectiveBundle Y G hG ≅ pullback F.projectiveBundleπ f,
        e.hom ≫ pullback.snd F.projectiveBundleπ f =
          @Scheme.Modules.projectiveBundleπ Y G hG := by
  have hG : G.IsQuasicoherent := by
    have hpull : ((Scheme.Modules.pullback f).obj F).IsQuasicoherent := inferInstance
    exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso φ.symm hpull
  refine ⟨hG, ?_⟩
  let _ : G.IsQuasicoherent := hG
  let sections (U : X.Opens) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) :
      Γ(F, U) →ₛₗ[(f.appLE U V h).hom] Γ(G, V) :=
    { toFun := fun m => φ.inv.app V (f.pullbackSectionsLE F U V h m)
      map_add' := fun m n => by rw [map_add, map_add]
      map_smul' := fun r m => by rw [map_smulₛₗ, φ.inv.app_smul] }
  have hSections (U : X.affineOpens) (V : Y.affineOpens)
      (h : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) :
      Submodule.span Γ(Y, (V : Y.Opens)) (Set.range (sections U V h)) = ⊤ ∧
      ∀ (T : Type u) [AddCommGroup T] [Module Γ(Y, (V : Y.Opens)) T]
        (g : Γ(F, (U : X.Opens)) →ₛₗ[(f.appLE U V h).hom] T),
        ∃ g' : Γ(G, (V : Y.Opens)) →ₗ[Γ(Y, (V : Y.Opens))] T,
          ∀ m, g' (sections U V h m) = g m := by
    let R := Γ(X, (U : X.Opens))
    let S := Γ(Y, (V : Y.Opens))
    let ψ : R →+* S := (f.appLE U V h).hom
    let _ : Algebra R S := ψ.toAlgebra
    let _ : Module R Γ(G, (V : Y.Opens)) := Module.compHom _ ψ
    let _ : IsScalarTower R S Γ(G, (V : Y.Opens)) := IsScalarTower.of_compHom _ _ _
    let σ : Γ(F, (U : X.Opens)) →ₗ[R] Γ(G, (V : Y.Opens)) :=
      { toFun := sections U V h
        map_add' := map_add _
        map_smul' := (sections U V h).map_smulₛₗ }
    have hBC : IsBaseChange S σ :=
      f.isBaseChange_app_pullbackSectionsLE_of_isIso F φ.inv U.2 V.2 h
        (fun _ => rfl) σ (fun _ => rfl)
    constructor
    · refine eq_top_iff.mpr fun n _ => hBC.inductionOn n (fun m => ?_)
        (fun s n hn => Submodule.smul_mem _ s hn) (fun _ _ hn hn' => add_mem hn hn')
      exact Submodule.subset_span ⟨m, rfl⟩
    · intro T _ _ g
      let _ : Module R T := Module.compHom T ψ
      let _ : IsScalarTower R S T := IsScalarTower.of_compHom _ _ _
      let gR : Γ(F, (U : X.Opens)) →ₗ[R] T :=
        { toFun := g, map_add' := map_add _, map_smul' := g.map_smulₛₗ }
      exact ⟨hBC.lift gR, hBC.lift_eq gR⟩
  let chartMap (U : X.affineOpens) (V : Y.affineOpens)
      (h : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) :
      (projectiveBundleFunctor G).obj V ⟶ (projectiveBundleFunctor F).obj U :=
    affineProjectiveBundle.mapHom (f.appLE U V h) (sections U V h) (hSections U V h).1
  have hChart (U : X.affineOpens) (V : Y.affineOpens)
      (h : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) :
      IsPullback (chartMap U V h) ((projectiveBundleNatTrans G).app V)
        ((projectiveBundleNatTrans F).app U) (f.resLE U V h) := by
    let iU := (affineOpens_isAffineOpen U).isoSpec
    let iV := (affineOpens_isAffineOpen V).isoSpec
    have hw : Spec.map (f.appLE U V h) ≫ iU.inv = iV.inv ≫ f.resLE U V h := by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact Scheme.Opens.toSpecΓ_SpecMap_appLE f U V h
    have hSpec : IsPullback (Spec.map (f.appLE U V h)) iV.inv iU.inv
        (f.resLE U V h) := IsPullback.of_vert_isIso ⟨hw⟩
    exact (affineProjectiveBundle.isPullback_mapHom _ _ _
      (fun T _ _ g => (hSections U V h).2 T g)).flip.paste_vert hSpec
  have hMapX {U U' : X.affineOpens} (k : U' ≤ U) (V : Y.affineOpens)
      (h : (V : Y.Opens) ≤ f ⁻¹ᵁ (U' : X.Opens)) :
      chartMap U' V h ≫ (projectiveBundleFunctor F).map (homOfLE k) =
        chartMap U V (h.trans (f.preimage_mono k)) := by
    let j : (U' : X.Opens) ⟶ (U : X.Opens) := homOfLE k
    symm
    refine affineProjectiveBundle.mapHom_eq_comp (f.map_appLE h j.op).symm
      (F.restrictionMap k) (sections U' V h) (sections U V _) (fun m => ?_)
      (F.span_range_restrictionMap_eq_top U'.2 U.2 k) (hSections U' V h).1
      (hSections U V _).1
    exact congrArg (φ.inv.app V) (f.pullbackSectionsLE_map F U V _ j h m).symm
  have hMapY (U : X.affineOpens) {V V' : Y.affineOpens} (k : V' ≤ V)
      (h : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) :
      (projectiveBundleFunctor G).map (homOfLE k) ≫ chartMap U V h =
        chartMap U V' ((show (V' : Y.Opens) ≤ (V : Y.Opens) from k).trans h) := by
    let j : (V' : Y.Opens) ⟶ (V : Y.Opens) := homOfLE k
    symm
    refine affineProjectiveBundle.mapHom_eq_comp (f.appLE_map h j.op).symm
      (sections U V h) (G.restrictionMap k) (sections U V' _) (fun m => ?_)
      (hSections U V h).1 (G.span_range_restrictionMap_eq_top V'.2 V.2 k)
      (hSections U V' _).1
    change φ.inv.app V' (f.pullbackSectionsLE F U V' _ m) =
      G.presheaf.map j.op (φ.inv.app V (f.pullbackSectionsLE F U V h m))
    refine (congrArg (φ.inv.app V') ?_).trans
      (PresheafOfModules.naturality_apply φ.inv.val j.op _)
    simp only [Scheme.Hom.pullbackSectionsLE_apply]
    exact ((Scheme.Modules.pullback f).obj F).val.map_comp_apply
      (homOfLE h).op j.op (f.pullbackSections F U m)
  have hCart :
      ∃ a : G.projectiveBundle ⟶ F.projectiveBundle,
        IsPullback a G.projectiveBundleπ F.projectiveBundleπ f := by
    let DX := projectiveBundleGluingData F
    let DY := projectiveBundleGluingData G
    let ιF (U : X.affineOpens) : DX.functor.obj U ⟶ F.projectiveBundle := colimit.ι DX.functor U
    let ιG (V : Y.affineOpens) : DY.functor.obj V ⟶ G.projectiveBundle := colimit.ι DY.functor V
    -- Use affine pairs in which the source open maps into the target open.
    let I := { p : X.affineOpens × Y.affineOpens // (p.2 : Y.Opens) ≤ f ⁻¹ᵁ (p.1 : X.Opens) }
    let U (i : I) : X.affineOpens := i.val.1
    let V (i : I) : Y.affineOpens := i.val.2
    let h (i : I) : (V i : Y.Opens) ≤ f ⁻¹ᵁ (U i : X.Opens) := i.property
    have hRefine (A : X.Opens) (B : Y.Opens) (y : Y) (hy : y ∈ B) (hfy : f y ∈ A) :
        ∃ i : I, y ∈ (V i : Y.Opens) ∧ (U i : X.Opens) ≤ A ∧ (V i : Y.Opens) ≤ B := by
      obtain ⟨W, hW, hyW, hWA⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hfy
      obtain ⟨T, hT, hyT, hTB⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
        (show y ∈ B ⊓ f ⁻¹ᵁ W from ⟨hy, hyW⟩)
      exact ⟨⟨(⟨W, hW⟩, ⟨T, hT⟩), hTB.trans inf_le_right⟩, hyT, hWA, hTB.trans inf_le_left⟩
    have hCover (y : Y) : ∃ i : I, y ∈ (V i : Y.Opens) := by
      obtain ⟨i, hi, _, _⟩ := hRefine ⊤ ⊤ y (by trivial) (by trivial)
      exact ⟨i, hi⟩
    have hRange (W : Y.affineOpens) (p : G.projectiveBundle) :
        p ∈ Set.range (ιG W) ↔ G.projectiveBundleπ p ∈ (W : Y.Opens) := by
      have hpre : G.projectiveBundleπ ⁻¹' Set.range (W : Y.Opens).ι = Set.range (ιG W) :=
        DY.preimage_toBase_eq_range_ι W
      rw [← hpre]
      change G.projectiveBundleπ p ∈ (W : Y.Opens).ι.opensRange ↔ _
      rw [Scheme.Opens.opensRange_ι]
    let C : G.projectiveBundle.OpenCover :=
      { I₀ := I
        X := fun i => DY.functor.obj (V i)
        f := fun i => ιG (V i)
        mem₀ := by
          rw [Scheme.presieve₀_mem_precoverage_iff]
          refine ⟨fun p => ?_, fun i => DY.cover.map_prop (V i)⟩
          obtain ⟨i, hi⟩ := hCover (G.projectiveBundleπ p)
          exact ⟨i, (hRange (V i) p).mpr hi⟩ }
    let arrow {i j : I} (k : i ⟶ j) :
        (show Y.directedAffineCover.I₀ from V i) ⟶ (show Y.directedAffineCover.I₀ from V j) :=
      homOfLE (show V i ≤ V j from k.le.2)
    let trans {i j : I} (k : i ⟶ j) : C.X i ⟶ C.X j := DY.functor.map (arrow k)
    let _ : C.LocallyDirected :=
      { trans := trans
        trans_id := fun i =>
          (congrArg (fun k => DY.functor.map k)
            (show arrow (𝟙 i) = 𝟙 _ from Subsingleton.elim _ _)).trans (DY.functor.map_id _)
        trans_comp := fun k l =>
          (congrArg (fun m => DY.functor.map m)
            (show arrow (k ≫ l) = arrow k ≫ arrow l from Subsingleton.elim _ _)).trans
              (DY.functor.map_comp _ _)
        w := fun k => colimit.w DY.functor (arrow k)
        property_trans := fun k =>
          MorphismProperty.of_isPullback (DY.equifibered (arrow k)).flip
            (Y.directedAffineCover.property_trans (arrow k))
        directed := fun {i j} z => by
          let p₁ := pullback.fst (C.f i) (C.f j)
          let p₂ := pullback.snd (C.f i) (C.f j)
          let p : G.projectiveBundle := (p₁ ≫ C.f i) z
          have hp : p = (p₂ ≫ C.f j) z :=
            congrArg (fun m : pullback (C.f i) (C.f j) ⟶ G.projectiveBundle => m z)
              pullback.condition
          have hi : G.projectiveBundleπ p ∈ (V i : Y.Opens) :=
            (hRange (V i) p).mp ⟨p₁ z, rfl⟩
          have hj : G.projectiveBundleπ p ∈ (V j : Y.Opens) :=
            (hRange (V j) p).mp ⟨p₂ z, hp.symm⟩
          obtain ⟨k, hk, hkU, hkV⟩ := hRefine ((U i : X.Opens) ⊓ (U j : X.Opens))
            ((V i : Y.Opens) ⊓ (V j : Y.Opens)) (G.projectiveBundleπ p)
            ⟨hi, hj⟩ ⟨h i hi, h j hj⟩
          obtain ⟨q, hq⟩ := (hRange (V k) p).mpr hk
          let ki : k ⟶ i := homOfLE (show k ≤ i from
            ⟨hkU.trans inf_le_left, hkV.trans inf_le_left⟩)
          let kj : k ⟶ j := homOfLE (show k ≤ j from
            ⟨hkU.trans inf_le_right, hkV.trans inf_le_right⟩)
          have hki : trans ki ≫ C.f i = C.f k := colimit.w DY.functor (arrow ki)
          have hkj : trans kj ≫ C.f j = C.f k := colimit.w DY.functor (arrow kj)
          let l := pullback.lift (trans ki) (trans kj) (hki.trans hkj.symm)
          have hl : l ≫ p₁ ≫ C.f i = C.f k :=
            (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ C.f i) (pullback.lift_fst _ _ _)).trans hki)
          let _ : IsOpenImmersion (C.f i) := C.map_prop i
          let _ : IsOpenImmersion p₁ :=
            MorphismProperty.pullback_fst (P := @IsOpenImmersion) (C.f i) (C.f j) (C.map_prop j)
          let _ : IsOpenImmersion (p₁ ≫ C.f i) := IsOpenImmersion.comp p₁ (C.f i)
          refine ⟨k, ki, kj, q, (p₁ ≫ C.f i).injective ?_⟩
          exact (Scheme.Hom.comp_apply l (p₁ ≫ C.f i) q).symm.trans
            ((congrArg (fun m : C.X k ⟶ G.projectiveBundle => m q) hl).trans hq) }
    let aLocal (i : I) : C.X i ⟶ F.projectiveBundle :=
      chartMap (U i) (V i) (h i) ≫ ιF (U i)
    have hCompatible {i j : I} (k : i ⟶ j) : C.trans k ≫ aLocal j = aLocal i := by
      have kU : U i ≤ U j := k.le.1
      have kV : V i ≤ V j := k.le.2
      have hMap :
          (projectiveBundleFunctor G).map (homOfLE kV) ≫ chartMap (U j) (V j) (h j) =
            chartMap (U i) (V i) (h i) ≫ (projectiveBundleFunctor F).map (homOfLE kU) :=
        (hMapY _ kV (h j)).trans (hMapX kU _ (h i)).symm
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ιF (U j)) hMap).trans
          ((Category.assoc _ _ _).trans
            (congrArg (chartMap (U i) (V i) (h i) ≫ ·) (colimit.w DX.functor (homOfLE kU)))))
    let a := C.glueMorphismsOfLocallyDirected aLocal hCompatible
    have ha (i : I) : ιG (V i) ≫ a = aLocal i :=
      Scheme.OpenCover.map_glueMorphismsOfLocallyDirected C aLocal hCompatible i
    -- Check the resulting comparison on the corresponding cover of the base.
    let B : Y.OpenCover :=
      { I₀ := I
        X := fun i => (V i : Y.Opens).toScheme
        f := fun i => (V i : Y.Opens).ι
        mem₀ := by
          rw [Scheme.presieve₀_mem_precoverage_iff]
          refine ⟨fun y => ?_, fun i => inferInstanceAs (IsOpenImmersion (V i : Y.Opens).ι)⟩
          obtain ⟨i, hi⟩ := hCover y
          exact ⟨i, ⟨⟨y, hi⟩, rfl⟩⟩ }
    refine ⟨a, (Scheme.isPullback_of_openCover G.projectiveBundleπ a f F.projectiveBundleπ B ?_).flip⟩
    intro i
    change I at i
    have hLocal : IsPullback (aLocal i) (DY.natTrans.app (V i)) F.projectiveBundleπ
        ((V i : Y.Opens).ι ≫ f) := by
      have hp : IsPullback (aLocal i) (DY.natTrans.app (V i)) F.projectiveBundleπ
          (f.resLE (U i) (V i) (h i) ≫ (U i : X.Opens).ι) :=
        (hChart (U i) (V i) (h i)).paste_horiz (DX.isPullback_natTrans_ι_toBase (U i)).flip
      exact (f.resLE_comp_ι (h i)) ▸ hp
    let hV := (DY.isPullback_natTrans_ι_toBase (V i)).flip
    let e := hV.isoPullback
    refine hLocal.flip.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans hV.isoPullback_hom_snd.symm
    · exact (Category.comp_id _).trans ((ha i).symm.trans
        (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ a) hV.isoPullback_hom_fst)).symm))
  obtain ⟨a, ha⟩ := hCart
  exact ⟨ha.isoPullback, ha.isoPullback_hom_snd⟩
end
