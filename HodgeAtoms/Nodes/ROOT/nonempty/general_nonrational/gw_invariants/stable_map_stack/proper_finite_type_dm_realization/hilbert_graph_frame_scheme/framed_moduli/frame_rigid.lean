module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import Mathlib.Basic.Complex.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.data_leaf3

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.HilbertGraph

/-- An automorphism of a degree-`d` stable map whose curve automorphism preserves a frame of the
pushforward of its polarization is the identity. -/
theorem iso_eq_refl_of_frame
    (Y : Over (Spec (.of ℂ)))
    (H : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of ℂ)),
      letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
      IsVeryAmple K (Limits.pullback Y.hom s)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H))
    (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    (S : Over (Spec (.of ℂ)))
    (v : Stack.MarkedMapObject Y.hom S.hom n)
    (v_stable : PrestableMap.IsStableMap v.of.obj)
    (v_deg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let C_s := Limits.pullback v.of.obj.curve.toBase s
      let p_C : C_s ⟶ v.of.obj.curve.total := Limits.pullback.fst v.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd v.of.obj.curve.toBase s⟩
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (p_C ≫ (v.of.obj.map ≫ Limits.pullback.fst _ _))).obj H) = (d : ℤ))
    (A : InvertibleSheaf v.of.obj.curve.total)
    (hA : A = stableMapPolarization v.of.obj.curve
      (v.of.obj.map ≫ Limits.pullback.fst _ _) H)
    {F : S.left.Modules}
    (φ : F ≅ (Scheme.Modules.pushforward v.of.obj.curve.toBase).obj A.obj)
    (iso_v : v ≅ v)
    (c : v.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (hc : c = iso_v.inv.iso.hom.hom.curve.hom)
    (hc_base : c ≫ v.of.obj.curve.toBase = v.of.obj.curve.toBase)
    (θ : (Scheme.Modules.pullback c).obj A.obj ≅ A.obj)
    (h : φ.hom ≫ (Scheme.Modules.pushforward v.of.obj.curve.toBase).map
          ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app A.obj ≫
            (Scheme.Modules.pushforward c).map θ.hom) ≫
        (Scheme.Modules.pushforwardComp c v.of.obj.curve.toBase).hom.app A.obj ≫
        (Scheme.Modules.pushforwardCongr hc_base).hom.app A.obj = φ.hom) :
    iso_v = Iso.refl v := by
  have : IsIso φ.hom := Iso.isIso_hom φ
  have hact := (cancel_epi φ.hom).mp (h.trans (Category.comp_id φ.hom).symm)
  have : IsIso θ.hom := Iso.isIso_hom θ
  have hid : c = 𝟙 v.of.obj.curve.total :=
    framedModuli_eq_id_of_pushforward_action Y H hH n d hd S ⟨v, v_stable⟩ v_deg A hA c hc_base
      θ.hom hact
  have hmcurve : iso_v.inv.iso.hom.hom.curve = 𝟙 v.of.obj.curve :=
    PointedPrestableFamily.hom_ext (hc.symm.trans hid)
  have hm : iso_v.inv.iso.hom.hom = 𝟙 v.of.obj := PrestableMap.hom_ext hmcurve
  have h1 : iso_v.inv.iso.hom = 𝟙 _ := ObjectProperty.hom_ext _ hm
  have h2 : iso_v.inv = 𝟙 v := CategoryTheory.Core.hom_ext h1
  have h3 : iso_v.hom = 𝟙 v := by
    have h4 := iso_v.inv_hom_id
    rw [h2, Category.id_comp] at h4
    exact h4
  exact Iso.ext h3

/-- The action of a morphism of curves over the base on a section of the pushforward is pullback
of the section followed by the comparison map. -/
theorem frameAction_app {CP C S : Scheme.{0}} {πP : CP ⟶ S} {π : C ⟶ S}
    (c : C ⟶ CP) (hb : c ≫ πP = π) {AP : CP.Modules} {A : C.Modules}
    (θ : (Scheme.Modules.pullback c).obj AP ⟶ A) (U : S.Opens) (s : Γ(AP, πP ⁻¹ᵁ U))
    (e : π ⁻¹ᵁ U ≤ c ⁻¹ᵁ (πP ⁻¹ᵁ U)) :
    (Scheme.Modules.Hom.app (X := S)
      ((Scheme.Modules.pushforward πP).map
          ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app AP ≫
            (Scheme.Modules.pushforward c).map θ) ≫
        (Scheme.Modules.pushforwardComp c πP).hom.app A ≫
        (Scheme.Modules.pushforwardCongr hb).hom.app A) U) s =
      (Scheme.Modules.Hom.app (X := C) θ (π ⁻¹ᵁ U)) (c.pullbackSectionsLE AP _ _ e s) := by
  subst hb
  change (A.presheaf.map (𝟙 (Opposite.op ((c ≫ πP) ⁻¹ᵁ U))))
      ((Scheme.Modules.Hom.app (X := C) θ (c ⁻¹ᵁ πP ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app AP).app (πP ⁻¹ᵁ U) s)) =
    (Scheme.Modules.Hom.app (X := C) θ ((c ≫ πP) ⁻¹ᵁ U)) (c.pullbackSectionsLE AP _ _ e s)
  rw [A.presheaf.map_id]
  change (Scheme.Modules.Hom.app (X := C) θ (c ⁻¹ᵁ πP ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app AP).app (πP ⁻¹ᵁ U) s) = _
  exact congrArg (Scheme.Modules.Hom.app θ _)
    ((Scheme.Hom.pullbackSections_apply c AP _ s).symm.trans
      (Scheme.Hom.pullbackSectionsLE_self c AP _ s).symm)

/-- Two isomorphisms of stable maps that carry one frame to the same frame are equal. -/
theorem eq_of_frame_compat
    (Y : Over (Spec (.of ℂ)))
    (H : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of ℂ)),
      letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
      IsVeryAmple K (Limits.pullback Y.hom s)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H))
    (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    (S : Over (Spec (.of ℂ)))
    (v : Stack.MarkedMapObject Y.hom S.hom n)
    (v_stable : PrestableMap.IsStableMap v.of.obj)
    (v_deg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let C_s := Limits.pullback v.of.obj.curve.toBase s
      let p_C : C_s ⟶ v.of.obj.curve.total := Limits.pullback.fst v.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd v.of.obj.curve.toBase s⟩
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (p_C ≫ (v.of.obj.map ≫ Limits.pullback.fst _ _))).obj H) = (d : ℤ))
    (A : InvertibleSheaf v.of.obj.curve.total)
    (hA : A = stableMapPolarization v.of.obj.curve
      (v.of.obj.map ≫ Limits.pullback.fst _ _) H)
    {F : S.left.Modules}
    (φ : F ≅ (Scheme.Modules.pushforward v.of.obj.curve.toBase).obj A.obj)
    (u : Stack.MarkedMapObject Y.hom S.hom n)
    (AP : u.of.obj.curve.total.Modules)
    (ψ : F ⟶ (Scheme.Modules.pushforward u.of.obj.curve.toBase).obj AP)
    (iso₁ iso₂ : u ≅ v)
    (c₁ c₂ : v.of.obj.curve.total ⟶ u.of.obj.curve.total)
    (hc₁ : c₁ = iso₁.inv.iso.hom.hom.curve.hom)
    (hc₂ : c₂ = iso₂.inv.iso.hom.hom.curve.hom)
    (hb₁ : c₁ ≫ u.of.obj.curve.toBase = v.of.obj.curve.toBase)
    (hb₂ : c₂ ≫ u.of.obj.curve.toBase = v.of.obj.curve.toBase)
    (θ₁ : (Scheme.Modules.pullback c₁).obj AP ≅ A.obj)
    (θ₂ : (Scheme.Modules.pullback c₂).obj AP ≅ A.obj)
    (h₁ : ψ ≫ (Scheme.Modules.pushforward u.of.obj.curve.toBase).map
          ((Scheme.Modules.pullbackPushforwardAdjunction c₁).unit.app AP ≫
            (Scheme.Modules.pushforward c₁).map θ₁.hom) ≫
        (Scheme.Modules.pushforwardComp c₁ u.of.obj.curve.toBase).hom.app A.obj ≫
        (Scheme.Modules.pushforwardCongr hb₁).hom.app A.obj = φ.hom)
    (h₂ : ψ ≫ (Scheme.Modules.pushforward u.of.obj.curve.toBase).map
          ((Scheme.Modules.pullbackPushforwardAdjunction c₂).unit.app AP ≫
            (Scheme.Modules.pushforward c₂).map θ₂.hom) ≫
        (Scheme.Modules.pushforwardComp c₂ u.of.obj.curve.toBase).hom.app A.obj ≫
        (Scheme.Modules.pushforwardCongr hb₂).hom.app A.obj = φ.hom) :
    iso₁ = iso₂ := by
  let w : v ≅ v := iso₁.symm ≪≫ iso₂
  let c : v.of.obj.curve.total ⟶ v.of.obj.curve.total := w.inv.iso.hom.hom.curve.hom
  have hwinv : w.inv = iso₂.inv ≫ iso₁.hom := rfl
  have hc : c = c₂ ≫ iso₁.hom.iso.hom.hom.curve.hom := by
    rw [hc₂]
    rfl
  have h11 : iso₁.hom.iso.hom.hom.curve.hom ≫ c₁ = 𝟙 u.of.obj.curve.total := by
    have h := congrArg (fun m : u ⟶ u => m.iso.hom.hom.curve.hom) iso₁.hom_inv_id
    rw [hc₁]
    exact h
  have h12 : c₁ ≫ iso₁.hom.iso.hom.hom.curve.hom = 𝟙 v.of.obj.curve.total := by
    have h := congrArg (fun m : v ⟶ v => m.iso.hom.hom.curve.hom) iso₁.inv_hom_id
    rw [hc₁]
    exact h
  have hcc : c ≫ c₁ = c₂ := by
    rw [hc, Category.assoc, h11, Category.comp_id]
  have step1 : iso₁.hom.iso.hom.hom.curve.hom ≫ v.of.obj.curve.toBase =
      u.of.obj.curve.toBase := by
    rw [← hb₁, ← Category.assoc, h11, Category.id_comp]
  have hcbase : c ≫ v.of.obj.curve.toBase = v.of.obj.curve.toBase := by
    calc c ≫ v.of.obj.curve.toBase
        = c₂ ≫ (iso₁.hom.iso.hom.hom.curve.hom ≫ v.of.obj.curve.toBase) := by
          rw [hc, Category.assoc]
      _ = c₂ ≫ u.of.obj.curve.toBase := congrArg _ step1
      _ = v.of.obj.curve.toBase := hb₂
  let θ : (Scheme.Modules.pullback c).obj A.obj ≅ A.obj :=
    (Scheme.Modules.pullback c).mapIso θ₁.symm ≪≫
      (Scheme.Modules.pullbackComp c c₁).app AP ≪≫
      (Scheme.Modules.pullbackCongr hcc).app AP ≪≫ θ₂
  have key : ((Scheme.Modules.pushforward u.of.obj.curve.toBase).map
          ((Scheme.Modules.pullbackPushforwardAdjunction c₁).unit.app AP ≫
            (Scheme.Modules.pushforward c₁).map θ₁.hom) ≫
        (Scheme.Modules.pushforwardComp c₁ u.of.obj.curve.toBase).hom.app A.obj ≫
        (Scheme.Modules.pushforwardCongr hb₁).hom.app A.obj) ≫
      ((Scheme.Modules.pushforward v.of.obj.curve.toBase).map
          ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app A.obj ≫
            (Scheme.Modules.pushforward c).map θ.hom) ≫
        (Scheme.Modules.pushforwardComp c v.of.obj.curve.toBase).hom.app A.obj ≫
        (Scheme.Modules.pushforwardCongr hcbase).hom.app A.obj) =
      (Scheme.Modules.pushforward u.of.obj.curve.toBase).map
          ((Scheme.Modules.pullbackPushforwardAdjunction c₂).unit.app AP ≫
            (Scheme.Modules.pushforward c₂).map θ₂.hom) ≫
        (Scheme.Modules.pushforwardComp c₂ u.of.obj.curve.toBase).hom.app A.obj ≫
        (Scheme.Modules.pushforwardCongr hb₂).hom.app A.obj := by
    refine Scheme.Modules.hom_ext _ _ fun U => ?_
    ext s
    have e₁ : v.of.obj.curve.toBase ⁻¹ᵁ U ≤ c₁ ⁻¹ᵁ (u.of.obj.curve.toBase ⁻¹ᵁ U) := by
      rw [← hb₁]
      exact le_rfl
    have e₂ : v.of.obj.curve.toBase ⁻¹ᵁ U ≤ c₂ ⁻¹ᵁ (u.of.obj.curve.toBase ⁻¹ᵁ U) := by
      rw [← hb₂]
      exact le_rfl
    have e : v.of.obj.curve.toBase ⁻¹ᵁ U ≤ c ⁻¹ᵁ (v.of.obj.curve.toBase ⁻¹ᵁ U) := by
      conv_lhs => rw [← hcbase]
      exact le_rfl
    have hsplit : (Scheme.Modules.Hom.app
        (((Scheme.Modules.pushforward u.of.obj.curve.toBase).map
            ((Scheme.Modules.pullbackPushforwardAdjunction c₁).unit.app AP ≫
              (Scheme.Modules.pushforward c₁).map θ₁.hom) ≫
          (Scheme.Modules.pushforwardComp c₁ u.of.obj.curve.toBase).hom.app A.obj ≫
          (Scheme.Modules.pushforwardCongr hb₁).hom.app A.obj) ≫
        ((Scheme.Modules.pushforward v.of.obj.curve.toBase).map
            ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app A.obj ≫
              (Scheme.Modules.pushforward c).map θ.hom) ≫
          (Scheme.Modules.pushforwardComp c v.of.obj.curve.toBase).hom.app A.obj ≫
          (Scheme.Modules.pushforwardCongr hcbase).hom.app A.obj)) U) s =
      (Scheme.Modules.Hom.app
        ((Scheme.Modules.pushforward v.of.obj.curve.toBase).map
            ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app A.obj ≫
              (Scheme.Modules.pushforward c).map θ.hom) ≫
          (Scheme.Modules.pushforwardComp c v.of.obj.curve.toBase).hom.app A.obj ≫
          (Scheme.Modules.pushforwardCongr hcbase).hom.app A.obj) U)
        ((Scheme.Modules.Hom.app
          ((Scheme.Modules.pushforward u.of.obj.curve.toBase).map
              ((Scheme.Modules.pullbackPushforwardAdjunction c₁).unit.app AP ≫
                (Scheme.Modules.pushforward c₁).map θ₁.hom) ≫
            (Scheme.Modules.pushforwardComp c₁ u.of.obj.curve.toBase).hom.app A.obj ≫
            (Scheme.Modules.pushforwardCongr hb₁).hom.app A.obj) U) s) := by
      rw [Scheme.Modules.Hom.comp_app]
      exact AddCommGrpCat.comp_apply _ _ _
    rw [hsplit, frameAction_app c₁ hb₁ θ₁.hom U s e₁,
      frameAction_app c hcbase θ.hom U _ e, frameAction_app c₂ hb₂ θ₂.hom U s e₂]
    have hnat : c.pullbackSectionsLE A.obj (v.of.obj.curve.toBase ⁻¹ᵁ U)
        (v.of.obj.curve.toBase ⁻¹ᵁ U) e
        ((Scheme.Modules.Hom.app θ₁.hom (v.of.obj.curve.toBase ⁻¹ᵁ U))
          (c₁.pullbackSectionsLE AP _ _ e₁ s)) =
      ((Scheme.Modules.pullback c).map θ₁.hom).app (v.of.obj.curve.toBase ⁻¹ᵁ U)
        (c.pullbackSectionsLE ((Scheme.Modules.pullback c₁).obj AP) _ _ e
          (c₁.pullbackSectionsLE AP _ _ e₁ s)) :=
      (Scheme.Hom.pullbackSectionsLE_naturality c ((Scheme.Modules.pullback c₁).obj AP) _ _ e
        θ₁.hom _).symm
    rw [hnat]
    have hθ : θ.hom = ((Scheme.Modules.pullback c).mapIso θ₁.symm).hom ≫
        (Scheme.Modules.pullbackComp c c₁).hom.app AP ≫
        (Scheme.Modules.pullbackCongr hcc).hom.app AP ≫ θ₂.hom := rfl
    rw [hθ, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      Functor.mapIso_hom, Iso.symm_hom,
      AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply]
    have hinv' : ((Scheme.Modules.pullback c).map θ₁.inv).app (v.of.obj.curve.toBase ⁻¹ᵁ U)
        (((Scheme.Modules.pullback c).map θ₁.hom).app (v.of.obj.curve.toBase ⁻¹ᵁ U)
          (c.pullbackSectionsLE ((Scheme.Modules.pullback c₁).obj AP) _ _ e
            (c₁.pullbackSectionsLE AP _ _ e₁ s))) =
        c.pullbackSectionsLE ((Scheme.Modules.pullback c₁).obj AP) _ _ e
          (c₁.pullbackSectionsLE AP _ _ e₁ s) := by
      have h1 : ((Scheme.Modules.pullback c).map θ₁.inv).app (v.of.obj.curve.toBase ⁻¹ᵁ U)
          (((Scheme.Modules.pullback c).map θ₁.hom).app (v.of.obj.curve.toBase ⁻¹ᵁ U)
            (c.pullbackSectionsLE ((Scheme.Modules.pullback c₁).obj AP) _ _ e
              (c₁.pullbackSectionsLE AP _ _ e₁ s))) =
          (((Scheme.Modules.pullback c).map θ₁.hom).app (v.of.obj.curve.toBase ⁻¹ᵁ U) ≫
            ((Scheme.Modules.pullback c).map θ₁.inv).app
              (v.of.obj.curve.toBase ⁻¹ᵁ U))
            (c.pullbackSectionsLE ((Scheme.Modules.pullback c₁).obj AP) _ _ e
              (c₁.pullbackSectionsLE AP _ _ e₁ s)) :=
        (AddCommGrpCat.comp_apply _ _ _).symm
      have h2 : (((Scheme.Modules.pullback c).map θ₁.hom).app (v.of.obj.curve.toBase ⁻¹ᵁ U) ≫
            ((Scheme.Modules.pullback c).map θ₁.inv).app (v.of.obj.curve.toBase ⁻¹ᵁ U))
            (c.pullbackSectionsLE ((Scheme.Modules.pullback c₁).obj AP) _ _ e
              (c₁.pullbackSectionsLE AP _ _ e₁ s)) =
          c.pullbackSectionsLE ((Scheme.Modules.pullback c₁).obj AP) _ _ e
            (c₁.pullbackSectionsLE AP _ _ e₁ s) := by
        rw [← Scheme.Modules.Hom.comp_app, ← CategoryTheory.Functor.map_comp, θ₁.hom_inv_id,
          CategoryTheory.Functor.map_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
      exact h1.trans h2
    rw [hinv']
    have hle : v.of.obj.curve.toBase ⁻¹ᵁ U ≤
        (c ≫ c₁) ⁻¹ᵁ (u.of.obj.curve.toBase ⁻¹ᵁ U) := by
      rw [Scheme.Hom.comp_preimage]
      exact e.trans (Set.preimage_mono e₁)
    have hcomp : ((Scheme.Modules.pullbackComp c c₁).hom.app AP).app
        (v.of.obj.curve.toBase ⁻¹ᵁ U)
        (c.pullbackSectionsLE ((Scheme.Modules.pullback c₁).obj AP) _ _ e
          (c₁.pullbackSectionsLE AP _ _ e₁ s)) =
        (c ≫ c₁).pullbackSectionsLE AP _ _ hle s :=
      Scheme.Hom.pullbackSectionsLE_comp_hom c₁ AP _ c _ e₁ e s
    have hcongr : ((Scheme.Modules.pullbackCongr hcc).hom.app AP).app
        (v.of.obj.curve.toBase ⁻¹ᵁ U)
        ((c ≫ c₁).pullbackSectionsLE AP _ _ hle s) =
        c₂.pullbackSectionsLE AP _ _ e₂ s :=
      Scheme.Hom.pullbackSectionsLE_congr (c ≫ c₁) AP _ _ hle hcc s
    exact (congrArg (fun y => (Scheme.Modules.Hom.app θ₂.hom
      (v.of.obj.curve.toBase ⁻¹ᵁ U))
        ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr hcc).hom.app AP)
          (v.of.obj.curve.toBase ⁻¹ᵁ U)) y)) hcomp).trans
      (congrArg (Scheme.Modules.Hom.app θ₂.hom _) hcongr)
  have h3 : φ.hom ≫ (Scheme.Modules.pushforward v.of.obj.curve.toBase).map
          ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app A.obj ≫
            (Scheme.Modules.pushforward c).map θ.hom) ≫
        (Scheme.Modules.pushforwardComp c v.of.obj.curve.toBase).hom.app A.obj ≫
        (Scheme.Modules.pushforwardCongr hcbase).hom.app A.obj = φ.hom :=
    (congrArg (fun z => z ≫ _) h₁.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun z => ψ ≫ z) key).trans h₂))
  have hw : w = Iso.refl v :=
    iso_eq_refl_of_frame Y H hH n d hd S v v_stable v_deg A hA φ w c rfl hcbase θ h3
  have h4 : iso₁ ≪≫ w = iso₁ ≪≫ Iso.refl v := by rw [hw]
  rw [Iso.self_symm_id_assoc, Iso.trans_refl] at h4
  exact h4.symm

end HodgeAtoms.HilbertGraph
