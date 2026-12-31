module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.extra_mark_step.of_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.extra_mark_step.pointed_curves
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.extra_mark_step.last_mark_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.extra_mark_step.pullback_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_forgetful_data_over_complex.universal_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_curve_forget_last_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- The universal stable `(r + 1)`-marked curve lives over the total space of the universal stable
`r`-marked curve: that total space is locally of finite presentation over `S` and carries a
universal stable genus-zero curve with `r + 1` marks. -/
theorem exists_universalStableMarkedCurve_succ_total {S : Scheme.{u}} {r : ℕ} (hr : 3 ≤ r)
    (M : Over S) [LocallyOfFinitePresentation M.hom] (U : universalStableMarkedCurve M r) :
    LocallyOfFinitePresentation (U.family.obj.of.obj.curve.toBase ≫ M.hom) ∧
      Nonempty (universalStableMarkedCurve
        (Over.mk (U.family.obj.of.obj.curve.toBase ≫ M.hom)) (r + 1)) := by
  let C : PointedPrestableFamily M.left r := U.family.obj.of.obj.curve
  have hCg : GenusZero C.toBase := U.family.obj.of.property
  have : IsIso (pullback.snd (𝟙 S) M.hom) := pullback_snd_iso_of_left_iso (𝟙 S) M.hom
  have hCs : (⟨C, C.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 M.left) r).IsStableMap :=
    (isStableMap_iff_curve_toBase U.family.obj.of.obj).mp
      (stableMapObjectProperty_prop_iff.mp U.family.property)
  have hlfp : LocallyOfFinitePresentation (C.toBase ≫ M.hom) := inferInstance
  refine ⟨hlfp, ?_⟩
  -- the universal curve pulled back to its own total space, with the diagonal section
  obtain ⟨G₀, q₀, hq₀, hq₀m, hG₀g, hG₀s⟩ :
      ∃ (G₀ : PointedPrestableFamily C.total r) (q₀ : G₀.total ⟶ C.total),
        IsPullback q₀ G₀.toBase C.toBase C.toBase ∧
        (∀ i, G₀.marking i ≫ q₀ = C.toBase ≫ C.marking i) ∧ GenusZero G₀.toBase ∧
        (⟨G₀, G₀.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 C.total) r).IsStableMap :=
    ⟨C.pullback C.toBase, pullback.fst C.toBase C.toBase,
      IsPullback.of_hasPullback C.toBase C.toBase,
      fun i => C.pullback_marking_fst C.toBase i,
      GenusZero.of_isPullback (IsPullback.of_hasPullback C.toBase C.toBase) hCg,
      isStableMap_curve_pullback C hCs C.toBase⟩
  let δ : C.total ⟶ G₀.total := hq₀.lift (𝟙 C.total) (𝟙 C.total) rfl
  have hδf : δ ≫ q₀ = 𝟙 C.total := hq₀.lift_fst _ _ _
  have hδ : δ ≫ G₀.toBase = 𝟙 C.total := hq₀.lift_snd _ _ _
  obtain ⟨D, c₀, hc₀, hDg, hDs, hD₁, hD₂, hDfib⟩ :=
    exists_stableCurve_expansion_lastMark G₀ hG₀g hG₀s δ hδ
  let Z : Over S := Over.mk (C.toBase ≫ M.hom)
  have : IsIso (pullback.snd (𝟙 S) Z.hom) := pullback_snd_iso_of_left_iso (𝟙 S) Z.hom
  let X : MarkedMapObject (𝟙 S) Z.hom (r + 1) :=
    ⟨⟨⟨D, D.toBase ≫ inv (pullback.snd (𝟙 S) Z.hom), by
      rw [Category.assoc, IsIso.inv_hom_id]
      exact Category.comp_id _⟩, hDg⟩⟩
  have hXs : PrestableMap.IsStableMap X.of.obj :=
    (isStableMap_iff_curve_toBase X.of.obj).mpr hDs
  refine nonempty_universalStableMarkedCurve_of_cartesian X hXs (fun T Y hY => ?_)
    (fun T Y hY => ?_)
  all_goals
    have : IsIso (pullback.snd (𝟙 S) T.hom) := pullback_snd_iso_of_left_iso (𝟙 S) T.hom
    obtain ⟨F, hF⟩ : ∃ F : PointedPrestableFamily T.left (r + 1), Y.of.obj.curve = F := ⟨_, rfl⟩
    have hFg : GenusZero F.toBase := hF ▸ Y.of.property
    have hFs : (⟨F, F.toBase, Category.comp_id _⟩ :
        PrestableMap (𝟙 T.left) (r + 1)).IsStableMap := by
      subst hF
      exact (isStableMap_iff_curve_toBase Y.of.obj).mp hY
    rw [hF]
    -- forget the last mark and classify the result
    obtain ⟨G, c, hc, hGg, hGs, hGm, hGfib, hGuniq⟩ := exists_forgetLastMark hr F hFg hFs
    obtain ⟨γ, kG, hkG, hkGm⟩ :
        ∃ (γ : T ⟶ M) (kG : G.total ⟶ C.total),
          IsPullback kG G.toBase C.toBase γ.left ∧
            ∀ i, G.marking i ≫ kG = γ.left ≫ C.marking i := by
      let GY : MarkedMapObject (𝟙 S) T.hom r :=
        ⟨⟨⟨G, G.toBase ≫ inv (pullback.snd (𝟙 S) T.hom), by
          rw [Category.assoc, IsIso.inv_hom_id]
          exact Category.comp_id _⟩, hGg⟩⟩
      have hGY : PrestableMap.IsStableMap GY.of.obj :=
        (isStableMap_iff_curve_toBase GY.of.obj).mpr hGs
      exact universalStableMarkedCurve_exists_cartesian U T GY hGY
    have hGu : ∀ (β γ' : T ⟶ M) (k₁ k₂ : G.total ⟶ C.total),
        IsPullback k₁ G.toBase C.toBase β.left →
        (∀ i, G.marking i ≫ k₁ = β.left ≫ C.marking i) →
        IsPullback k₂ G.toBase C.toBase γ'.left →
        (∀ i, G.marking i ≫ k₂ = γ'.left ≫ C.marking i) → k₁ = k₂ := by
      intro β γ' k₁ k₂ h₁ h₁m h₂ h₂m
      let GY : MarkedMapObject (𝟙 S) T.hom r :=
        ⟨⟨⟨G, G.toBase ≫ inv (pullback.snd (𝟙 S) T.hom), by
          rw [Category.assoc, IsIso.inv_hom_id]
          exact Category.comp_id _⟩, hGg⟩⟩
      have hGY : PrestableMap.IsStableMap GY.of.obj :=
        (isStableMap_iff_curve_toBase GY.of.obj).mpr hGs
      exact (universalStableMarkedCurve_unique_cartesian U T GY hGY β γ' k₁ k₂ h₁ h₁m h₂ h₂m).2
    -- the families given by the point `a` of the total space of the universal curve
    choose Da Ga pD pG ca hca hDa hDam hGa hGam hcp hDag hDas hGag hafib hmk using
      fun a : T.left ⟶ C.total =>
        exists_pullback_lastMark_contraction D G₀ c₀ hc₀ hDfib hD₁ hDg hDs hG₀g a
  · -- existence of the classifying map
    obtain ⟨a, ha_def⟩ : ∃ a : T.left ⟶ C.total, a = F.marking (Fin.last r) ≫ c ≫ kG := ⟨_, rfl⟩
    have ha : a ≫ C.toBase = γ.left := by
      rw [ha_def]
      simp only [Category.assoc]
      rw [hkG.w, reassoc_of% hc, F.marking_comp_toBase_assoc]
    have haa : kG ≫ C.toBase = (G.toBase ≫ a) ≫ C.toBase := by
      rw [Category.assoc, ha]
      exact hkG.w
    let j : G.total ⟶ G₀.total := hq₀.lift kG (G.toBase ≫ a) haa
    have hj₁ : j ≫ q₀ = kG := hq₀.lift_fst _ _ _
    have hj₂ : j ≫ G₀.toBase = G.toBase ≫ a := hq₀.lift_snd _ _ _
    have hj : IsPullback j G.toBase G₀.toBase a := by
      refine IsPullback.of_right ?_ hj₂ hq₀
      rw [hj₁, ha]
      exact hkG
    have hjm : ∀ i, G.marking i ≫ j = a ≫ G₀.marking i := by
      intro i
      apply hq₀.hom_ext
      · rw [Category.assoc, Category.assoc, hj₁, hkGm, hq₀m, reassoc_of% ha]
      · rw [Category.assoc, Category.assoc, hj₂, G.marking_comp_toBase_assoc,
          G₀.marking_comp_toBase, Category.comp_id]
    obtain ⟨eG, heG⟩ := exists_pointedIso_of_isPullback G (Ga a) G₀ a j (pG a) hj (hGa a)
      hjm (hGam a)
    have hinv : eG.inv.hom ≫ eG.hom.hom = 𝟙 _ := congrArg (fun f => f.hom) eG.inv_hom_id
    have : IsIso eG.inv.hom := ⟨eG.hom.hom, hinv, congrArg (fun f => f.hom) eG.hom_inv_id⟩
    have : IsIso eG.hom.hom := ⟨eG.inv.hom, congrArg (fun f => f.hom) eG.hom_inv_id, hinv⟩
    have hc₁ : (ca a ≫ eG.inv.hom) ≫ G.toBase = (Da a).toBase := by
      rw [Category.assoc, eG.inv.hom_comp_toBase, hca a]
    have hfib₁ := isForgottenMarkFiberContraction_postcomp_iso
      (G' := (⟨G, G.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T.left) r))
      (Fin.last r) eG.inv.hom eG.inv.hom_comp_toBase (hafib a) (hρ' := hc₁)
    have hm₁ : ∀ i : Fin r, (Da a).marking i.castSucc ≫ ca a ≫ eG.inv.hom = G.marking i := by
      intro i
      rw [← Category.assoc, hmk a i]
      exact eG.inv.marking_comp_hom i
    have hmid : F.marking (Fin.last r) ≫ c ≫ j = a ≫ δ := by
      apply hq₀.hom_ext
      · simp only [Category.assoc]
        rw [hj₁, hδf, Category.comp_id, ha_def]
      · simp only [Category.assoc]
        rw [hj₂, hδ, Category.comp_id, reassoc_of% hc, F.marking_comp_toBase_assoc]
    have hlast : F.marking (Fin.last r) ≫ c =
        (Da a).marking (Fin.last r) ≫ ca a ≫ eG.inv.hom := by
      rw [← cancel_mono eG.hom.hom]
      simp only [Category.assoc]
      rw [hinv, Category.comp_id]
      apply (hGa a).hom_ext
      · simp only [Category.assoc]
        rw [heG, hmid, hcp a, reassoc_of% (hDam a (Fin.last r)), hD₂]
      · simp only [Category.assoc]
        rw [eG.hom.hom_comp_toBase, hc, F.marking_comp_toBase, hca a,
          (Da a).marking_comp_toBase]
    obtain ⟨e, -⟩ := exists_iso_of_stableCurve_expansion_lastMark F (Da a) G c
      (ca a ≫ eG.inv.hom) hc hc₁ hFg (hDag a) hGg hFs (hDas a) hGfib hfib₁ hGm hm₁ hlast
    have haT : a ≫ Z.hom = T.hom := by
      change a ≫ C.toBase ≫ M.hom = T.hom
      rw [reassoc_of% ha]
      exact Over.w γ
    have hm : IsPullback (e.hom.hom ≫ pD a) F.toBase D.toBase a := by
      have h := (isPullback_hom_of_pointedIso e).paste_horiz (hDa a)
      rw [Category.id_comp] at h
      exact h
    have hmm : ∀ i, F.marking i ≫ e.hom.hom ≫ pD a = a ≫ D.marking i := by
      intro i
      rw [← Category.assoc, e.hom.marking_comp_hom]
      exact hDam a i
    exact ⟨Over.homMk a haT, e.hom.hom ≫ pD a, hm, hmm⟩
  · -- uniqueness of the classifying map
    intro α β k l hk hkm hl hlm
    have det : ∀ (α : T ⟶ Z) (k : F.total ⟶ D.total),
        IsPullback k F.toBase D.toBase α.left → (∀ i, F.marking i ≫ k = α.left ≫ D.marking i) →
        ∃ (e : F ≅ Da α.left) (eG : G ≅ Ga α.left),
          e.hom.hom ≫ pD α.left = k ∧ c ≫ eG.hom.hom = e.hom.hom ≫ ca α.left ∧
          (eG.hom.hom ≫ pG α.left) ≫ q₀ = kG ∧
          α.left = F.marking (Fin.last r) ≫ c ≫ kG := by
      intro α k hk hkm
      obtain ⟨a, ha_def⟩ : ∃ a : T.left ⟶ C.total, a = α.left := ⟨_, rfl⟩
      rw [← ha_def] at hk hkm ⊢
      obtain ⟨e, he⟩ := exists_pointedIso_of_isPullback F (Da a) D a k (pD a) hk (hDa a)
        hkm (hDam a)
      have : IsIso e.hom.hom :=
        ⟨e.inv.hom, congrArg (fun f => f.hom) e.hom_inv_id,
          congrArg (fun f => f.hom) e.inv_hom_id⟩
      have hbase : (e.hom.hom ≫ ca a) ≫ (Ga a).toBase = F.toBase := by
        rw [Category.assoc, hca a, e.hom.hom_comp_toBase]
      have hmarks : ∀ i : Fin r, F.marking i.castSucc ≫ e.hom.hom ≫ ca a = (Ga a).marking i := by
        intro i
        rw [← Category.assoc, e.hom.marking_comp_hom]
        exact hmk a i
      have hfib := isForgottenMarkFiberContraction_precomp_iso
        (F := (⟨F, F.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T.left) (r + 1)))
        (F' := (⟨Da a, (Da a).toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T.left) (r + 1)))
        (Fin.last r) e.hom.hom e.hom.hom_comp_toBase (fun i => e.hom.marking_comp_hom i)
        e.hom.hom_comp_toBase (hafib a) (hρ := hbase)
      obtain ⟨eG, heG, -⟩ := hGuniq (Ga a) (e.hom.hom ≫ ca a) hbase (hGag a) hmarks hfib
      have hj : IsPullback (eG.hom.hom ≫ pG a) G.toBase G₀.toBase a := by
        have h := (isPullback_hom_of_pointedIso eG).paste_horiz (hGa a)
        rw [Category.id_comp] at h
        exact h
      have hj' : IsPullback ((eG.hom.hom ≫ pG a) ≫ q₀) G.toBase C.toBase (a ≫ C.toBase) :=
        hj.paste_horiz hq₀
      have haT : (a ≫ C.toBase) ≫ M.hom = T.hom := by
        rw [Category.assoc, ha_def]
        exact Over.w α
      let β : T ⟶ M := Over.homMk (a ≫ C.toBase) haT
      have hj'm : ∀ i, G.marking i ≫ (eG.hom.hom ≫ pG a) ≫ q₀ = β.left ≫ C.marking i := by
        intro i
        change G.marking i ≫ (eG.hom.hom ≫ pG a) ≫ q₀ = (a ≫ C.toBase) ≫ C.marking i
        simp only [Category.assoc]
        rw [← Category.assoc (G.marking i), eG.hom.marking_comp_hom, reassoc_of% (hGam a i),
          hq₀m]
      have huniq : (eG.hom.hom ≫ pG a) ≫ q₀ = kG := hGu β γ _ kG hj' hj'm hkG hkGm
      refine ⟨e, eG, he, heG, huniq, ?_⟩
      have h₁ : c ≫ kG = k ≫ c₀ ≫ q₀ := by
        rw [← huniq]
        simp only [Category.assoc]
        rw [reassoc_of% heG, reassoc_of% (hcp a), reassoc_of% he]
      rw [h₁, reassoc_of% (hkm (Fin.last r)), reassoc_of% hD₂, hδf]
      exact (Category.comp_id a).symm
    obtain ⟨e, eG, he, hcomm, hj, hα⟩ := det α k hk hkm
    obtain ⟨-, -, -, -, -, hβ⟩ := det β l hl hlm
    have hαβ : α = β := Over.OverMorphism.ext (hα.trans hβ.symm)
    subst β
    obtain ⟨e', eG', he', hcomm', hj', -⟩ := det α l hl hlm
    refine ⟨rfl, ?_⟩
    have heGG : eG.hom.hom = eG'.hom.hom := by
      have hw : ∀ x : G ≅ Ga α.left,
          (x.hom.hom ≫ pG α.left) ≫ G₀.toBase = G.toBase ≫ α.left := fun x =>
        (Category.assoc _ _ _).trans ((congrArg (x.hom.hom ≫ ·) (hGa α.left).w).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ α.left) x.hom.hom_comp_toBase)))
      apply (hGa α.left).hom_ext
      · apply hq₀.hom_ext
        · exact hj.trans hj'.symm
        · exact (hw eG).trans (hw eG').symm
      · exact eG.hom.hom_comp_toBase.trans eG'.hom.hom_comp_toBase.symm
    -- the two identifications differ by an automorphism over the contraction
    have haut : e ≪≫ e'.symm = Iso.refl F := by
      have hee : (e ≪≫ e'.symm).hom.hom ≫ e'.hom.hom = e.hom.hom := by
        change (e.hom.hom ≫ e'.inv.hom) ≫ e'.hom.hom = e.hom.hom
        have h : e'.inv.hom ≫ e'.hom.hom = 𝟙 _ := congrArg (fun f => f.hom) e'.inv_hom_id
        exact (Category.assoc _ _ _).trans
          ((congrArg (e.hom.hom ≫ ·) h).trans (Category.comp_id _))
      have hover : (e ≪≫ e'.symm).hom.hom ≫ c = c := by
        have : IsIso eG.hom.hom :=
          ⟨eG.inv.hom, congrArg (fun f => f.hom) eG.hom_inv_id,
            congrArg (fun f => f.hom) eG.inv_hom_id⟩
        have h : ((e ≪≫ e'.symm).hom.hom ≫ c) ≫ eG.hom.hom = c ≫ eG.hom.hom :=
          (Category.assoc _ _ _).trans
            ((congrArg ((e ≪≫ e'.symm).hom.hom ≫ ·)
                ((congrArg (c ≫ ·) heGG).trans hcomm')).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ ca α.left) hee).trans hcomm.symm)))
        exact (cancel_mono eG.hom.hom).mp h
      exact pointedIso_eq_refl_of_comp_lastMark_contraction F G c hc hFg hGg hGfib _ hover
    have hee' : e = e' := by
      have h := congrArg (fun f => f ≪≫ e') haut
      simpa using h
    rw [← he, ← he', hee']

end HodgeAtoms.Stack
