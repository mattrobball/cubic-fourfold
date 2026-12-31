module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.atlas_frame_vector
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.pullback_basis
import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points.api
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite TauCeti.AlgebraicGeometry
open scoped BigOperators Classical

namespace HodgeAtoms

/-- Local continuous coordinates of an algebraic line in a pulled-back bundle,
nonzero on every fiber and compatible on all chart overlaps. -/
theorem qrrFlowSublineFrames
    (Y Z : Over (Spec ↧ℂ)) (f : Y ⟶ Z) (r : ℕ)
    (E : FiniteLocallyFreeSheaf.FixedRank Z.left r)
    (L : InvertibleSheaf Y.left)
    (ι : L.obj ⟶ (Scheme.Modules.pullback f.left).obj E.obj.obj)
    (hι : ∀ x : ComplexPoint Y, Mono ((Scheme.Modules.pullback x.left).map ι))
    (a : TopologicalVectorBundleOnPointsAtlas Z r E.obj.obj) :
    let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
    let Λ := topologicalLineBundleOnPoints Y L.obj t
    let V := topologicalVectorBundleOnPoints Z r E a
    let g := Point.continuousMap f
    ∃ v : t.I → a.I → ComplexPoint Y → Fin r → ℂ,
      (∀ i j, ContinuousOn (v i j) (Λ.baseSet i ∩ g ⁻¹' V.baseSet j)) ∧
      (∀ i j x, x ∈ Λ.baseSet i → g x ∈ V.baseSet j → v i j x ≠ 0) ∧
      ∀ i i' j j' x, x ∈ Λ.baseSet i → x ∈ Λ.baseSet i' → g x ∈ V.baseSet j →
        g x ∈ V.baseSet j' →
        V.coordChange j j' (g x) (v i j x) = Λ.coordChange i i' x (1 : ℂ) • v i' j' x := by
  intro t Λ V g
  have hu : ∀ x : ComplexPoint Y, (g x).underlying = f.left x.underlying := fun x => rfl
  -- the frame equation
  let gen : (i : t.I) → (W : Y.left.Opens) → W ≤ t.X i → Γ(L.obj, W) := fun i W h =>
    L.obj.presheaf.map (homOfLE h).op (Scheme.Modules.trivializationGenerator L.obj (t.iso i))
  let e : (j : a.I) → (W : Y.left.Opens) → (U : Z.left.Opens) → U ≤ a.X j →
      W ≤ f.left ⁻¹ᵁ U → Fin r → Γ((Scheme.Modules.pullback f.left).obj E.obj.obj, W) :=
    fun j W U hUa hWU k =>
      Scheme.Hom.pullbackSectionsLE f.left E.obj.obj U W hWU (atlasFrameVector a j hUa k)
  have hbasis : ∀ (j : a.I) (W : Y.left.Opens) (U : Z.left.Opens) (_ : IsAffineOpen W)
      (_ : IsAffineOpen U) (hUa : U ≤ a.X j) (hWU : W ≤ f.left ⁻¹ᵁ U),
      ∃ b : Module.Basis (Fin r) Γ(Y.left, W)
          Γ((Scheme.Modules.pullback f.left).obj E.obj.obj, W),
        ∀ k, b k = e j W U hUa hWU k := by
    intro j W U hW hU hUa hWU
    obtain ⟨b, hb⟩ := exists_basis_atlasFrameVector a j hUa
    obtain ⟨b', hb'⟩ := exists_basis_pullbackSectionsLE f.left E.obj.obj hU hW hWU b
    exact ⟨b', fun k => by rw [hb', hb]⟩
  have huniq : ∀ (j : a.I) (W : Y.left.Opens) (U : Z.left.Opens) (_ : IsAffineOpen W)
      (_ : IsAffineOpen U) (hUa : U ≤ a.X j) (hWU : W ≤ f.left ⁻¹ᵁ U)
      (s s' : Fin r → Γ(Y.left, W)),
      ∑ k, s k • e j W U hUa hWU k = ∑ k, s' k • e j W U hUa hWU k → s = s' := by
    intro j W U hW hU hUa hWU s s' h
    obtain ⟨b, hb⟩ := hbasis j W U hW hU hUa hWU
    simp only [← hb] at h
    funext k
    have h0 : ∑ k, (s k - s' k) • b k = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 b.linearIndependent _ h0 k)
  -- restriction of the frame equation
  have he_res : ∀ (j : a.I) (W W' : Y.left.Opens) (U U' : Z.left.Opens) (hUa : U ≤ a.X j)
      (hWU : W ≤ f.left ⁻¹ᵁ U) (hW : W' ≤ W) (hU : U' ≤ U) (hW'U' : W' ≤ f.left ⁻¹ᵁ U')
      (k : Fin r),
      ((Scheme.Modules.pullback f.left).obj E.obj.obj).presheaf.map (homOfLE hW).op
          (e j W U hUa hWU k) =
        e j W' U' (hU.trans hUa) hW'U' k := by
    intro j W W' U U' hUa hWU hW hU hW'U' k
    change ((Scheme.Modules.pullback f.left).obj E.obj.obj).presheaf.map (homOfLE hW).op
        (Scheme.Hom.pullbackSectionsLE f.left E.obj.obj U W hWU (atlasFrameVector a j hUa k)) =
      Scheme.Hom.pullbackSectionsLE f.left E.obj.obj U' W' hW'U'
        (atlasFrameVector a j (hU.trans hUa) k)
    rw [Scheme.Hom.presheaf_map_pullbackSectionsLE, ← atlasFrameVector_restrict a j hUa hU k,
      Scheme.Hom.pullbackSectionsLE_map]
  have hgen_res : ∀ (i : t.I) (W W' : Y.left.Opens) (h : W ≤ t.X i) (hW : W' ≤ W),
      L.obj.presheaf.map (homOfLE hW).op (gen i W h) = gen i W' (hW.trans h) := by
    intro i W W' h hW
    change L.obj.presheaf.map (homOfLE hW).op (L.obj.presheaf.map (homOfLE h).op
      (Scheme.Modules.trivializationGenerator L.obj (t.iso i))) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have hres : ∀ (i : t.I) (j : a.I) (W W' : Y.left.Opens) (U U' : Z.left.Opens)
      (hWt : W ≤ t.X i) (hUa : U ≤ a.X j) (hWU : W ≤ f.left ⁻¹ᵁ U) (hW : W' ≤ W)
      (hU : U' ≤ U) (hW'U' : W' ≤ f.left ⁻¹ᵁ U') (s : Fin r → Γ(Y.left, W)),
      ι.app W (gen i W hWt) = ∑ k, s k • e j W U hUa hWU k →
      ι.app W' (gen i W' (hW.trans hWt)) =
        ∑ k, Y.left.presheaf.map (homOfLE hW).op (s k) • e j W' U' (hU.trans hUa) hW'U' k := by
    intro i j W W' U U' hWt hUa hWU hW hU hW'U' s h
    have h1 := congrArg
      (((Scheme.Modules.pullback f.left).obj E.obj.obj).presheaf.map (homOfLE hW).op) h
    have h2 : ((Scheme.Modules.pullback f.left).obj E.obj.obj).presheaf.map (homOfLE hW).op
        (ι.app W (gen i W hWt)) = ι.app W' (gen i W' (hW.trans hWt)) := by
      rw [← hgen_res i W W' hWt hW]
      exact (PresheafOfModules.naturality_apply ι.val (homOfLE hW).op (gen i W hWt)).symm
    rw [h2, map_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Scheme.Modules.map_smul, he_res j W W' U U' hUa hWU hW hU hW'U' k]
  -- neighbourhoods and coefficients
  have hdata : ∀ (x : ComplexPoint Y) (Oy : Y.left.Opens) (Oz : Z.left.Opens),
      x.underlying ∈ Oy → f.left x.underlying ∈ Oz →
      ∃ (W : Y.left.Opens) (U : Z.left.Opens), IsAffineOpen W ∧ IsAffineOpen U ∧
        x.underlying ∈ W ∧ W ≤ Oy ∧ U ≤ Oz ∧ W ≤ f.left ⁻¹ᵁ U := by
    intro x Oy Oz hy hz
    obtain ⟨U, hU, hxU, hUO⟩ := exists_isAffineOpen_mem_and_subset hz
    obtain ⟨W, hW, hxW, hWO⟩ := exists_isAffineOpen_mem_and_subset
      (show x.underlying ∈ Oy ⊓ f.left ⁻¹ᵁ U from ⟨hy, hxU⟩)
    exact ⟨W, U, hW, hU, hxW, le_trans hWO inf_le_left, hUO, le_trans hWO inf_le_right⟩
  have hcoeff : ∀ (i : t.I) (j : a.I) (W : Y.left.Opens) (U : Z.left.Opens) (_ : IsAffineOpen W)
      (_ : IsAffineOpen U) (hWt : W ≤ t.X i) (hUa : U ≤ a.X j) (hWU : W ≤ f.left ⁻¹ᵁ U),
      ∃ s : Fin r → Γ(Y.left, W), ι.app W (gen i W hWt) = ∑ k, s k • e j W U hUa hWU k := by
    intro i j W U hW hU hWt hUa hWU
    obtain ⟨b, hb⟩ := hbasis j W U hW hU hUa hWU
    refine ⟨fun k => b.repr (ι.app W (gen i W hWt)) k, ?_⟩
    simp only [← hb]
    exact (b.sum_repr _).symm
  -- the value of the coefficients at a point does not depend on the neighbourhood
  have hind : ∀ (i : t.I) (j : a.I) (x : ComplexPoint Y)
      (W₁ : Y.left.Opens) (U₁ : Z.left.Opens) (h₁t : W₁ ≤ t.X i) (h₁a : U₁ ≤ a.X j)
      (h₁ : W₁ ≤ f.left ⁻¹ᵁ U₁) (s₁ : Fin r → Γ(Y.left, W₁))
      (W₂ : Y.left.Opens) (U₂ : Z.left.Opens) (h₂t : W₂ ≤ t.X i) (h₂a : U₂ ≤ a.X j)
      (h₂ : W₂ ≤ f.left ⁻¹ᵁ U₂) (s₂ : Fin r → Γ(Y.left, W₂)),
      ι.app W₁ (gen i W₁ h₁t) = ∑ k, s₁ k • e j W₁ U₁ h₁a h₁ k →
      ι.app W₂ (gen i W₂ h₂t) = ∑ k, s₂ k • e j W₂ U₂ h₂a h₂ k →
      x.underlying ∈ W₁ → x.underlying ∈ W₂ →
      ∀ k, Point.evaluate W₁ (s₁ k) x = Point.evaluate W₂ (s₂ k) x := by
    intro i j x W₁ U₁ h₁t h₁a h₁ s₁ W₂ U₂ h₂t h₂a h₂ s₂ hs₁ hs₂ hx₁ hx₂ k
    obtain ⟨W, U, hW, hU, hxW, hWO, hUO, hWU⟩ :=
      hdata x (W₁ ⊓ W₂) (U₁ ⊓ U₂) ⟨hx₁, hx₂⟩ ⟨h₁ hx₁, h₂ hx₂⟩
    have r1 := hres i j W₁ W U₁ U h₁t h₁a h₁ (hWO.trans inf_le_left) (hUO.trans inf_le_left)
      hWU s₁ hs₁
    have r2 := hres i j W₂ W U₂ U h₂t h₂a h₂ (hWO.trans inf_le_right) (hUO.trans inf_le_right)
      hWU s₂ hs₂
    have h := huniq j W U hW hU _ hWU _ _ (r1.symm.trans r2)
    rw [Point.evaluate_res (hWO.trans inf_le_left) (s₁ k) x hxW,
      Point.evaluate_res (hWO.trans inf_le_right) (s₂ k) x hxW]
    exact congrArg (fun s => Point.evaluate W s x) (congrFun h k)
  have hv_ex : ∀ (i : t.I) (j : a.I) (x : ComplexPoint Y), ∃ c : Fin r → ℂ,
      x.underlying ∈ t.X i → f.left x.underlying ∈ a.X j →
      ∀ (W : Y.left.Opens) (U : Z.left.Opens) (hWt : W ≤ t.X i) (hUa : U ≤ a.X j)
        (hWU : W ≤ f.left ⁻¹ᵁ U) (s : Fin r → Γ(Y.left, W)),
        ι.app W (gen i W hWt) = ∑ k, s k • e j W U hUa hWU k → x.underlying ∈ W →
        c = fun k => Point.evaluate W (s k) x := by
    intro i j x
    by_cases h : x.underlying ∈ t.X i ∧ f.left x.underlying ∈ a.X j
    · obtain ⟨W, U, hW, hU, hxW, hWt, hUa, hWU⟩ := hdata x (t.X i) (a.X j) h.1 h.2
      obtain ⟨s, hs⟩ := hcoeff i j W U hW hU hWt hUa hWU
      refine ⟨fun k => Point.evaluate W (s k) x, fun _ _ W' U' hW't hU'a hW'U' s' hs' hxW' => ?_⟩
      funext k
      exact hind i j x W U hWt hUa hWU s W' U' hW't hU'a hW'U' s' hs hs' hxW hxW' k
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose v hv using hv_ex
  have hΛ : ∀ i, Λ.baseSet i = Point.overOpen (t.X i) := fun i =>
    topologicalLineBundleOnPoints_baseSet Y L.obj t i
  have hV : ∀ j, V.baseSet j = Point.overOpen (a.X j) := fun j =>
    topologicalVectorBundleOnPoints_baseSet Z r E a j
  have hev : ∀ (W : Y.left.Opens) (s : Γ(Y.left, W)),
      ContinuousOn (fun y : ComplexPoint Y => Point.evaluate W s y) (Point.overOpen W) := by
    intro W s
    rw [continuousOn_iff']
    intro O hO
    refine ⟨Point.overOpen W ∩ Point.evaluate W s ⁻¹' O,
      Point.isOpen_overOpen_inter_preimage W s O hO, ?_⟩
    ext y
    exact ⟨fun h => ⟨⟨h.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  have hvc : ∀ i j, ContinuousOn (v i j) (Λ.baseSet i ∩ g ⁻¹' V.baseSet j) := by
    intro i j x hx
    rw [hΛ, hV] at hx
    have hx1 : x.underlying ∈ t.X i := hx.1
    have hx2 : f.left x.underlying ∈ a.X j := hx.2
    obtain ⟨W, U, hW, hU, hxW, hWt, hUa, hWU⟩ := hdata x (t.X i) (a.X j) hx1 hx2
    obtain ⟨s, hs⟩ := hcoeff i j W U hW hU hWt hUa hWU
    have heq : ∀ y : ComplexPoint Y, y ∈ Point.overOpen W →
        v i j y = fun k => Point.evaluate W (s k) y := fun y hy =>
      hv i j y (hWt hy) (hUa (hWU hy)) W U hWt hUa hWU s hs hy
    have hnhds : Point.overOpen W ∈ nhds x := (Point.isOpen_overOpen W).mem_nhds hxW
    have hc : ContinuousAt (fun y : ComplexPoint Y => fun k => Point.evaluate W (s k) y) x :=
      continuousAt_pi.2 fun k => (hev W (s k)).continuousAt hnhds
    exact (hc.congr (Filter.eventually_of_mem hnhds fun y hy => (heq y hy).symm)).continuousWithinAt
  have hv0 : ∀ i j x, x ∈ Λ.baseSet i → g x ∈ V.baseSet j → v i j x ≠ 0 := by
    intro i j x hx1 hx2 h0
    rw [hΛ] at hx1
    rw [hV] at hx2
    have hx1' : x.underlying ∈ t.X i := hx1
    have hx2' : f.left x.underlying ∈ a.X j := hx2
    obtain ⟨W, U, hW, hU, hxW, hWt, hUa, hWU⟩ := hdata x (t.X i) (a.X j) hx1' hx2'
    obtain ⟨s, hs⟩ := hcoeff i j W U hW hU hWt hUa hWU
    have hvx := hv i j x hx1' hx2' W U hWt hUa hWU s hs hxW
    rw [h0] at hvx
    have htop := complexPoint_top_le_preimage x hxW
    have hs0 : ∀ k, x.left.appLE W ⊤ htop (s k) = 0 := by
      intro k
      rw [← complexPoint_inv_evaluate_eq_appLE W (s k) x htop, ← congrFun hvx k]
      exact map_zero _
    have h1 : Scheme.Hom.pullbackSectionsLE x.left
        ((Scheme.Modules.pullback f.left).obj E.obj.obj) W ⊤ htop (ι.app W (gen i W hWt)) = 0 := by
      rw [hs, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [LinearMap.map_smulₛₗ]
      exact (congrArg (fun c => c • Scheme.Hom.pullbackSectionsLE x.left
        ((Scheme.Modules.pullback f.left).obj E.obj.obj) W ⊤ htop (e j W U hUa hWU k))
        (hs0 k)).trans (zero_smul _ _)
    have h2 := Scheme.Hom.pullbackSectionsLE_naturality x.left L.obj W ⊤ htop ι (gen i W hWt)
    rw [h1] at h2
    have hm := hι x
    have hinj : Function.Injective (((Scheme.Modules.pullback x.left).map ι).app ⊤) := by
      have h3 : Mono ((Scheme.Modules.toPresheaf _).map
          ((Scheme.Modules.pullback x.left).map ι)) := inferInstance
      exact (AddCommGrpCat.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 h3 (op ⊤))
    have h4 : Scheme.Hom.pullbackSectionsLE x.left L.obj W ⊤ htop (gen i W hWt) = 0 :=
      hinj (h2.trans (map_zero _).symm)
    let c := Scheme.Modules.trivializationCoordinate L.obj (t.iso i) (homOfLE hWt)
    let b : Module.Basis (Fin 1) Γ(Y.left, W) Γ(L.obj, W) :=
      (Module.Basis.singleton (Fin 1) Γ(Y.left, W)).map c.symm
    have hb : b 0 = gen i W hWt := by
      simp only [b, Module.Basis.map_apply, Module.Basis.singleton_apply]
      rw [LinearEquiv.symm_apply_eq]
      exact (Scheme.Modules.trivializationCoordinate_map_trivializationGenerator L.obj
        (t.iso i) (homOfLE hWt)).symm
    have : IsAffine (Over.mk (𝟙 (Spec ↧ℂ))).left := inferInstanceAs (IsAffine (Spec ↧ℂ))
    have : Nontrivial Γ((Over.mk (𝟙 (Spec ↧ℂ))).left, ⊤) :=
      inferInstanceAs (Nontrivial Γ(Spec ↧ℂ, ⊤))
    obtain ⟨b', hb'⟩ := exists_basis_pullbackSectionsLE x.left L.obj hW
      (isAffineOpen_top _) htop b
    exact b'.ne_zero 0 (by rw [hb', hb, h4])
  have hcomp : ∀ i i' j j' x, x ∈ Λ.baseSet i → x ∈ Λ.baseSet i' → g x ∈ V.baseSet j →
      g x ∈ V.baseSet j' →
      V.coordChange j j' (g x) (v i j x) = Λ.coordChange i i' x (1 : ℂ) • v i' j' x := by
    intro i i' j j' x hi hi' hj hj'
    rw [hΛ] at hi hi'
    rw [hV] at hj hj'
    have hi1 : x.underlying ∈ t.X i := hi
    have hi2 : x.underlying ∈ t.X i' := hi'
    have hj1 : f.left x.underlying ∈ a.X j := hj
    have hj2 : f.left x.underlying ∈ a.X j' := hj'
    obtain ⟨G, hG, hGc⟩ := exists_atlasFrameVector_transition Z r E a j j'
    obtain ⟨W, U, hW, hU, hxW, hWt, hUa, hWU⟩ :=
      hdata x (t.X i ⊓ t.X i') (a.X j ⊓ a.X j') ⟨hi1, hi2⟩ ⟨hj1, hj2⟩
    obtain ⟨s, hs⟩ := hcoeff i j W U hW hU (hWt.trans inf_le_left) (hUa.trans inf_le_left) hWU
    obtain ⟨s', hs'⟩ := hcoeff i' j' W U hW hU (hWt.trans inf_le_right)
      (hUa.trans inf_le_right) hWU
    rw [hv i j x hi1 hj1 W U _ _ hWU s hs hxW, hv i' j' x hi2 hj2 W U _ _ hWU s' hs' hxW]
    let u := topologicalLineBundleOnPointsTransitionUnit Y L.obj t i i'
    let uW := Y.left.presheaf.map (homOfLE hWt).op (u : Γ(Y.left, t.X i ⊓ t.X i'))
    have hgen : gen i W (hWt.trans inf_le_left) = uW • gen i' W (hWt.trans inf_le_right) := by
      have h := congrArg (L.obj.presheaf.map (homOfLE hWt).op)
        (topologicalLineBundleOnPointsTransitionUnit_spec Y L.obj t i i')
      rw [Scheme.Modules.map_smul] at h
      rw [← hgen_res i (t.X i ⊓ t.X i') W inf_le_left hWt,
        ← hgen_res i' (t.X i ⊓ t.X i') W inf_le_right hWt]
      exact h
    let GW : Fin r → Fin r → Γ(Z.left, U) := fun l k =>
      Z.left.presheaf.map (homOfLE hUa).op (G l k)
    have hfr : ∀ k, atlasFrameVector a j (hUa.trans inf_le_left) k =
        ∑ l, GW l k • atlasFrameVector a j' (hUa.trans inf_le_right) l := by
      intro k
      have h := congrArg (E.obj.obj.presheaf.map (homOfLE hUa).op) (hG k)
      rw [atlasFrameVector_restrict, map_sum] at h
      refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
      rw [Scheme.Modules.map_smul, atlasFrameVector_restrict]
    have hpb : ∀ k, e j W U (hUa.trans inf_le_left) hWU k =
        ∑ l, f.left.appLE U W hWU (GW l k) • e j' W U (hUa.trans inf_le_right) hWU l := by
      intro k
      change Scheme.Hom.pullbackSectionsLE f.left E.obj.obj U W hWU
          (atlasFrameVector a j (hUa.trans inf_le_left) k) = _
      rw [hfr k, map_sum]
      exact Finset.sum_congr rfl fun l _ =>
        LinearMap.map_smulₛₗ (Scheme.Hom.pullbackSectionsLE f.left E.obj.obj U W hWU) _ _
    have hkey : (fun l => ∑ k, f.left.appLE U W hWU (GW l k) * s k) = fun l => uW * s' l := by
      refine huniq j' W U hW hU (hUa.trans inf_le_right) hWU _ _ ?_
      have h1 : ι.app W (gen i W (hWt.trans inf_le_left)) =
          ∑ l, (uW * s' l) • e j' W U (hUa.trans inf_le_right) hWU l := by
        rw [hgen, Scheme.Modules.Hom.app_smul, hs', Finset.smul_sum]
        exact Finset.sum_congr rfl fun l _ => (mul_smul _ _ _).symm
      rw [← h1, hs]
      simp only [hpb, Finset.smul_sum, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
    let ψ := Point.evaluationHom W ⟨x, hxW⟩
    have hψ : ∀ s : Γ(Y.left, W), ψ s = Point.evaluate W s x := fun s =>
      Point.evaluationHom_apply W ⟨x, hxW⟩ s
    have hGev : ∀ l k, Point.evaluate W (f.left.appLE U W hWU (GW l k)) x =
        Point.evaluate (a.X j ⊓ a.X j') (G l k) (g x) := by
      intro l k
      rw [complexPoint_evaluate_appLE f hWU _ x hxW]
      exact (Point.evaluate_res hUa (G l k) (g x) (hWU hxW)).symm
    have hΛc : Λ.coordChange i i' x (1 : ℂ) =
        Point.evaluate (t.X i ⊓ t.X i') (u : Γ(Y.left, t.X i ⊓ t.X i')) x := by
      refine (topologicalLineBundleOnPoints_coordChange_apply Y L.obj t i i' x (1 : ℂ)).trans ?_
      exact mul_one _
    rw [hGc (g x), hΛc]
    funext l
    have h := congrArg ψ (congrFun hkey l)
    rw [map_sum, map_mul] at h
    simp only [map_mul] at h
    simp only [hψ, hGev] at h
    have huW : Point.evaluate W uW x =
        Point.evaluate (t.X i ⊓ t.X i') (u : Γ(Y.left, t.X i ⊓ t.X i')) x :=
      (Point.evaluate_res hWt _ x hxW).symm
    rw [huW] at h
    rw [Matrix.mulVecCLM_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    exact h
  exact ⟨v, hvc, hv0, hcomp⟩

end HodgeAtoms
