module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.invertible_sheaf_pseudofunctor
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.lci_curve_chart
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Pseudofunctor.LocallyDiscreteOpToCat

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent
  (invertibleSheafPseudofunctor etale_invertible_sheaf_isPrestackFor)

universe u

local notation "𝓕" => invertibleSheafPseudofunctor

section

universe v w

variable (F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{v, w})

private abbrev pullCompIso {X Y Z : Scheme.{u}} (r : Y ⟶ X) (g : Z ⟶ Y)
    (w : Z ⟶ X) (h : g ≫ r = w) (M : F.obj (.mk (op X))) :=
  (Cat.Hom.toNatIso (F.mapComp' r.op.toLoc g.op.toLoc w.op.toLoc
    (by rw [← h]; rfl))).app M

private theorem pullCompIso_hom {X Y Z T : Scheme.{u}}
    (r : Y ⟶ X) (g : Z ⟶ Y) (k : T ⟶ Z) (w : T ⟶ Y) (hw : k ≫ g = w)
    (M : F.obj (.mk (op X))) :
    (F.map k.op.toLoc).toFunctor.map (pullCompIso F r g (g ≫ r) rfl M).hom ≫
      (pullCompIso F g k w hw ((F.map r.op.toLoc).toFunctor.obj M)).inv =
    (pullCompIso F (g ≫ r) k (w ≫ r) (by rw [← Category.assoc, hw]) M).inv ≫
      (pullCompIso F r w (w ≫ r) rfl M).hom := by
  exact F.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom_app
    r.op.toLoc g.op.toLoc k.op.toLoc (g ≫ r).op.toLoc w.op.toLoc (w ≫ r).op.toLoc
    rfl (by rw [← hw]; rfl)
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← Category.assoc, hw]) M |>.symm

private theorem pullHom_reindex {X X' Y Z T : Scheme.{u}}
    (r : Y ⟶ X) (s : Y ⟶ X') (g : Z ⟶ Y) (k : T ⟶ Z) (w : T ⟶ Y)
    (hw : k ≫ g = w) (M : F.obj (.mk (op X))) (N : F.obj (.mk (op X')))
    (m : (F.map (g ≫ r).op.toLoc).toFunctor.obj M ⟶
      (F.map (g ≫ s).op.toLoc).toFunctor.obj N) :
    let c_r := pullCompIso F r g (g ≫ r) rfl M
    let c_s := pullCompIso F s g (g ≫ s) rfl N
    pullHom (c_r.inv ≫ m ≫ c_s.hom) k w w hw hw =
      (pullCompIso F r w (w ≫ r) rfl M).inv ≫
        pullHom m k (w ≫ r) (w ≫ s) (by rw [← Category.assoc, hw])
          (by rw [← Category.assoc, hw]) ≫ (pullCompIso F s w (w ≫ s) rfl N).hom := by
  change (pullCompIso F g k w hw _).hom ≫
    (F.map k.op.toLoc).toFunctor.map (_ ≫ m ≫ _) ≫ (pullCompIso F g k w hw _).inv = _
  simp only [Functor.map_comp, Category.assoc]
  have hInv :
      (pullCompIso F g k w hw ((F.map r.op.toLoc).toFunctor.obj M)).hom ≫
        (F.map k.op.toLoc).toFunctor.map
          (pullCompIso F r g (g ≫ r) rfl M).inv =
      (pullCompIso F r w (w ≫ r) rfl M).inv ≫
        (pullCompIso F (g ≫ r) k (w ≫ r)
          (by rw [← Category.assoc, hw]) M).hom :=
    F.mapComp'₀₁₃_inv_comp_mapComp'₀₂₃_hom_app
      r.op.toLoc g.op.toLoc k.op.toLoc (g ≫ r).op.toLoc w.op.toLoc (w ≫ r).op.toLoc
      rfl (by rw [← hw]; rfl) rfl M |>.symm
  rw [pullCompIso_hom, ← Category.assoc (pullCompIso F g k w hw _).hom]
  rw [hInv]
  simp only [pullHom, Category.assoc]
  rfl

private theorem pullHom_comp {X X' X'' Y Z : Scheme.{u}} {r : Y ⟶ X}
    {s : Y ⟶ X'} {t : Y ⟶ X''} {L : F.obj (.mk (op X))}
    {M : F.obj (.mk (op X'))} {N : F.obj (.mk (op X''))}
    (a : (F.map r.op.toLoc).toFunctor.obj L ⟶ (F.map s.op.toLoc).toFunctor.obj M)
    (b : (F.map s.op.toLoc).toFunctor.obj M ⟶ (F.map t.op.toLoc).toFunctor.obj N)
    (g : Z ⟶ Y) (r' : Z ⟶ X) (s' : Z ⟶ X') (t' : Z ⟶ X'')
    (hr : g ≫ r = r') (hs : g ≫ s = s') (ht : g ≫ t = t') :
    pullHom (a ≫ b) g r' t' hr ht = pullHom a g r' s' hr hs ≫ pullHom b g s' t' hs ht := by
  simp [pullHom, Functor.map_comp]

end

set_option maxHeartbeats 950000 in
/-- Glue the normalized comparisons on chart refinements to morphisms on pairwise
overlaps by the prestack condition, and extend them by pullback. The family of overlap
morphisms with these properties exists and is unique. -/
@[blueprint "nodal_chart_overlap_morphisms"]
theorem nodalChart_overlap_morphisms {S C : Scheme.{u}} (f : C ⟶ S)
    (cover : ∀ {Y : Scheme.{u}} (q : Y ⟶ C) [Etale q] (y : Y),
      ∃ (A : LCICurveChart f) (g : A.W ⟶ Y), g ≫ q = A.e ∧ y ∈ Set.range g)
    (M : ∀ A : LCICurveChart f, (𝓕).obj (.mk (op A.W)))
    (θ : ∀ (A B : LCICurveChart f) (r : B.W ⟶ A.W) [Etale r], r ≫ A.e = B.e →
      (((𝓕).map r.op.toLoc).toFunctor.obj (M A) ≅ M B))
    (cocycle : ∀ (A B D : LCICurveChart f)
      (r : B.W ⟶ A.W) (s : D.W ⟶ B.W) [Etale r] [Etale s]
      (hr : r ≫ A.e = B.e) (hs : s ≫ B.e = D.e),
      θ A D (s ≫ r) (by rw [Category.assoc, hr, hs]) =
        (Cat.Hom.toNatIso ((𝓕).mapComp r.op.toLoc s.op.toLoc)).app (M A) ≪≫
          ((𝓕).map s.op.toLoc).toFunctor.mapIso (θ A B r hr) ≪≫ θ B D s hs) :
    ∃! hom : ∀ ⦃Y : Scheme.{u}⦄ (q : Y ⟶ C) ⦃A B : LCICurveChart f⦄
        (r : Y ⟶ A.W) (s : Y ⟶ B.W), r ≫ A.e = q → s ≫ B.e = q →
        (((𝓕).map r.op.toLoc).toFunctor.obj (M A) ⟶
          ((𝓕).map s.op.toLoc).toFunctor.obj (M B)),
      (∀ ⦃Y' Y : Scheme.{u}⦄ (g : Y' ⟶ Y) (q : Y ⟶ C) (q' : Y' ⟶ C)
        (hq : g ≫ q = q') ⦃A B : LCICurveChart f⦄
        (r : Y ⟶ A.W) (s : Y ⟶ B.W) (hr : r ≫ A.e = q) (hs : s ≫ B.e = q)
        (r' : Y' ⟶ A.W) (s' : Y' ⟶ B.W) (hr' : g ≫ r = r') (hs' : g ≫ s = s'),
        pullHom (hom q (A := A) (B := B) r s hr hs) g r' s' hr' hs' =
          hom q' (A := A) (B := B) r' s' (by rw [← hr', Category.assoc, hr, hq])
            (by rw [← hs', Category.assoc, hs, hq])) ∧
      (∀ ⦃Y : Scheme.{u}⦄ (q : Y ⟶ C) ⦃A : LCICurveChart f⦄
        (r : Y ⟶ A.W) (hr : r ≫ A.e = q), hom q (A := A) (B := A) r r hr hr = 𝟙 _) ∧
      (∀ ⦃Y : Scheme.{u}⦄ (q : Y ⟶ C) ⦃A B D : LCICurveChart f⦄
        (r : Y ⟶ A.W) (s : Y ⟶ B.W) (t : Y ⟶ D.W)
        (hr : r ≫ A.e = q) (hs : s ≫ B.e = q) (ht : t ≫ D.e = q),
        hom q (A := A) (B := B) r s hr hs ≫ hom q (A := B) (B := D) s t hs ht = hom q (A := A) (B := D) r t hr ht) ∧
      (∀ (A B : LCICurveChart f) (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e),
        hom B.e (A := A) (B := B) r (𝟙 B.W) hr (Category.id_comp B.e) =
          (θ A B r hr).hom ≫
            ((𝓕).mapId (.mk (op B.W))).inv.toNatTrans.app (M B)) := by
  have prestack {Y : Scheme.{u}} {ι : Type (u + 1)} {U : ι → Scheme.{u}}
      (g : ∀ i, U i ⟶ Y) (hg : Sieve.ofArrows U g ∈ Scheme.etaleTopology Y) :
      (𝓕).IsPrestackFor (Presieve.ofArrows U g) :=
    etale_invertible_sheaf_isPrestackFor g hg
  -- Abstract the pseudofunctor so coherence checks do not unfold its scheme-level implementation.
  generalize hF : invertibleSheafPseudofunctor.{u} = F at prestack M θ cocycle ⊢
  clear hF
  have etaleLeg (D A : LCICurveChart f) (a : D.W ⟶ A.W) (ha : a ≫ A.e = D.e) :
      Etale a := by
    have := A.etale
    have : Etale (a ≫ A.e) := by rw [ha]; exact D.etale
    exact Etale.of_comp a A.e
  have hCover (Y : Scheme.{u}) (q : Y ⟶ C) [Etale q] :
      Sieve.ofArrows (fun (D : Σ A : LCICurveChart f, {g : A.W ⟶ Y // g ≫ q = A.e}) =>
        D.1.W) (fun D => D.2.1) ∈ Scheme.etaleTopology Y := by
    apply Precoverage.generate_mem_toGrothendieck
    apply (Scheme.ofArrows_mem_precoverage_iff _).mpr
    refine ⟨?_, ?_⟩
    · intro y
      obtain ⟨D, g, hg, x, hx⟩ := cover q y
      exact ⟨⟨D, g, hg⟩, x, hx⟩
    · intro D
      have : Etale (D.2.1 ≫ q) := by rw [D.2.2]; exact D.1.etale
      exact Etale.of_comp D.2.1 q
  let localHom (A B D : LCICurveChart f) (a : D.W ⟶ A.W) (b : D.W ⟶ B.W)
      (ha : a ≫ A.e = D.e) (hb : b ≫ B.e = D.e) :
      (F.map a.op.toLoc).toFunctor.obj (M A) ⟶
        (F.map b.op.toLoc).toFunctor.obj (M B) :=
    (@θ A D a (etaleLeg D A a ha) ha).hom ≫ (@θ B D b (etaleLeg D B b hb) hb).inv
  have hLocal (A B D E : LCICurveChart f) (a : D.W ⟶ A.W) (b : D.W ⟶ B.W)
      (k : E.W ⟶ D.W) (ha : a ≫ A.e = D.e) (hb : b ≫ B.e = D.e)
      (hk : k ≫ D.e = E.e) :
      pullHom (localHom A B D a b ha hb) k (k ≫ a) (k ≫ b) rfl rfl =
        localHom A B E (k ≫ a) (k ≫ b)
          (by rw [Category.assoc, ha, hk]) (by rw [Category.assoc, hb, hk]) := by
    have := etaleLeg D A a ha
    have := etaleLeg D B b hb
    have := etaleLeg E D k hk
    change _ = (θ A E (k ≫ a) _).hom ≫ (θ B E (k ≫ b) _).inv
    rw [cocycle A D E a k ha hk, cocycle B D E b k hb hk]
    simp [localHom, pullHom, Pseudofunctor.mapComp'_eq_mapComp, Functor.map_comp]
  have hLocal' (A B D E : LCICurveChart f) (a : D.W ⟶ A.W) (b : D.W ⟶ B.W)
      (k : E.W ⟶ D.W) (ha : a ≫ A.e = D.e) (hb : b ≫ B.e = D.e)
      (hk : k ≫ D.e = E.e) (a' : E.W ⟶ A.W) (b' : E.W ⟶ B.W)
      (ha' : k ≫ a = a') (hb' : k ≫ b = b') :
      pullHom (localHom A B D a b ha hb) k a' b' ha' hb' =
        localHom A B E a' b' (by rw [← ha', Category.assoc, ha, hk])
          (by rw [← hb', Category.assoc, hb, hk]) := by
    subst a' b'
    exact hLocal A B D E a b k ha hb hk
  let I (Y : Scheme.{u}) (q : Y ⟶ C) :=
    Σ D : LCICurveChart f, {g : D.W ⟶ Y // g ≫ q = D.e}
  let γ (Y : Scheme.{u}) (q : Y ⟶ C) (i : I Y q) := i.2.1
  have ff (Y : Scheme.{u}) (q : Y ⟶ C) [Etale q] :
      Nonempty (F.toDescentData (γ Y q)).FullyFaithful :=
    (Pseudofunctor.isPrestackFor_ofArrows_iff F (γ Y q)).mp
      (prestack (γ Y q) (hCover Y q))
  have hExt ⦃X X' Y : Scheme.{u}⦄ (q : Y ⟶ C) [Etale q]
      (r : Y ⟶ X) (s : Y ⟶ X') (L : F.obj (.mk (op X)))
      (N : F.obj (.mk (op X')))
      (a b : (F.map r.op.toLoc).toFunctor.obj L ⟶
        (F.map s.op.toLoc).toFunctor.obj N)
      (h : ∀ i : I Y q, pullHom a (γ Y q i) (γ Y q i ≫ r) (γ Y q i ≫ s) rfl rfl =
        pullHom b (γ Y q i) (γ Y q i ≫ r) (γ Y q i ≫ s) rfl rfl) : a = b := by
    obtain ⟨fullyFaithful⟩ := ff Y q
    apply fullyFaithful.map_injective
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    change (F.map (γ Y q i).op.toLoc).toFunctor.map a =
      (F.map (γ Y q i).op.toLoc).toFunctor.map b
    rw [map_eq_pullHom a (γ Y q i) _ _ rfl rfl,
      map_eq_pullHom b (γ Y q i) _ _ rfl rfl, h i]
  have hGlue ⦃Y : Scheme.{u}⦄ (q : Y ⟶ C) [Etale q] ⦃A B : LCICurveChart f⦄
      (r : Y ⟶ A.W) (s : Y ⟶ B.W) (hr : r ≫ A.e = q) (hs : s ≫ B.e = q) :
      ∃! m : (F.map r.op.toLoc).toFunctor.obj (M A) ⟶
          (F.map s.op.toLoc).toFunctor.obj (M B),
        ∀ (D : LCICurveChart f) (g : D.W ⟶ Y) (hg : g ≫ q = D.e),
          pullHom m g (g ≫ r) (g ≫ s) rfl rfl =
            localHom A B D (g ≫ r) (g ≫ s)
              (by rw [Category.assoc, hr, hg]) (by rw [Category.assoc, hs, hg]) := by
    classical
    let L := (F.map r.op.toLoc).toFunctor.obj (M A)
    let N := (F.map s.op.toLoc).toFunctor.obj (M B)
    let c (i : I Y q) :=
      localHom A B i.1 (γ Y q i ≫ r) (γ Y q i ≫ s)
        (by rw [Category.assoc, hr]; exact i.2.2)
        (by rw [Category.assoc, hs]; exact i.2.2)
    let m (i : I Y q) : (F.map (γ Y q i).op.toLoc).toFunctor.obj L ⟶
        (F.map (γ Y q i).op.toLoc).toFunctor.obj N :=
      (pullCompIso F r (γ Y q i) _ rfl (M A)).inv ≫ c i ≫
        (pullCompIso F s (γ Y q i) _ rfl (M B)).hom
    -- Compare on the double overlap of the refinements, then pull back to the test scheme.
    have hMatch (i j : I Y q) ⦃T : Scheme.{u}⦄
        (k : T ⟶ i.1.W) (l : T ⟶ j.1.W) (w : T ⟶ Y)
        (hk : k ≫ γ Y q i = w) (hl : l ≫ γ Y q j = w) :
        pullHom (c i) k (w ≫ r) (w ≫ s) (by rw [← Category.assoc, hk])
            (by rw [← Category.assoc, hk]) =
          pullHom (c j) l (w ≫ r) (w ≫ s) (by rw [← Category.assoc, hl])
            (by rw [← Category.assoc, hl]) := by
      let p₁ := pullback.fst (γ Y q i) (γ Y q j)
      let p₂ := pullback.snd (γ Y q i) (γ Y q j)
      let v := p₁ ≫ γ Y q i
      have hv : p₂ ≫ γ Y q j = v := pullback.condition.symm
      have hEi : Etale (γ Y q i) := by
        have : Etale (γ Y q i ≫ q) := by rw [i.2.2]; exact i.1.etale
        exact Etale.of_comp _ q
      have hEj : Etale (γ Y q j) := by
        have : Etale (γ Y q j ≫ q) := by rw [j.2.2]; exact j.1.etale
        exact Etale.of_comp _ q
      have : Etale p₁ := inferInstanceAs (Etale (pullback.fst (γ Y q i) (γ Y q j)))
      have : Etale v := inferInstanceAs (Etale (p₁ ≫ γ Y q i))
      have h₁ : p₁ ≫ (γ Y q i ≫ r) = v ≫ r := (Category.assoc _ _ _).symm
      have h₂ : p₁ ≫ (γ Y q i ≫ s) = v ≫ s := (Category.assoc _ _ _).symm
      have h₃ : p₂ ≫ (γ Y q j ≫ r) = v ≫ r := by rw [← Category.assoc, hv]
      have h₄ : p₂ ≫ (γ Y q j ≫ s) = v ≫ s := by rw [← Category.assoc, hv]
      have h : pullHom (c i) p₁ (v ≫ r) (v ≫ s) h₁ h₂ =
          pullHom (c j) p₂ (v ≫ r) (v ≫ s) h₃ h₄ := by
        apply hExt (v ≫ q) (v ≫ r) (v ≫ s) (M A) (M B)
        intro e
        rw [pullHom_pullHom, pullHom_pullHom]
        let g := γ _ _ e
        have hpi : p₁ ≫ i.1.e = v ≫ q := by rw [← i.2.2, ← Category.assoc]
        have hpj : p₂ ≫ j.1.e = v ≫ q := by rw [← j.2.2, ← Category.assoc, hv]
        have hi : (g ≫ p₁) ≫ i.1.e = e.1.e :=
          (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hpi).trans e.2.2)
        have hj : (g ≫ p₂) ≫ j.1.e = e.1.e :=
          (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hpj).trans e.2.2)
        have hi' := hLocal' A B i.1 e.1 (γ Y q i ≫ r) (γ Y q i ≫ s)
          (g ≫ p₁) (by rw [Category.assoc, hr]; exact i.2.2)
          (by rw [Category.assoc, hs]; exact i.2.2) hi (g ≫ (v ≫ r)) (g ≫ (v ≫ s))
          ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) h₁))
          ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) h₂))
        have hj' := hLocal' A B j.1 e.1 (γ Y q j ≫ r) (γ Y q j ≫ s)
          (g ≫ p₂) (by rw [Category.assoc, hr]; exact j.2.2)
          (by rw [Category.assoc, hs]; exact j.2.2) hj (g ≫ (v ≫ r)) (g ≫ (v ≫ s))
          ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) h₃))
          ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) h₄))
        exact hi'.trans hj'.symm
      let z := pullback.lift k l (hk.trans hl.symm)
      have hz₁ : z ≫ p₁ = k := pullback.lift_fst _ _ _
      have hz₂ : z ≫ p₂ = l := pullback.lift_snd _ _ _
      have hz : z ≫ v = w := by rw [← Category.assoc, hz₁, hk]
      have hz₃ : z ≫ (v ≫ r) = w ≫ r := by rw [← Category.assoc, hz]
      have hz₄ : z ≫ (v ≫ s) = w ≫ s := by rw [← Category.assoc, hz]
      have h' := congrArg (fun a => pullHom a z (w ≫ r) (w ≫ s) hz₃ hz₄) h
      simpa only [pullHom_pullHom, hz₁, hz₂] using h'
    let e := Pseudofunctor.DescentData.subtypeCompatibleHomEquiv F (γ Y q)
      (M := L) (N := N)
    let φ := e ⟨m, by
      intro i j Z a b _
      obtain ⟨T, w, rfl⟩ := Z.mk_surjective
      have ha : a.left ≫ γ Y q i = w := Over.w a
      have hb : b.left ≫ γ Y q j = w := Over.w b
      change pullHom (m i) a.left w w ha ha = pullHom (m j) b.left w w hb hb
      dsimp only [m]
      rw [pullHom_reindex F r s _ a.left w ha, pullHom_reindex F r s _ b.left w hb,
        hMatch i j a.left b.left w ha hb]⟩
    obtain ⟨fullyFaithful⟩ := ff Y q
    obtain ⟨a, ha⟩ := fullyFaithful.map_surjective φ
    have hmap (i : I Y q) : (F.map (γ Y q i).op.toLoc).toFunctor.map a = m i :=
      congrArg (fun g => Pseudofunctor.DescentData.Hom.hom g i) ha
    refine ⟨a, ?_, ?_⟩
    · intro D g hg
      have h := hmap ⟨D, g, hg⟩
      change (F.map g.op.toLoc).toFunctor.map a =
        (pullCompIso F r g _ rfl (M A)).inv ≫ _ ≫
          (pullCompIso F s g _ rfl (M B)).hom at h
      change (pullCompIso F r g _ rfl (M A)).hom ≫
        (F.map g.op.toLoc).toFunctor.map a ≫ (pullCompIso F s g _ rfl (M B)).inv = _
      rw [h]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
        Category.comp_id]
      rfl
    · intro b hb
      apply hExt q r s (M A) (M B)
      intro i
      rw [hb i.1 (γ Y q i) i.2.2]
      have h := hmap i
      change _ = (pullCompIso F r (γ Y q i) _ rfl (M A)).hom ≫
        (F.map (γ Y q i).op.toLoc).toFunctor.map a ≫
          (pullCompIso F s (γ Y q i) _ rfl (M B)).inv
      rw [h]
      dsimp only [m, c]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  classical
  -- Each pairwise overlap is étale over the curve, even when a test scheme mapping into it is not.
  let p₁ (A B : LCICurveChart f) := pullback.fst A.e B.e
  let p₂ (A B : LCICurveChart f) := pullback.snd A.e B.e
  let p (A B : LCICurveChart f) := p₁ A B ≫ A.e
  have p₂_eq (A B : LCICurveChart f) : p₂ A B ≫ B.e = p A B :=
    pullback.condition.symm
  have pEtale (A B : LCICurveChart f) : Etale (p A B) := by
    have := A.etale
    have := B.etale
    exact inferInstanceAs (Etale (pullback.fst A.e B.e ≫ A.e))
  have hPair (A B : LCICurveChart f) := @hGlue _ (p A B) (pEtale A B) A B
    (p₁ A B) (p₂ A B) rfl (p₂_eq A B)
  let m (A B : LCICurveChart f) := (hPair A B).exists.choose
  let hom ⦃Y : Scheme.{u}⦄ (q : Y ⟶ C) ⦃A B : LCICurveChart f⦄
      (r : Y ⟶ A.W) (s : Y ⟶ B.W) (hr : r ≫ A.e = q) (hs : s ≫ B.e = q) :=
    pullHom (m A B) (pullback.lift r s (hr.trans hs.symm)) r s
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hPull ⦃Y' Y : Scheme.{u}⦄ (g : Y' ⟶ Y) (q : Y ⟶ C) (q' : Y' ⟶ C)
      (hq : g ≫ q = q') ⦃A B : LCICurveChart f⦄ (r : Y ⟶ A.W) (s : Y ⟶ B.W)
      (hr : r ≫ A.e = q) (hs : s ≫ B.e = q) (r' : Y' ⟶ A.W) (s' : Y' ⟶ B.W)
      (hr' : g ≫ r = r') (hs' : g ≫ s = s') :
      pullHom (hom q (A := A) (B := B) r s hr hs) g r' s' hr' hs' =
        hom q' (A := A) (B := B) r' s' (by rw [← hr', Category.assoc, hr, hq])
          (by rw [← hs', Category.assoc, hs, hq]) := by
    have h : g ≫ pullback.lift r s (hr.trans hs.symm) =
        pullback.lift r' s' (by rw [← hr', ← hs', Category.assoc, Category.assoc, hr, hs]) := by
      apply pullback.hom_ext <;> simp [hr', hs']
    simp only [hom, pullHom_pullHom, h]
  have hRestrict (A B D : LCICurveChart f) (z : D.W ⟶ pullback A.e B.e)
      (hz : z ≫ p A B = D.e) (r : D.W ⟶ A.W) (s : D.W ⟶ B.W)
      (hr : z ≫ p₁ A B = r) (hs : z ≫ p₂ A B = s) :
      pullHom (m A B) z r s hr hs =
        localHom A B D r s (by rw [← hr, Category.assoc]; exact hz)
          (by rw [← hs, Category.assoc, p₂_eq]; exact hz) := by
    subst r s
    exact (hPair A B).exists.choose_spec D z hz
  have hChart ⦃Y : Scheme.{u}⦄ (q : Y ⟶ C) ⦃A B : LCICurveChart f⦄
      (r : Y ⟶ A.W) (s : Y ⟶ B.W) (hr : r ≫ A.e = q) (hs : s ≫ B.e = q)
      (D : LCICurveChart f) (g : D.W ⟶ Y) (hg : g ≫ q = D.e)
      (r' : D.W ⟶ A.W) (s' : D.W ⟶ B.W) (hr' : g ≫ r = r') (hs' : g ≫ s = s') :
      pullHom (hom q (A := A) (B := B) r s hr hs) g r' s' hr' hs' =
        localHom A B D r' s' (by rw [← hr', Category.assoc, hr, hg])
          (by rw [← hs', Category.assoc, hs, hg]) := by
    dsimp only [hom]
    rw [pullHom_pullHom]
    let z := g ≫ pullback.lift r s (hr.trans hs.symm)
    have h₁ : z ≫ p₁ A B = g ≫ r := by simp [z, p₁]
    have h₂ : z ≫ p₂ A B = g ≫ s := by simp [z, p₂]
    have hz : z ≫ p A B = D.e := by rw [show p A B = p₁ A B ≫ A.e from rfl,
      ← Category.assoc, h₁, Category.assoc, hr, hg]
    exact hRestrict A B D z hz r' s' (h₁.trans hr') (h₂.trans hs')
  have hChartId (A B D : LCICurveChart f) (r : D.W ⟶ A.W)
      (s : D.W ⟶ B.W) (hr : r ≫ A.e = D.e) (hs : s ≫ B.e = D.e) :
      hom D.e (A := A) (B := B) r s hr hs = localHom A B D r s hr hs := by
    simpa only [pullHom_id] using hChart D.e r s hr hs D (𝟙 _) (Category.id_comp _)
      r s (Category.id_comp _) (Category.id_comp _)
  have hCompEtale ⦃Y : Scheme.{u}⦄ (q : Y ⟶ C) [Etale q]
      (A B D : LCICurveChart f) (r : Y ⟶ A.W) (s : Y ⟶ B.W) (t : Y ⟶ D.W)
      (hr : r ≫ A.e = q) (hs : s ≫ B.e = q) (ht : t ≫ D.e = q) :
      hom q r s hr hs ≫ hom q s t hs ht = hom q r t hr ht := by
    apply hExt q r t (M A) (M D)
    intro i
    let g := γ Y q i
    rw [pullHom_comp F _ _ g _ (g ≫ s) _ rfl rfl rfl,
      hChart q r s hr hs i.1 g i.2.2 _ _ rfl rfl,
      hChart q s t hs ht i.1 g i.2.2 _ _ rfl rfl,
      hChart q r t hr ht i.1 g i.2.2 _ _ rfl rfl]
    simp only [localHom, Category.assoc, Iso.inv_hom_id_assoc]
  refine ⟨@hom, ⟨@hPull, ?_, ?_, ?_⟩, ?_⟩
  · intro Y q A r hr
    have h₀ : hom A.e (A := A) (B := A) (𝟙 _) (𝟙 _)
        (Category.id_comp _) (Category.id_comp _) = 𝟙 _ := by
      rw [hChartId A A A _ _ (Category.id_comp _) (Category.id_comp _)]
      exact Iso.hom_inv_id _
    have h := hPull r A.e q hr (𝟙 A.W) (𝟙 A.W) (Category.id_comp _)
      (Category.id_comp _) r r (Category.comp_id _) (Category.comp_id _)
    rw [h₀] at h
    simpa [pullHom] using h.symm
  · intro Y q A B D r s t hr hs ht
    let q₀ := p A B
    let v := pullback.fst q₀ D.e
    let t₀ := pullback.snd q₀ D.e
    let r₀ := v ≫ p₁ A B
    let s₀ := v ≫ p₂ A B
    let q₁ := v ≫ q₀
    have hr₀ : r₀ ≫ A.e = q₁ := Category.assoc _ _ _
    have hs₀ : s₀ ≫ B.e = q₁ := by
      rw [show s₀ = v ≫ p₂ A B from rfl, Category.assoc, p₂_eq]
    have ht₀ : t₀ ≫ D.e = q₁ := pullback.condition.symm
    have := pEtale A B
    have := D.etale
    have : Etale q₁ := inferInstanceAs (Etale (pullback.fst q₀ D.e ≫ q₀))
    have hl : pullback.lift r s (hr.trans hs.symm) ≫ q₀ = q := by
      simp only [q₀, p, ← Category.assoc, p₁, pullback.lift_fst, hr]
    let g := pullback.lift (pullback.lift r s (hr.trans hs.symm)) t (hl.trans ht.symm)
    have hg : g ≫ q₁ = q := by simp only [q₁, ← Category.assoc, v, g, pullback.lift_fst, hl]
    have hgr : g ≫ r₀ = r := by
      simp only [r₀, ← Category.assoc, v, g, pullback.lift_fst, p₁]
    have hgs : g ≫ s₀ = s := by
      simp only [s₀, ← Category.assoc, v, g, pullback.lift_fst, p₂, pullback.lift_snd]
    have hgt : g ≫ t₀ = t := pullback.lift_snd _ _ _
    have h := congrArg (fun a => pullHom a g r t hgr hgt)
      (hCompEtale q₁ A B D r₀ s₀ t₀ hr₀ hs₀ ht₀)
    rw [pullHom_comp F _ _ g r s t hgr hgs hgt,
      hPull g q₁ q hg r₀ s₀ hr₀ hs₀ r s hgr hgs,
      hPull g q₁ q hg s₀ t₀ hs₀ ht₀ s t hgs hgt,
      hPull g q₁ q hg r₀ t₀ hr₀ ht₀ r t hgr hgt] at h
    exact h
  · intro A B r _ hr
    rw [hChartId A B B r (𝟙 _) hr (Category.id_comp _)]
    change (θ A B r hr).hom ≫ (θ B B (𝟙 _) (Category.id_comp _)).inv = _
    congr 1
    -- The identity law follows by applying the cocycle to two identity arrows.
    let i := 𝟙 B.W
    let a := θ B B i (Category.id_comp _)
    let e := Cat.Hom.toNatIso (F.mapId (.mk (op B.W)))
    have cocycle' (r' : B.W ⟶ B.W) (h : i ≫ i = r') :
        @θ B B r' (by rw [← h]; infer_instance)
          (by rw [← h]; simp [i]) =
          pullCompIso F i i r' h (M B) ≪≫
            (F.map i.op.toLoc).toFunctor.mapIso a ≪≫ a := by
      subst r'
      have hmap : F.mapComp' i.op.toLoc i.op.toLoc (i ≫ i).op.toLoc rfl =
          F.mapComp i.op.toLoc i.op.toLoc :=
        Pseudofunctor.mapComp'_eq_mapComp F _ _
      change _ = (Cat.Hom.toNatIso
        (F.mapComp' i.op.toLoc i.op.toLoc (i ≫ i).op.toLoc rfl)).app (M B) ≪≫
          (F.map i.op.toLoc).toFunctor.mapIso a ≪≫ a
      rw [hmap]
      exact cocycle B B B i i (Category.id_comp _) (Category.id_comp _)
    have h := congrArg Iso.hom (cocycle' i (Category.id_comp _))
    change a.hom =
      (pullCompIso F i i i (Category.id_comp _) (M B)).hom ≫
        (F.map i.op.toLoc).toFunctor.map a.hom ≫ a.hom at h
    have he : (pullCompIso F i i i (Category.id_comp _) (M B)).hom =
        e.inv.app ((F.map i.op.toLoc).toFunctor.obj (M B)) :=
      Pseudofunctor.mapComp'_comp_id_hom_app F i.op.toLoc (M B)
    rw [he] at h
    have hn : e.inv.app ((F.map i.op.toLoc).toFunctor.obj (M B)) ≫
        (F.map i.op.toLoc).toFunctor.map a.hom = a.hom ≫ e.inv.app (M B) :=
      (e.inv.naturality a.hom).symm
    have h' : a.hom = (a.hom ≫ e.inv.app (M B)) ≫ a.hom :=
      h.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.hom) hn))
    have hcancel : a.hom ≫ (e.app (M B)).inv = 𝟙 _ :=
      (cancel_mono a.hom).mp (h'.symm.trans (Category.id_comp _).symm)
    have heq : a.hom = (e.app (M B)).hom :=
      (cancel_mono (e.app (M B)).inv).mp (hcancel.trans (Iso.hom_inv_id _).symm)
    exact congrArg Iso.inv (Iso.ext heq : a = e.app (M B))
  · rintro hom' ⟨hy1, hy2, hy3, hy4⟩
    have hLoc' (A B D : LCICurveChart f) (r : D.W ⟶ A.W) (s : D.W ⟶ B.W)
        (hr : r ≫ A.e = D.e) (hs : s ≫ B.e = D.e) :
        hom' D.e (A := A) (B := B) r s hr hs = localHom A B D r s hr hs := by
      have := etaleLeg D A r hr
      have := etaleLeg D B s hs
      have hc := hy3 D.e (A := A) (B := D) (D := B) r (𝟙 D.W) s hr (Category.id_comp _) hs
      have h1 := hy4 A D r hr
      have h2 := hy4 B D s hs
      have hid := hy3 D.e (A := B) (B := D) (D := B) s (𝟙 D.W) s hs (Category.id_comp _) hs
      rw [hy2 D.e s hs, h2] at hid
      let e := Cat.Hom.toNatIso (F.mapId (.mk (op D.W)))
      have hx : hom' D.e (A := D) (B := B) (𝟙 D.W) s (Category.id_comp _) hs =
          e.hom.app (M D) ≫ (θ B D s hs).inv := by
        have hid' : ((θ B D s hs).hom ≫ e.inv.app (M D)) ≫
            hom' D.e (A := D) (B := B) (𝟙 D.W) s (Category.id_comp _) hs = 𝟙 _ := hid
        apply (cancel_epi ((θ B D s hs).hom ≫ e.inv.app (M D))).mp
        rw [hid']
        simp [e]
      rw [← hc, h1, hx]
      simp [localHom, e]
    have key (A B : LCICurveChart f) :
        hom' (p A B) (A := A) (B := B) (p₁ A B) (p₂ A B) rfl (p₂_eq A B) =
          hom (p A B) (A := A) (B := B) (p₁ A B) (p₂ A B) rfl (p₂_eq A B) := by
      have := pEtale A B
      apply hExt (p A B) (p₁ A B) (p₂ A B) (M A) (M B)
      intro i
      have hg := i.2.2
      rw [hy1 (γ _ _ i) (p A B) i.1.e hg (p₁ A B) (p₂ A B) rfl (p₂_eq A B) _ _ rfl rfl,
        hChart (p A B) (p₁ A B) (p₂ A B) rfl (p₂_eq A B) i.1 (γ _ _ i) hg _ _ rfl rfl]
      exact hLoc' A B i.1 _ _ _ _
    funext Y q A B r s hr hs
    let z := pullback.lift r s (hr.trans hs.symm)
    have hzq : z ≫ p A B = q := by
      simp only [z, p, ← Category.assoc, p₁, pullback.lift_fst, hr]
    have hz1 : z ≫ p₁ A B = r := pullback.lift_fst _ _ _
    have hz2 : z ≫ p₂ A B = s := pullback.lift_snd _ _ _
    exact (hy1 z (p A B) q hzq (p₁ A B) (p₂ A B) rfl (p₂_eq A B) r s hz1 hz2).symm.trans
      ((congrArg (fun a => pullHom a z r s hz1 hz2) (key A B)).trans
        (hPull z (p A B) q hzq (p₁ A B) (p₂ A B) rfl (p₂_eq A B) r s hz1 hz2))

end HodgeAtoms
