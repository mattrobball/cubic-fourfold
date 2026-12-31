module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- If the evaluation `π^* π_* M → M` of a line bundle is surjective, then over an affine open of
the base on which `π_* M` has a basis, near every point one of the basis sections is a local
generator of the line bundle. -/
theorem exists_basis_section_generates {X S : Scheme.{u}} (π : X ⟶ S) (M : X.Modules)
    [TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M]
    [Epi ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app M)]
    [((Scheme.Modules.pushforward π).obj M).IsQuasicoherent]
    {V : S.Opens} (hV : IsAffineOpen V) {ι : Type*}
    (b : Module.Basis ι Γ(S, V) Γ((Scheme.Modules.pushforward π).obj M, V))
    (y : X) (hy : π y ∈ V) :
    ∃ (k : ι) (W : X.Opens) (hW : W ≤ π ⁻¹ᵁ V), y ∈ W ∧
      ∀ (W' : X.Opens) (h : W' ≤ W) (s : Γ(M, W')),
        ∃! a : Γ(X, W'), s = a • M.presheaf.map (homOfLE (h.trans hW)).op
          (show Γ(M, π ⁻¹ᵁ V) from b k) := by
  let LT := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M
  obtain ⟨j, hyj⟩ : ∃ j, y ∈ LT.X j := by
    have h := (Opens.coversTop_iff (X : Type u) LT.X).mp LT.coversTop
    have hx : y ∈ ⨆ j, LT.X j := by
      rw [show ⨆ j, LT.X j = ⊤ from h]
      trivial
    exact Opens.mem_iSup.mp hx
  let t := LT.iso j
  let W0 : X.Opens := LT.X j ⊓ π ⁻¹ᵁ V
  have hW0j : W0 ≤ LT.X j := inf_le_left
  have hW0V : W0 ≤ π ⁻¹ᵁ V := inf_le_right
  have hyW0 : y ∈ W0 := ⟨hyj, hy⟩
  let bX : ι → Γ(M, π ⁻¹ᵁ V) := fun k ↦ b k
  let e : Γ(M, W0) := M.presheaf.map (homOfLE hW0j).op
    (Scheme.Modules.trivializationGenerator M t)
  let c : ι → Γ(X, W0) := fun k ↦ Scheme.Modules.trivializationCoordinate M t (homOfLE hW0j)
    (M.presheaf.map (homOfLE hW0V).op (bX k))
  have hbc : ∀ k, M.presheaf.map (homOfLE hW0V).op (bX k) = c k • e := fun k ↦
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator M t
      (homOfLE hW0j) _
  obtain ⟨k, hk⟩ : ∃ k, y ∈ X.basicOpen (c k) := by
    by_contra hcon
    rw [not_exists] at hcon
    let ip : Spec (X.residueField y) ⟶ X := X.fromSpecResidueField y
    let adj := Scheme.Modules.pullbackPushforwardAdjunction ip
    let q : M ⟶ (Scheme.Modules.pushforward ip).obj ((Scheme.Modules.pullback ip).obj M) :=
      adj.unit.app M
    have hmem : ∀ (W : X.Opens), y ∈ W → ip ⁻¹ᵁ W = ⊤ := by
      intro W hW
      refine top_le_iff.mp fun z _ ↦ ?_
      show X.fromSpecResidueField y z ∈ W
      rw [Scheme.fromSpecResidueField_apply]
      exact hW
    have hnmem : ∀ (W : X.Opens), y ∉ W → ip ⁻¹ᵁ W = ⊥ := by
      intro W hW
      refine le_bot_iff.mp fun z hz ↦ hW ?_
      have hz' : X.fromSpecResidueField y z ∈ W := hz
      rwa [Scheme.fromSpecResidueField_apply] at hz'
    -- the values of the basis sections at `y` vanish
    have hc0 : ∀ k, ip.app W0 (c k) = 0 := by
      intro k
      have h : (Spec (X.residueField y)).basicOpen (ip.app W0 (c k)) = ⊥ := by
        rw [← Scheme.preimage_basicOpen]
        exact hnmem _ (hcon k)
      exact (basicOpen_eq_bot_iff _).mp h
    have hq0 : ∀ k, q.app W0 (M.presheaf.map (homOfLE hW0V).op (bX k)) = 0 := by
      intro k
      rw [hbc k, Scheme.Modules.Hom.app_smul]
      show ip.app W0 (c k) •
        (show Γ((Scheme.Modules.pullback ip).obj M, ip ⁻¹ᵁ W0) from q.app W0 e) = 0
      rw [hc0 k, zero_smul]
    -- the adjoint of the evaluation at `y` vanishes on the direct image
    let N := (Scheme.Modules.pushforward ip).obj ((Scheme.Modules.pullback ip).obj M)
    have hinj : ∀ (W W' : X.Opens) (h : W' ≤ W), y ∈ W' →
        Function.Injective (N.presheaf.map (homOfLE h).op) := by
      intro W W' h hyW'
      have htop : ip ⁻¹ᵁ W' = ip ⁻¹ᵁ W := by
        rw [hmem W' hyW', hmem W (h hyW')]
      have : IsIso ((TopologicalSpace.Opens.map ip.base).map (homOfLE h)) :=
        homOfLE_isIso_of_eq _ htop
      exact (ConcreteCategory.bijective_of_isIso
        (((Scheme.Modules.pullback ip).obj M).presheaf.map
          ((TopologicalSpace.Opens.map ip.base).map (homOfLE h)).op)).1
    have hsub : ∀ (W : X.Opens), y ∉ W → ∀ a b : Γ(N, W), a = b := by
      intro W hW a b
      have h := hnmem W hW
      have : Subsingleton Γ((Scheme.Modules.pullback ip).obj M, ip ⁻¹ᵁ W) := by
        rw [h]
        exact CommRingCat.subsingleton_of_isTerminal
          (Spec (X.residueField y)).sheaf.isTerminalOfEmpty |> fun _ ↦
            Module.subsingleton Γ(Spec (X.residueField y), ⊥) _
      exact this.elim _ _
    have hbasis : ∀ (D : S.Opens) (hD : D ≤ V) (f : Γ(S, V)), D = S.basicOpen f →
        y ∈ π ⁻¹ᵁ D → ∀ m : Γ((Scheme.Modules.pushforward π).obj M, D),
          q.app (π ⁻¹ᵁ D) m = 0 := by
      intro D hD f hDf hyD m
      subst hDf
      let F := (Scheme.Modules.pushforward π).obj M
      haveI : IsLocalization.Away f Γ(S, S.basicOpen f) := hV.isLocalization_basicOpen f
      haveI : IsLocalizedModule (Submonoid.powers f) (F.basicOpenRestrict f) :=
        Scheme.Modules.isLocalizedModule_basicOpenRestrict F hV f
      let b' := b.ofIsLocalizedModule Γ(S, S.basicOpen f) (Submonoid.powers f)
        (F.basicOpenRestrict f)
      have hb' : ∀ k, b' k = F.presheaf.map (homOfLE (S.basicOpen_le f)).op (b k) := fun k ↦
        (b.ofIsLocalizedModule_apply Γ(S, S.basicOpen f) (Submonoid.powers f)
          (F.basicOpenRestrict f) k).trans (Scheme.Modules.basicOpenRestrict_apply F f (b k))
      have hqb : ∀ k, q.app (π ⁻¹ᵁ S.basicOpen f) (b' k) = 0 := by
        intro k
        let W1 : X.Opens := W0 ⊓ π ⁻¹ᵁ S.basicOpen f
        have h10 : W1 ≤ W0 := inf_le_left
        have h1D : W1 ≤ π ⁻¹ᵁ S.basicOpen f := inf_le_right
        apply hinj _ _ h1D ⟨hyW0, hyD⟩
        rw [map_zero]
        have hnat := fun (W W' : X.Opens) (h : W' ≤ W) (s : Γ(M, W)) ↦
          ConcreteCategory.congr_hom (q.mapPresheaf.naturality (homOfLE h).op) s
        have e1 : N.presheaf.map (homOfLE h1D).op (q.app (π ⁻¹ᵁ S.basicOpen f) (b' k)) =
            q.app W1 (M.presheaf.map (homOfLE h1D).op (b' k)) :=
          (hnat _ _ h1D (b' k)).symm
        have e2 : q.app W1 (M.presheaf.map (homOfLE h10).op
              (M.presheaf.map (homOfLE hW0V).op (bX k))) =
            N.presheaf.map (homOfLE h10).op
              (q.app W0 (M.presheaf.map (homOfLE hW0V).op (bX k))) :=
          hnat _ _ h10 _
        have e3 : M.presheaf.map (homOfLE h1D).op (b' k) =
            M.presheaf.map (homOfLE h10).op (M.presheaf.map (homOfLE hW0V).op (bX k)) := by
          rw [hb' k]
          show M.presheaf.map (homOfLE h1D).op
              (M.presheaf.map ((TopologicalSpace.Opens.map π.base).map
                (homOfLE (S.basicOpen_le f))).op (bX k)) = _
          rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
            ← Functor.map_comp, ← Functor.map_comp]
          rfl
        rw [e1, e3, e2, hq0 k, map_zero]
      have hm : m = ∑ k ∈ (b'.repr m).support, b'.repr m k • b' k := by
        conv_lhs => rw [← b'.linearCombination_repr m]
        rfl
      rw [hm]
      change q.app (π ⁻¹ᵁ S.basicOpen f)
        (∑ k ∈ (b'.repr m).support,
          π.app (S.basicOpen f) (b'.repr m k) • (show Γ(M, π ⁻¹ᵁ S.basicOpen f) from b' k)) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Scheme.Modules.Hom.app_smul, hqb k, smul_zero]
    have hpush : ∀ (D : S.Opens) (m : Γ(M, π ⁻¹ᵁ D)), q.app (π ⁻¹ᵁ D) m = 0 := by
      intro D m
      by_cases hyD : y ∈ π ⁻¹ᵁ D
      · have hyD' : π y ∈ D := hyD
        obtain ⟨f, hf, hyf⟩ := hV.exists_basicOpen_le (V := V ⊓ D) ⟨π y, hy, hyD'⟩ hy
        have hfD : S.basicOpen f ≤ D := hf.trans inf_le_right
        have hle : π ⁻¹ᵁ S.basicOpen f ≤ π ⁻¹ᵁ D := fun z hz ↦ hfD hz
        apply hinj _ _ hle hyf
        rw [map_zero]
        have hnat := ConcreteCategory.congr_hom (q.mapPresheaf.naturality (homOfLE hle).op) m
        exact hnat.symm.trans
          (hbasis (S.basicOpen f) (S.basicOpen_le f) f rfl hyf
            (show Γ(M, π ⁻¹ᵁ S.basicOpen f) from M.presheaf.map (homOfLE hle).op m))
      · exact hsub _ hyD _ _
    have hzero : (Scheme.Modules.pushforward π).map q = 0 := by
      ext D m
      exact hpush D m
    have hq_zero : q = 0 := by
      let padj := Scheme.Modules.pullbackPushforwardAdjunction π
      have h1 : padj.counit.app M ≫ q = 0 := by
        have h2 := padj.counit.naturality q
        rw [Functor.id_map] at h2
        rw [← h2, Functor.comp_map, hzero]
        have : (Scheme.Modules.pullback π).map
            (0 : (Scheme.Modules.pushforward π).obj M ⟶ (Scheme.Modules.pushforward π).obj N) = 0 :=
          haveI : (Scheme.Modules.pullback π).Additive :=
            Functor.additive_of_preserves_binary_products _
          Functor.map_zero _ _ _
        rw [this, zero_comp]
      exact (cancel_epi (padj.counit.app M)).mp (h1.trans comp_zero.symm)
    have hid : 𝟙 ((Scheme.Modules.pullback ip).obj M) = 0 := by
      apply (adj.homEquiv M ((Scheme.Modules.pullback ip).obj M)).injective
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
      have : (Scheme.Modules.pushforward ip).map
          (0 : (Scheme.Modules.pullback ip).obj M ⟶ (Scheme.Modules.pullback ip).obj M) = 0 :=
        haveI : (Scheme.Modules.pushforward ip).Additive :=
          Functor.additive_of_preserves_binary_products _
        Functor.map_zero _ _ _
      rw [this, comp_zero]
      exact (Category.comp_id _).trans hq_zero
    -- but the pullback of a line bundle to a point is not zero
    let Mb : InvertibleSheaf X := ⟨M, inferInstance⟩
    have hinv := ((InvertibleSheaf.pullback ip).obj Mb).property
    let N0 := (Scheme.Modules.pullback ip).obj M
    haveI : TauCeti.SheafOfModules.IsInvertible
        (R := (Spec (X.residueField y)).ringCatSheaf) N0 := hinv
    let LT' := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N0
    let z : Spec (X.residueField y) := IsLocalRing.closedPoint (X.residueField y)
    obtain ⟨j', hz⟩ : ∃ j', z ∈ LT'.X j' := by
      have h := (Opens.coversTop_iff (Spec (X.residueField y) : Type u) LT'.X).mp LT'.coversTop
      have hx : z ∈ ⨆ j', LT'.X j' := by
        rw [show ⨆ j', LT'.X j' = ⊤ from h]
        trivial
      exact Opens.mem_iSup.mp hx
    have : Nonempty (LT'.X j') := ⟨⟨z, hz⟩⟩
    have hgen : Scheme.Modules.trivializationGenerator N0 (LT'.iso j') = 0 := by
      have h := congrArg (fun φ : N0 ⟶ N0 ↦
        φ.app (LT'.X j') (Scheme.Modules.trivializationGenerator N0 (LT'.iso j'))) hid
      rw [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at h
      exact h
    have h1 := Scheme.Modules.trivializationCoordinate_trivializationGenerator N0 (LT'.iso j')
    rw [hgen, map_zero] at h1
    exact zero_ne_one h1
  let W : X.Opens := X.basicOpen (c k)
  have hWW0 : W ≤ W0 := X.basicOpen_le _
  refine ⟨k, W, hWW0.trans hW0V, hk, fun W' h s ↦ ?_⟩
  have hW'j : W' ≤ LT.X j := h.trans (hWW0.trans hW0j)
  let d : Γ(X, W') := X.presheaf.map (homOfLE (h.trans hWW0)).op (c k)
  have hd : IsUnit d := by
    have h1 : IsUnit (X.presheaf.map (homOfLE h).op
        (X.presheaf.map (homOfLE (X.basicOpen_le (c k))).op (c k))) :=
      (RingedSpace.isUnit_res_basicOpen X.toRingedSpace (c k)).map
        (X.presheaf.map (homOfLE h).op).hom
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp] at h1
    exact h1
  have hres : M.presheaf.map (homOfLE (h.trans (hWW0.trans hW0V))).op (bX k) =
      d • M.presheaf.map (homOfLE hW'j).op (Scheme.Modules.trivializationGenerator M t) := by
    have h1 := congrArg (M.presheaf.map (homOfLE (h.trans hWW0)).op) (hbc k)
    rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp] at h1
    exact h1
  obtain ⟨a, ha, huniq⟩ := Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator
    M t (homOfLE hW'j) s
  obtain ⟨w, hw⟩ := hd
  refine ⟨a * ↑w⁻¹, ?_, fun a' ha' ↦ ?_⟩
  · dsimp only
    show s = (a * ↑w⁻¹) • M.presheaf.map (homOfLE (h.trans (hWW0.trans hW0V))).op (bX k)
    rw [hres, ← hw, smul_smul, mul_assoc, Units.inv_mul, mul_one]
    exact ha
  · have hb : s = (a' * d) •
        M.presheaf.map (homOfLE hW'j).op (Scheme.Modules.trivializationGenerator M t) := by
      rw [mul_smul, ← hres]
      exact ha'
    rw [← huniq _ hb, ← hw, mul_assoc, Units.mul_inv, mul_one]

end HodgeAtoms
