module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.centred_chart
import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms


/-- The centred toroidal chart of `exists_centred_toroidal_chart`, together with the torus
criterion and the invariance under the torus action of the open of the toric variety. -/
theorem exists_centred_toroidal_chart_action {W : Over (Spec (CommRingCat.of ℂ))}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom]
    [QuasiCompact W.hom] (U : W.left.Opens) {q : W.left}
    (c : ToroidalChartAtPoint W U q) :
    ∃ (S : AddSubmonoid (Fin c.chart.X.rank → ℤ)) (V : W.left.Opens)
      (hqV : q ∈ V) (hV : V ≤ c.chart.V)
      (Y2 : Scheme) (j2 : Y2 ⟶ c.chart.X.X.left) (hj2 : IsOpenImmersion j2)
      (yq2 : Y2) (hq2 : j2 yq2 = c.chart.eta ⟨q, c.chart.p_mem_V⟩)
      (φ : Y2 ≅ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
      (incl : V.toScheme ⟶ c.chart.V.toScheme)
      (hincl : incl ≫ c.chart.V.ι = V.ι)
      (lift : V.toScheme ⟶ Y2)
      (hlift : lift ≫ j2 = incl ≫ c.chart.eta)
      (e : V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
      (he : Etale e) (he_def : e = lift ≫ φ.hom),
      S.FG ∧
      (∀ x (k : ℕ), 0 < k → k • x ∈ S → x ∈ S) ∧
      (∀ x, ∃ a ∈ S, ∃ b ∈ S, x = a - b) ∧
      (∀ x (hx : x ∈ S),
        (¬ IsUnit ((V.toScheme.presheaf.germ ⊤ ⟨q, hqV⟩ trivial).hom
          (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv ≫
            e.appTop).hom (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ))))) ↔ -x ∉ S) ∧
      (∀ v : V.toScheme, v.1 ∈ U ↔
        ∀ x (hx : x ∈ S), IsUnit ((V.toScheme.presheaf.germ ⊤ v trivial).hom
          (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv ≫
            e.appTop).hom (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ))))) ∧
      (φ.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) =
        j2 ≫ c.chart.X.X.hom) ∧
      (∀ p : Y2, j2 p ∈ Set.range c.chart.X.embedding.left ↔
        ∀ x (hx : x ∈ S), AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ) ∉ (φ.hom p).asIdeal) ∧
      (∃ (actionY : ModObj (splitTorusOver (Spec (CommRingCat.of ℂ))
          (ULift (Fin c.chart.X.rank))).X (Over.mk (j2 ≫ c.chart.X.X.hom))),
        letI := actionY
        letI : ModObj (splitTorusOver (Spec (CommRingCat.of ℂ))
          (ULift (Fin c.chart.X.rank))).X c.chart.X.X := c.chart.X.action
        IsModHom (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift (Fin c.chart.X.rank))).X
          (Over.homMk j2 rfl : Over.mk (j2 ≫ c.chart.X.X.hom) ⟶ c.chart.X.X)) := by
  classical
  obtain ⟨S, Y2, j2, hj2, yq2, hq2, φ, hφ, hfgS, hsatS, hgenS, hcentre2, htorus2, hact⟩ :=
    exists_centred_chart c.chart.X (c.chart.eta ⟨q, c.chart.p_mem_V⟩)
  let V : W.left.Opens :=
    c.chart.V ⊓ ⟨Subtype.val '' (c.chart.eta ⁻¹ᵁ j2.opensRange).carrier,
      c.chart.V.ι.isOpenEmbedding.isOpenMap _
        (c.chart.eta ⁻¹ᵁ j2.opensRange).is_open'⟩
  have hqV : q ∈ V := by
    refine ⟨c.chart.p_mem_V, ⟨⟨q, c.chart.p_mem_V⟩, ?_, rfl⟩⟩
    exact ⟨yq2, hq2⟩
  have hV : V ≤ c.chart.V := inf_le_left
  let incl : V.toScheme ⟶ c.chart.V.toScheme :=
    IsOpenImmersion.lift c.chart.V.ι V.ι (by
      rintro w ⟨x, rfl⟩
      exact ⟨⟨x.1, hV x.2⟩, rfl⟩)
  have hincl : incl ≫ c.chart.V.ι = V.ι := IsOpenImmersion.lift_fac _ _ _
  haveI : IsOpenImmersion incl := by
    haveI : IsOpenImmersion (incl ≫ c.chart.V.ι) := by
      rw [hincl]
      infer_instance
    exact IsOpenImmersion.of_comp incl c.chart.V.ι
  let etaW : V.toScheme ⟶ c.chart.X.X.left := incl ≫ c.chart.eta
  haveI : Etale etaW := by
    haveI := c.chart.eta_etale
    exact inferInstanceAs (Etale (incl ≫ c.chart.eta))
  have hrange_etaW : Set.range etaW ⊆ Set.range j2 := by
    rintro w ⟨v, rfl⟩
    obtain ⟨x, hxV', hxeq⟩ := v.2.2
    obtain ⟨y, hy⟩ := hxV'
    refine ⟨y, ?_⟩
    have hinclv : incl v = x := by
      apply Subtype.ext
      have h1 := congrFun (congrArg (fun f => f.base) hincl) v
      simp only [Scheme.Hom.comp_base] at h1
      exact h1.trans hxeq.symm
    show j2 y = etaW v
    show j2 y = c.chart.eta (incl v)
    rw [hinclv]
    exact hy
  let lift : V.toScheme ⟶ Y2 := IsOpenImmersion.lift j2 etaW hrange_etaW
  have hlift : lift ≫ j2 = etaW := IsOpenImmersion.lift_fac _ _ _
  haveI : Etale lift := by
    haveI : Etale (lift ≫ j2) := by
      rw [hlift]
      infer_instance
    exact Etale.of_comp lift j2
  let e : V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)) := lift ≫ φ.hom
  haveI : Etale e := inferInstanceAs (Etale (lift ≫ φ.hom))
  have hincl_apply : ∀ v : V.toScheme, incl v = ⟨v.1, hV v.2⟩ := by
    intro v
    apply Subtype.ext
    have h1 := congrFun (congrArg (fun f => f.base) hincl) v
    simp only [Scheme.Hom.comp_base] at h1
    exact h1
  have hlift_q : lift ⟨q, hqV⟩ = yq2 := by
    apply j2.isOpenEmbedding.injective
    show j2 (lift ⟨q, hqV⟩) = j2 yq2
    rw [hq2]
    show (lift ≫ j2) ⟨q, hqV⟩ = c.chart.eta ⟨q, c.chart.p_mem_V⟩
    rw [hlift]
    show c.chart.eta (incl ⟨q, hqV⟩) = c.chart.eta ⟨q, c.chart.p_mem_V⟩
    exact congrArg _ (hincl_apply ⟨q, hqV⟩)
  -- Germs on `Spec ℂ[S]` are units exactly off the prime ideal of the point.
  have hgerm_spec : ∀ (p : PrimeSpectrum (AddMonoidAlgebra ℂ S))
      (a : AddMonoidAlgebra ℂ S),
      IsUnit (((Spec (CommRingCat.of (AddMonoidAlgebra ℂ S))).presheaf.germ ⊤ p trivial).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv).hom a)) ↔
        a ∉ p.asIdeal := by
    intro p a
    have h1 : (Spec.stalkIso (CommRingCat.of (AddMonoidAlgebra ℂ S)) p).hom
        (((Spec (CommRingCat.of (AddMonoidAlgebra ℂ S))).presheaf.germ ⊤ p trivial).hom
          (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv).hom a)) =
        algebraMap (AddMonoidAlgebra ℂ S) (Localization.AtPrime p.asIdeal) a := by
      have h2 := congrFun (congrArg (fun f => f.hom) (Spec.germ_stalkMapIso_hom (x := p)))
        (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv).hom a)
      simp only [CommRingCat.comp_apply] at h2
      have hinv : (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).hom.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv.hom a) = a := by
        have h4 := congrFun (congrArg (fun f => f.hom)
          (Iso.inv_hom_id (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))))) a
        simpa using h4
      exact h2.trans (congrArg (algebraMap (AddMonoidAlgebra ℂ S)
        (Localization.AtPrime p.asIdeal)) hinv)
    constructor
    · intro hunit
      have hloc : IsUnit (algebraMap (AddMonoidAlgebra ℂ S)
          (Localization.AtPrime p.asIdeal) a) := by
        rw [← h1]
        exact hunit.map _
      exact (IsLocalization.AtPrime.isUnit_to_map_iff _ p.asIdeal a).mp hloc
    · intro hna
      have hloc : IsUnit (algebraMap (AddMonoidAlgebra ℂ S)
          (Localization.AtPrime p.asIdeal) a) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff _ p.asIdeal a).mpr hna
      have h3 : ((Spec (CommRingCat.of (AddMonoidAlgebra ℂ S))).presheaf.germ ⊤ p trivial).hom
          (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv).hom a) =
          (Spec.stalkIso (CommRingCat.of (AddMonoidAlgebra ℂ S)) p).inv.hom
            (algebraMap (AddMonoidAlgebra ℂ S) (Localization.AtPrime p.asIdeal) a) := by
        rw [← h1]
        simp
      rw [h3]
      exact hloc.map _
  have hgerm : ∀ (pt : V.toScheme) (a : AddMonoidAlgebra ℂ S),
      IsUnit ((V.toScheme.presheaf.germ ⊤ pt trivial).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv ≫
          e.appTop).hom a)) ↔ a ∉ (e pt).asIdeal := by
    intro pt a
    have hcomp : (V.toScheme.presheaf.germ ⊤ pt trivial).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv ≫
          e.appTop).hom a) =
        (e.stalkMap pt).hom
          (((Spec (CommRingCat.of (AddMonoidAlgebra ℂ S))).presheaf.germ ⊤ (e pt)
            trivial).hom
            (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv).hom a)) := by
      have h := Scheme.Hom.germ_stalkMap_apply e ⊤ pt trivial
        (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv).hom a)
      exact h.symm
    rw [hcomp]
    constructor
    · intro hunit
      exact (hgerm_spec (e pt) a).mp (IsLocalHom.map_nonunit _ hunit)
    · intro hna
      exact ((hgerm_spec (e pt) a).mpr hna).map _
  have hcentre_final : ∀ x (hx : x ∈ S),
      (¬ IsUnit ((V.toScheme.presheaf.germ ⊤ ⟨q, hqV⟩ trivial).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv ≫
          e.appTop).hom (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ))))) ↔ -x ∉ S := by
    intro x hx
    have heq : e ⟨q, hqV⟩ = φ.hom yq2 := by
      show φ.hom (lift ⟨q, hqV⟩) = φ.hom yq2
      rw [hlift_q]
    exact (not_congr (hgerm ⟨q, hqV⟩ (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ)))).trans
      (by rw [heq]; exact not_not.trans (hcentre2 x hx))
  have htorus_final : ∀ v : V.toScheme, v.1 ∈ U ↔
      ∀ x (hx : x ∈ S), IsUnit ((V.toScheme.presheaf.germ ⊤ v trivial).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv ≫
          e.appTop).hom (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ)))) := by
    intro v
    have step1 : v.1 ∈ U ↔ c.chart.eta ⟨v.1, hV v.2⟩ ∈
        Set.range c.chart.X.embedding.left :=
      c.torus_preimage ⟨v.1, hV v.2⟩
    have step2 : c.chart.eta ⟨v.1, hV v.2⟩ = j2 (lift v) := by
      show c.chart.eta ⟨v.1, hV v.2⟩ = (lift ≫ j2) v
      rw [hlift]
      show c.chart.eta ⟨v.1, hV v.2⟩ = c.chart.eta (incl v)
      rw [hincl_apply]
    have step3 : (∀ x (hx : x ∈ S), AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ) ∉
        (φ.hom (lift v)).asIdeal) ↔
        ∀ x (hx : x ∈ S), IsUnit ((V.toScheme.presheaf.germ ⊤ v trivial).hom
          (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv ≫
            e.appTop).hom (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ)))) := by
      apply forall_congr'
      intro x
      apply forall_congr'
      intro hx
      have heq : e v = φ.hom (lift v) := rfl
      have hg1 := hgerm v (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ))
      rw [heq] at hg1
      exact hg1.symm
    rw [step1, step2, htorus2 (lift v)]
    exact step3
  exact ⟨S, V, hqV, hV, Y2, j2, hj2, yq2, hq2, φ, incl, hincl, lift, hlift, e,
    inferInstance, rfl, hfgS, hsatS, hgenS, hcentre_final, htorus_final, hφ, htorus2, hact⟩

/-- A toroidal chart at a point, restricted to the preimage of a centred toric chart
of its toric variety at the image point: an étale chart into `Spec ℂ[S]` whose
monomials are units exactly on the toroidal open, centred at the point in the sense
of `exists_open_addEquiv_and_unitHom_of_two_charts`. -/
theorem exists_centred_toroidal_chart {W : Over (Spec (CommRingCat.of ℂ))}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom]
    [QuasiCompact W.hom] (U : W.left.Opens) {q : W.left}
    (c : ToroidalChartAtPoint W U q) :
    ∃ (S : AddSubmonoid (Fin c.chart.X.rank → ℤ)) (V : W.left.Opens)
      (hqV : q ∈ V) (hV : V ≤ c.chart.V)
      (Y2 : Scheme) (j2 : Y2 ⟶ c.chart.X.X.left) (hj2 : IsOpenImmersion j2)
      (yq2 : Y2) (hq2 : j2 yq2 = c.chart.eta ⟨q, c.chart.p_mem_V⟩)
      (φ : Y2 ≅ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
      (incl : V.toScheme ⟶ c.chart.V.toScheme)
      (hincl : incl ≫ c.chart.V.ι = V.ι)
      (lift : V.toScheme ⟶ Y2)
      (hlift : lift ≫ j2 = incl ≫ c.chart.eta)
      (e : V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
      (he : Etale e) (he_def : e = lift ≫ φ.hom),
      S.FG ∧
      (∀ x (k : ℕ), 0 < k → k • x ∈ S → x ∈ S) ∧
      (∀ x, ∃ a ∈ S, ∃ b ∈ S, x = a - b) ∧
      (∀ x (hx : x ∈ S),
        (¬ IsUnit ((V.toScheme.presheaf.germ ⊤ ⟨q, hqV⟩ trivial).hom
          (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv ≫
            e.appTop).hom (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ))))) ↔ -x ∉ S) ∧
      (∀ v : V.toScheme, v.1 ∈ U ↔
        ∀ x (hx : x ∈ S), IsUnit ((V.toScheme.presheaf.germ ⊤ v trivial).hom
          (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv ≫
            e.appTop).hom (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ))))) := by
  obtain ⟨S, V, hqV, hV, Y2, j2, hj2, yq2, hq2, φ, incl, hincl, lift, hlift, e, he, he_def,
    hfg, hsat, hgen, hcentre, hU, -, -, -⟩ := exists_centred_toroidal_chart_action U c
  exact ⟨S, V, hqV, hV, Y2, j2, hj2, yq2, hq2, φ, incl, hincl, lift, hlift, e, he, he_def,
    hfg, hsat, hgen, hcentre, hU⟩

end HodgeAtoms
