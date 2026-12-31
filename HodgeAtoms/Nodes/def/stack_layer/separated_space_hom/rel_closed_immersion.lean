module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.alg_space_separated_of_diagonal_closed_map
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- If an étale presentation of an algebraic space `F` over a scheme `T` has a
representing scheme for its relation (maps to the chart scheme determined by, and
determining maps into, the relation, with the two chart maps agreeing in `F`)
whose map to the fibre square of the chart projection is a closed immersion, then
`F ⟶ T` is separated. The representing scheme is only used through scheme maps:
every scheme maps into it exactly as the pair of chart maps over `F` does. -/
@[blueprint "isSeparatedHom_of_schemeRelClosedImmersion"]
theorem isSeparatedHom_of_schemeRelClosedImmersion {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) {T : Scheme.{u}} (q : F ⟶ yoneda.obj T)
    (π : EtalePresentation F) {Rel' : Scheme.{u}} (p1' p2' : Rel' ⟶ π.U)
    (hcond : yoneda.map p1' ≫ π.a = yoneda.map p2' ≫ π.a)
    (hext : ∀ {Z : Scheme.{u}} (a b : Z ⟶ Rel'), a ≫ p1' = b ≫ p1' → a ≫ p2' = b ≫ p2' →
      a = b)
    (hlift : ∀ {Z : Scheme.{u}} (t1 t2 : Z ⟶ π.U),
      yoneda.map t1 ≫ π.a = yoneda.map t2 ≫ π.a → ∃ δ : Z ⟶ Rel', δ ≫ p1' = t1 ∧ δ ≫ p2' = t2)
    (ψ' : Rel' ⟶ pullback (yoneda.preimage (π.a ≫ q)) (yoneda.preimage (π.a ≫ q)))
    (hψ1 : ψ' ≫ pullback.fst (yoneda.preimage (π.a ≫ q)) (yoneda.preimage (π.a ≫ q)) = p1')
    (hψ2 : ψ' ≫ pullback.snd (yoneda.preimage (π.a ≫ q)) (yoneda.preimage (π.a ≫ q)) = p2')
    (hψ : IsClosedImmersion ψ') :
    IsSeparatedHom q := by
  classical
  have hr : yoneda.map (yoneda.preimage (π.a ≫ q)) = π.a ≫ q := yoneda.map_preimage _
  -- Every scheme base change of the diagonal is a closed map.
  have hclosed : ∀ (V Pd : Scheme.{u}) (g : yoneda.obj V ⟶ pullback q q)
      (fst : yoneda.obj Pd ⟶ F) (snd : Pd ⟶ V),
      IsPullback fst (yoneda.map snd) (pullback.diagonal q) g → IsClosedMap snd := by
    intro V Pd g fst snd hpb
    have hrep := π.isEtaleAtlas.relativelyRepresentable
    set g1 : yoneda.obj V ⟶ F := g ≫ pullback.fst q q with hg1def
    set g2 : yoneda.obj V ⟶ F := g ≫ pullback.snd q q with hg2def
    have hgq : g1 ≫ q = g2 ≫ q := by
      rw [hg1def, hg2def, Category.assoc, Category.assoc, pullback.condition]
    -- Two-step pullback of the atlas along the two components of `g`.
    set V1 : Scheme.{u} := hrep.pullback g1 with hV1def
    set s1 : V1 ⟶ V := hrep.snd g1 with hs1def
    set c1 : V1 ⟶ π.U := hrep.fst' g1 with hc1def
    haveI : Etale s1 := π.isEtaleAtlas.etale_snd g1
    haveI : Surjective s1 := π.isEtaleAtlas.surjective_snd g1
    have hw1 : yoneda.map c1 ≫ π.a = yoneda.map s1 ≫ g1 := (hrep.isPullback' g1).w
    set w2 : yoneda.obj V1 ⟶ F := yoneda.map s1 ≫ g2 with hw2def
    set Q : Scheme.{u} := hrep.pullback w2 with hQdef
    set s2 : Q ⟶ V1 := hrep.snd w2 with hs2def
    set c2 : Q ⟶ π.U := hrep.fst' w2 with hc2def
    haveI : Etale s2 := π.isEtaleAtlas.etale_snd w2
    haveI : Surjective s2 := π.isEtaleAtlas.surjective_snd w2
    set φ : Q ⟶ V := s2 ≫ s1 with hφdef
    haveI : Etale φ := inferInstance
    haveI : Surjective φ := inferInstance
    set c1Q : Q ⟶ π.U := s2 ≫ c1 with hc1Qdef
    have hc1Q : yoneda.map c1Q ≫ π.a = yoneda.map φ ≫ g1 := by
      have e1 : yoneda.map c1Q ≫ π.a = yoneda.map s2 ≫ (yoneda.map c1 ≫ π.a) := by
        rw [hc1Qdef, yoneda.map_comp, Category.assoc]
      rw [e1, hw1, ← Category.assoc, ← yoneda.map_comp, ← hφdef]
    have hc2 : yoneda.map c2 ≫ π.a = yoneda.map φ ≫ g2 := by
      have e2 := (hrep.isPullback' w2).w
      simp only [hc2def, hs2def, hw2def] at e2
      rw [e2, ← Category.assoc, ← yoneda.map_comp, ← hφdef]
    -- The map from the cover to the fibre square of the chart.
    have hcr : c1Q ≫ (yoneda.preimage (π.a ≫ q)) = c2 ≫ (yoneda.preimage (π.a ≫ q)) := by
      apply yoneda.map_injective
      have e1 : yoneda.map (c1Q ≫ (yoneda.preimage (π.a ≫ q))) = yoneda.map φ ≫ (g1 ≫ q) := by
        rw [yoneda.map_comp c1Q (yoneda.preimage (π.a ≫ q)), hr, ← Category.assoc, hc1Q, Category.assoc]
      have e2 : yoneda.map (c2 ≫ (yoneda.preimage (π.a ≫ q))) = yoneda.map φ ≫ (g2 ≫ q) := by
        rw [yoneda.map_comp c2 (yoneda.preimage (π.a ≫ q)), hr, ← Category.assoc, hc2, Category.assoc]
      rw [e1, e2, hgq]
    set c : Q ⟶ pullback (yoneda.preimage (π.a ≫ q)) (yoneda.preimage (π.a ≫ q)) := pullback.lift c1Q c2 hcr with hcdef
    have hc1eq : c ≫ pullback.fst (yoneda.preimage (π.a ≫ q)) (yoneda.preimage (π.a ≫ q)) = c1Q := pullback.lift_fst _ _ _
    have hc2eq : c ≫ pullback.snd (yoneda.preimage (π.a ≫ q)) (yoneda.preimage (π.a ≫ q)) = c2 := pullback.lift_snd _ _ _
    -- The base change of `snd` along the cover.
    set PdQ : Scheme.{u} := pullback φ snd with hPdQdef
    set πQ : PdQ ⟶ Q := pullback.fst φ snd with hπQdef
    set πPd : PdQ ⟶ Pd := pullback.snd φ snd with hπPddef
    have hπcond : πQ ≫ φ = πPd ≫ snd := pullback.condition
    -- Components of the diagonal pullback after base change to the cover.
    have hcomp1 : yoneda.map πPd ≫ fst = yoneda.map (πQ ≫ c1Q) ≫ π.a := by
      have hw : fst ≫ pullback.diagonal q = yoneda.map snd ≫ g := hpb.w
      have h := congrArg (· ≫ pullback.fst q q) hw
      simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id] at h
      calc yoneda.map πPd ≫ fst
          = yoneda.map πPd ≫ (yoneda.map snd ≫ g1) := by rw [h]
        _ = yoneda.map (πQ ≫ c1Q) ≫ π.a := by
            rw [← Category.assoc, ← yoneda.map_comp πPd snd, ← hπcond, yoneda.map_comp πQ φ,
              Category.assoc, ← hc1Q, ← Category.assoc, ← yoneda.map_comp πQ c1Q]
    have hcomp2 : yoneda.map πPd ≫ fst = yoneda.map (πQ ≫ c2) ≫ π.a := by
      have hw : fst ≫ pullback.diagonal q = yoneda.map snd ≫ g := hpb.w
      have h := congrArg (· ≫ pullback.snd q q) hw
      simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id] at h
      calc yoneda.map πPd ≫ fst
          = yoneda.map πPd ≫ (yoneda.map snd ≫ g2) := by rw [h]
        _ = yoneda.map (πQ ≫ c2) ≫ π.a := by
            rw [← Category.assoc, ← yoneda.map_comp πPd snd, ← hπcond, yoneda.map_comp πQ φ,
              Category.assoc, ← hc2, ← Category.assoc, ← yoneda.map_comp πQ c2]
    obtain ⟨δQ, hδQ1, hδQ2⟩ := hlift (πQ ≫ c1Q) (πQ ≫ c2) (hcomp1.symm.trans hcomp2)
    -- The square from the base-changed diagonal pullback to the relation is a pullback.
    have hsq : IsPullback δQ πQ ψ' c := by
      have hw : δQ ≫ ψ' = πQ ≫ c := by
        apply pullback.hom_ext
        · rw [Category.assoc, hψ1, hδQ1, Category.assoc, hc1eq]
        · rw [Category.assoc, hψ2, hδQ2, Category.assoc, hc2eq]
      refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk δQ πQ hw)
        (fun s => ?_))
      have hfstcomp : s.fst ≫ p1' = s.snd ≫ c1Q := by
        have h := congrArg (· ≫ pullback.fst (yoneda.preimage (π.a ≫ q)) (yoneda.preimage (π.a ≫ q))) s.condition
        simp only [Category.assoc] at h
        rw [hψ1, hc1eq] at h
        exact h
      have hsndcomp : s.fst ≫ p2' = s.snd ≫ c2 := by
        have h := congrArg (· ≫ pullback.snd (yoneda.preimage (π.a ≫ q)) (yoneda.preimage (π.a ≫ q))) s.condition
        simp only [Category.assoc] at h
        rw [hψ2, hc2eq] at h
        exact h
      have hdiagcond : (yoneda.map (s.fst ≫ p1') ≫ π.a) ≫ pullback.diagonal q =
          yoneda.map (s.snd ≫ φ) ≫ g := by
        apply pullback.hom_ext
        · have key1 : yoneda.map (s.fst ≫ p1') ≫ π.a =
              yoneda.map (s.snd ≫ φ) ≫ g ≫ pullback.fst q q := by
            calc yoneda.map (s.fst ≫ p1') ≫ π.a
                = yoneda.map (s.snd ≫ c1Q) ≫ π.a := by rw [hfstcomp]
              _ = yoneda.map s.snd ≫ (yoneda.map φ ≫ g1) := by
                  rw [yoneda.map_comp, Category.assoc, hc1Q]
              _ = yoneda.map (s.snd ≫ φ) ≫ g ≫ pullback.fst q q := by
                  simp only [yoneda.map_comp, Category.assoc, hg1def, hφdef]
          simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id]
          exact key1
        · have key2 : yoneda.map (s.fst ≫ p1') ≫ π.a =
              yoneda.map (s.snd ≫ φ) ≫ g ≫ pullback.snd q q := by
            calc yoneda.map (s.fst ≫ p1') ≫ π.a
                = yoneda.map (s.fst ≫ p2') ≫ π.a := by
                    rw [yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc, hcond]
              _ = yoneda.map (s.snd ≫ c2) ≫ π.a := by rw [hsndcomp]
              _ = yoneda.map s.snd ≫ (yoneda.map φ ≫ g2) := by
                  rw [yoneda.map_comp, Category.assoc, hc2]
              _ = yoneda.map (s.snd ≫ φ) ≫ g ≫ pullback.snd q q := by
                  simp only [yoneda.map_comp, Category.assoc, hg2def, hφdef]
          simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
          exact key2
      set lam : yoneda.obj s.pt ⟶ yoneda.obj Pd :=
        hpb.lift (yoneda.map (s.fst ≫ p1') ≫ π.a) (yoneda.map (s.snd ≫ φ)) hdiagcond with hlamdef
      set lams : s.pt ⟶ Pd := yoneda.preimage lam with hlamsdef
      have hlams : yoneda.map lams = lam := yoneda.map_preimage lam
      have hlamfst : lam ≫ fst = yoneda.map (s.fst ≫ p1') ≫ π.a :=
        hpb.lift_fst _ _ _
      have hlamsnd : lam ≫ yoneda.map snd = yoneda.map (s.snd ≫ φ) :=
        hpb.lift_snd _ _ _
      have hlamcond : lams ≫ snd = s.snd ≫ φ := by
        apply yoneda.map_injective
        calc yoneda.map (lams ≫ snd) = lam ≫ yoneda.map snd := by
              rw [yoneda.map_comp, hlams]
          _ = yoneda.map (s.snd ≫ φ) := hlamsnd
      set μ : s.pt ⟶ PdQ := pullback.lift s.snd lams hlamcond.symm with hμdef
      have hμQ : μ ≫ πQ = s.snd := pullback.lift_fst _ _ _
      have hμPd : μ ≫ πPd = lams := pullback.lift_snd _ _ _
      refine ⟨μ, ?_, hμQ, ?_⟩
      · apply hext
        · have e1 : (μ ≫ δQ) ≫ p1' = s.snd ≫ c1Q := by
            rw [Category.assoc, hδQ1, ← Category.assoc, hμQ]
          show (μ ≫ δQ) ≫ p1' = s.fst ≫ p1'
          rw [e1, hfstcomp]
        · have e2 : (μ ≫ δQ) ≫ p2' = s.snd ≫ c2 := by
            rw [Category.assoc, hδQ2, ← Category.assoc, hμQ]
          show (μ ≫ δQ) ≫ p2' = s.fst ≫ p2'
          rw [e2, hsndcomp]
      · intro m hmδ hmQ
        have hmδ' : m ≫ δQ = s.fst := hmδ
        have hmQ' : m ≫ πQ = s.snd := hmQ
        have hmPd : m ≫ πPd = μ ≫ πPd := by
          apply yoneda.map_injective
          rw [hμPd, hlams]
          apply hpb.hom_ext
          · calc (yoneda.map (m ≫ πPd)) ≫ fst
                = yoneda.map (m ≫ δQ) ≫ yoneda.map p1' ≫ π.a := by
                  rw [yoneda.map_comp, Category.assoc, hcomp1, ← Category.assoc,
                    ← yoneda.map_comp, ← hδQ1, yoneda.map_comp, Category.assoc,
                    ← Category.assoc, ← yoneda.map_comp, ← Category.assoc,
                    yoneda.map_comp, Category.assoc]
              _ = lam ≫ fst := by
                  rw [hmδ', ← Category.assoc, ← yoneda.map_comp, hlamfst]
          · calc (yoneda.map (m ≫ πPd)) ≫ yoneda.map snd
                  = yoneda.map (m ≫ πQ) ≫ yoneda.map φ := by
                    rw [yoneda.map_comp, Category.assoc, ← yoneda.map_comp, ← hπcond,
                      yoneda.map_comp, yoneda.map_comp, ← Category.assoc, ← yoneda.map_comp]
                _ = lam ≫ yoneda.map snd := by
                    rw [hmQ', ← yoneda.map_comp, ← hlamsnd]
        exact pullback.hom_ext (by show m ≫ πQ = μ ≫ πQ; rw [hmQ', hμQ]) hmPd
    -- Hence the base change of `snd` along the cover is a closed immersion.
    haveI : MorphismProperty.RespectsIso (MorphismProperty.presheaf @IsClosedImmersion) :=
      MorphismProperty.relative_respectsIso _
    have hψpres : MorphismProperty.presheaf @IsClosedImmersion (yoneda.map ψ') :=
      MorphismProperty.relative_map hψ
    have hpbψ : IsPullback (yoneda.map (hψpres.rep.fst' (yoneda.map c)))
        (yoneda.map (hψpres.rep.snd (yoneda.map c)))
        (yoneda.map ψ') (yoneda.map c) := hψpres.rep.isPullback' _
    have hclosedpb : IsClosedImmersion (hψpres.rep.snd (yoneda.map c)) :=
      hψpres.property_snd _
    have hpresπQ : MorphismProperty.presheaf @IsClosedImmersion (yoneda.map πQ) := by
      rw [← (hsq.map yoneda).isoIsPullback_hom_snd _ _ hpbψ]
      exact MorphismProperty.RespectsIso.precomp _
        ((hsq.map yoneda).isoIsPullback _ _ hpbψ).hom _
        (MorphismProperty.relative_map hclosedpb)
    have hπQclosed : IsClosedImmersion πQ := MorphismProperty.of_relative_map hpresπQ
    haveI := hπQclosed
    have hπQmap : IsClosedMap πQ := Scheme.Hom.isClosedMap πQ
    -- Closedness descends along the étale surjective cover `φ`.
    intro U hU
    have hφsurj : Function.Surjective ⇑φ := by
      exact (inferInstance : Surjective φ).surj
    have hφquot : Topology.IsQuotientMap (⇑φ) :=
      IsOpenMap.isQuotientMap (Scheme.Hom.isOpenMap φ) φ.continuous hφsurj
    have hset : (⇑φ) ⁻¹' (⇑snd '' U) = ⇑πQ '' ((⇑πPd) ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨x, hxU, hxy⟩
        obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback y x hxy.symm
        exact ⟨z, by show πPd z ∈ U; rw [show πPd z = x from hz2]; exact hxU, hz1⟩
      · rintro ⟨z, hz, rfl⟩
        refine ⟨πPd z, show πPd z ∈ U from hz, ?_⟩
        exact (Scheme.Hom.comp_apply πPd snd z).symm.trans
          ((congrArg (fun t => t z) hπcond).symm.trans (Scheme.Hom.comp_apply πQ φ z))
    have hclosedpre : IsClosed ((⇑φ) ⁻¹' (⇑snd '' U)) := by
      rw [hset]
      exact hπQmap _ (hU.preimage πPd.continuous)
    exact ((Topology.isQuotientMap_iff_isClosed.mp hφquot).2 _).mpr hclosedpre
  -- Apply the algebraic-space diagonal criterion.
  refine algSpace_isSeparatedHom_of_diagonal_isClosedMap ⟨F, hF⟩ ⟨q⟩ ?_
  intro V Pd g fst snd hpb
  exact hclosed V Pd g fst snd hpb

end HodgeAtoms.Stack
