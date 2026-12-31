module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.chart_pairs

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

universe u

local notation "GradedChart" j:arg =>
  Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered (Scheme.Hom.ker j))

variable {U U' P P' : Scheme.{u}}
  {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
  [IsClosedImmersion i] [IsClosedImmersion i'] [Etale h] [Smooth q]
  (eq : i' ≫ q = h ≫ i)

set_option backward.isDefEq.respectTransparency false in
/-- The open cover of an associated graded chart by the charts over affine
opens mapping into a fixed affine open of the ambient scheme, used to glue
the chart component of the normal cone functorial map. -/
private noncomputable def chartComponentCover (O' : P'.affineOpens) :
    (Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded)).OpenCover :=
  Scheme.Cover.mkOfCovers
    {p : P.affineOpens × P'.AffineZariskiSite //
      ∃ k : p.2 ⟶ (O' : P'.AffineZariskiSite), p.2.toOpens ≤ q ⁻¹ᵁ p.1.1}
    (fun p => Spec (CommRingCat.of (i'.ker.ideal p.1.2).AssociatedGraded))
    (fun p => (GradedChart i').functor.map p.2.choose) (by
      intro z
      obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset
        (U := (⊤ : P.Opens))
        (x := q ((GradedChart i').toBase ((GradedChart i').cover.f O' z))) (by simp)
      obtain ⟨O'', k, hxO'', hO''le⟩ := exists_basicOpen_le_site
        ((GradedChart i').toBase ((GradedChart i').cover.f O' z)) O'
        (toBase_cover_mem O' z) (q ⁻¹ᵁ V) hxV
      obtain ⟨w, hw⟩ := exists_preimage_chart k z hxO''
      exact ⟨⟨(⟨V, hV⟩, O''), ⟨k, hO''le⟩⟩, w, hw⟩) (fun p => inferInstance)

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the chart components of the normal cone functorial map on
overlaps of the chart cover: the two chart maps agree on the overlap. -/
private theorem chartComponentCover_compat (O' : P'.affineOpens) :
    ∀ tp tq : (chartComponentCover O').I₀,
      pullback.fst ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) ≫
          (Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
            ((q.app tp.1.1.1 ≫ P'.presheaf.map (homOfLE tp.2.choose_spec).op).hom)
            (ideal_le_comap_pair eq tp.1.1 tp.1.2 tp.2.choose_spec))) ≫
            (GradedChart i).cover.f tp.1.1) =
        pullback.snd ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) ≫
          (Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
            ((q.app tq.1.1.1 ≫ P'.presheaf.map (homOfLE tq.2.choose_spec).op).hom)
            (ideal_le_comap_pair eq tq.1.1 tq.1.2 tq.2.choose_spec))) ≫
            (GradedChart i).cover.f tq.1.1) := by
  · intro tp tq
    apply Scheme.hom_ext_of_forall
    intro z
    have h𝒰p : (chartComponentCover O').f tp = (GradedChart i').functor.map tp.2.choose := rfl
    have h𝒰q : (chartComponentCover O').f tq = (GradedChart i').functor.map tq.2.choose := rfl
    have hw : (chartComponentCover O').f tp (pullback.fst ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) z) =
        (chartComponentCover O').f tq (pullback.snd ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) z) := by
      have h := congrArg (fun f : (pullback ((chartComponentCover O').f tp) ((chartComponentCover O').f tq)) ⟶
          Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded) => f z)
        (pullback.condition (f := (chartComponentCover O').f tp) (g := (chartComponentCover O').f tq))
      simpa only [Scheme.Hom.comp_apply] using h
    set b := (GradedChart i').toBase ((GradedChart i').cover.f (O' : P'.AffineZariskiSite)
      ((chartComponentCover O').f tp (pullback.fst ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) z))) with hbdef
    have hcovp : (GradedChart i').cover.f (O' : P'.AffineZariskiSite)
          ((chartComponentCover O').f tp (pullback.fst ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) z)) =
        (GradedChart i').cover.f tp.1.2 (pullback.fst ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) z) := by
      have h := congrArg (fun f : (GradedChart i').functor.obj tp.1.2 ⟶
          (GradedChart i').glued => f (pullback.fst ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) z))
        (colimit.w (GradedChart i').functor tp.2.choose)
      simp only [Scheme.Hom.comp_apply] at h
      exact h
    have hcovq : (GradedChart i').cover.f (O' : P'.AffineZariskiSite)
          ((chartComponentCover O').f tq (pullback.snd ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) z)) =
        (GradedChart i').cover.f tq.1.2 (pullback.snd ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) z) := by
      have h := congrArg (fun f : (GradedChart i').functor.obj tq.1.2 ⟶
          (GradedChart i').glued => f (pullback.snd ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) z))
        (colimit.w (GradedChart i').functor tq.2.choose)
      simp only [Scheme.Hom.comp_apply] at h
      exact h
    have hb₁ : b ∈ tp.1.2.toOpens := by
      rw [hbdef, hcovp]
      exact toBase_cover_mem ⟨tp.1.2.toOpens, tp.1.2.property⟩ _
    have hb₂ : b ∈ tq.1.2.toOpens := by
      rw [hbdef, hw, hcovq]
      exact toBase_cover_mem ⟨tq.1.2.toOpens, tq.1.2.property⟩ _
    have hqbp : q b ∈ tp.1.1.1 := tp.2.choose_spec hb₁
    have hqbq : q b ∈ tq.1.1.1 := tq.2.choose_spec hb₂
    obtain ⟨fP, gP, heP, hqbV₀⟩ := exists_basicOpen_le_affine_inter
      tp.1.1.2 tq.1.1.2 (q b) ⟨hqbp, hqbq⟩
    obtain ⟨O'''', k₁'', hb'''', hle''''⟩ := exists_basicOpen_le_site b
      ⟨tp.1.2.toOpens, tp.1.2.property⟩ hb₁
      (tp.1.2.toOpens ⊓ tq.1.2.toOpens ⊓ q ⁻¹ᵁ (Scheme.AffineZariskiSite.basicOpen (tp.1.1 : P.AffineZariskiSite) fP).toOpens)
      ⟨⟨hb₁, hb₂⟩, hqbV₀⟩
    obtain ⟨ftq, gO, he, hbW₁⟩ := exists_basicOpen_le_affine_inter
      tq.1.2.property O''''.property b ⟨hb₂, hb''''⟩
    have k_tp : tq.1.2.basicOpen ftq ⟶ tp.1.2 :=
      (eqToHom (Subtype.ext (by exact he)) ≫ homOfLE (O''''.basicOpen_le gO)) ≫ k₁''
    have k_tq : tq.1.2.basicOpen ftq ⟶ tq.1.2 :=
      homOfLE (tq.1.2.basicOpen_le ftq)
    have hbW₁' : b ∈ (tq.1.2.basicOpen ftq).toOpens := hbW₁
    have hW₁le : (tq.1.2.basicOpen ftq).toOpens ≤ O''''.toOpens := by
      show P'.basicOpen ftq ≤ O''''.toOpens
      rw [he]
      exact P'.basicOpen_le gO
    have le₁'' : (tq.1.2.basicOpen ftq).toOpens ≤ q ⁻¹ᵁ tp.1.1.1 :=
      le_trans (le_trans hW₁le (le_trans hle'''' inf_le_left))
        (le_trans inf_le_left tp.2.choose_spec)
    have le₂'' : (tq.1.2.basicOpen ftq).toOpens ≤ q ⁻¹ᵁ tq.1.1.1 :=
      le_trans (P'.basicOpen_le ftq) tq.2.choose_spec
    have leV : (tq.1.2.basicOpen ftq).toOpens ≤ q ⁻¹ᵁ (Scheme.AffineZariskiSite.basicOpen (tp.1.1 : P.AffineZariskiSite) fP).toOpens :=
      le_trans hW₁le (le_trans hle'''' inf_le_right)
    have hbW₁'' : (GradedChart i').toBase ((GradedChart i').cover.f tp.1.2
        (pullback.fst ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) z)) ∈ (tq.1.2.basicOpen ftq).toOpens := by
      rw [hbdef, hcovp] at hbW₁'
      exact hbW₁'
    obtain ⟨w''', hw'''⟩ := exists_preimage_chart k_tp (pullback.fst ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) z) hbW₁''
    have hw₂ : (GradedChart i').functor.map k_tq w''' = pullback.snd ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) z := by
      haveI : IsOpenImmersion ((GradedChart i').functor.map tq.2.choose) := by
        apply MorphismProperty.of_isPullback ((GradedChart i').equifibered tq.2.choose).flip
        exact Scheme.Cover.property_trans (Scheme.AffineZariskiSite.directedCover P') tq.2.choose
      apply Scheme.Hom.injective ((GradedChart i').functor.map tq.2.choose)
      calc (GradedChart i').functor.map tq.2.choose ((GradedChart i').functor.map k_tq w''')
          = (GradedChart i').functor.map (k_tq ≫ tq.2.choose) w''' := by
            simp only [←Scheme.Hom.comp_apply, ←Functor.map_comp]
        _ = (GradedChart i').functor.map tp.2.choose (pullback.fst ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) z) := by
            rw [show k_tq ≫ tq.2.choose = k_tp ≫ tp.2.choose from Subsingleton.elim _ _,
              Functor.map_comp, Scheme.Hom.comp_apply, hw'''] <;> rfl
        _ = (GradedChart i').functor.map tq.2.choose (pullback.snd ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) z) := hw
    have hℓ : (GradedChart i').functor.map k_tp ≫ (chartComponentCover O').f tp =
        (GradedChart i').functor.map k_tq ≫ (chartComponentCover O').f tq := by
      rw [h𝒰p, h𝒰q, ←Functor.map_comp, ←Functor.map_comp,
        show k_tp ≫ tp.2.choose = k_tq ≫ tq.2.choose from Subsingleton.elim _ _]
    obtain ⟨ℓ, hℓfst, hℓsnd⟩ : ∃ ℓ : (GradedChart i').functor.obj (tq.1.2.basicOpen ftq) ⟶
          pullback ((chartComponentCover O').f tp) ((chartComponentCover O').f tq),
        ℓ ≫ pullback.fst ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) =
            (GradedChart i').functor.map k_tp ∧
          ℓ ≫ pullback.snd ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) =
            (GradedChart i').functor.map k_tq :=
      ⟨pullback.lift _ _ hℓ, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    haveI : IsOpenImmersion ((GradedChart i').functor.map k_tp) := by
      apply MorphismProperty.of_isPullback ((GradedChart i').equifibered k_tp).flip
      exact Scheme.Cover.property_trans (Scheme.AffineZariskiSite.directedCover P') k_tp
    haveI : IsOpenImmersion (pullback.fst ((chartComponentCover O').f tp) ((chartComponentCover O').f tq)) := by
      apply MorphismProperty.of_isPullback (IsPullback.of_hasPullback ((chartComponentCover O').f tp) ((chartComponentCover O').f tq)).flip
      rw [h𝒰q]
      apply MorphismProperty.of_isPullback ((GradedChart i').equifibered tq.2.choose).flip
      exact Scheme.Cover.property_trans (Scheme.AffineZariskiSite.directedCover P') tq.2.choose
    have hℓz : ℓ w''' = z := by
      apply Scheme.Hom.injective
        (pullback.fst ((chartComponentCover O').f tp) ((chartComponentCover O').f tq))
      rw [← Scheme.Hom.comp_apply, hℓfst]
      exact hw'''
    haveI : IsOpenImmersion (ℓ ≫ pullback.fst ((chartComponentCover O').f tp) ((chartComponentCover O').f tq)) := by
      rw [hℓfst]
      infer_instance
    haveI : IsOpenImmersion ℓ :=
      IsOpenImmersion.of_comp ℓ (pullback.fst ((chartComponentCover O').f tp) ((chartComponentCover O').f tq))
    have kVtp : Scheme.AffineZariskiSite.basicOpen (tp.1.1 : P.AffineZariskiSite) fP ⟶ (tp.1.1 : P.AffineZariskiSite) :=
      homOfLE (Scheme.AffineZariskiSite.basicOpen_le (tp.1.1 : P.AffineZariskiSite) fP)
    have kVtq : Scheme.AffineZariskiSite.basicOpen (tp.1.1 : P.AffineZariskiSite) fP ⟶ (tq.1.1 : P.AffineZariskiSite) :=
      eqToHom (Subtype.ext (by exact heP)) ≫ homOfLE (Scheme.AffineZariskiSite.basicOpen_le (tq.1.1 : P.AffineZariskiSite) gP)
    have hcovVtp : (GradedChart i).cover.f (Scheme.AffineZariskiSite.basicOpen (tp.1.1 : P.AffineZariskiSite) fP) =
        (GradedChart i).functor.map kVtp ≫ (GradedChart i).cover.f tp.1.1 :=
      (colimit.w (GradedChart i).functor kVtp).symm
    have hcovVtq : (GradedChart i).cover.f (Scheme.AffineZariskiSite.basicOpen (tp.1.1 : P.AffineZariskiSite) fP) =
        (GradedChart i).functor.map kVtq ≫ (GradedChart i).cover.f tq.1.1 :=
      (colimit.w (GradedChart i).functor kVtq).symm
    obtain ⟨hrVtp, hfunVtp⟩ := functor_map_homOfLE i.ker kVtp
    obtain ⟨hrVtq, hfunVtq⟩ := functor_map_homOfLE i.ker kVtq
    refine ⟨ℓ.opensRange, ⟨w''', hℓz⟩, ?_⟩
    apply (cancel_epi ℓ.isoOpensRange.hom).mp
    calc ℓ.isoOpensRange.hom ≫ (ℓ.opensRange.ι ≫ (pullback.fst ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) ≫
            (Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
              ((q.app tp.1.1.1 ≫ P'.presheaf.map (homOfLE tp.2.choose_spec).op).hom)
              (ideal_le_comap_pair eq tp.1.1 tp.1.2 tp.2.choose_spec))) ≫
              (GradedChart i).cover.f tp.1.1)))
        = ℓ ≫ (pullback.fst ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) ≫
            (Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
              ((q.app tp.1.1.1 ≫ P'.presheaf.map (homOfLE tp.2.choose_spec).op).hom)
              (ideal_le_comap_pair eq tp.1.1 tp.1.2 tp.2.choose_spec))) ≫
              (GradedChart i).cover.f tp.1.1)) := by
          rw [←Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
      _ = (GradedChart i').functor.map k_tp ≫
            (Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
              ((q.app tp.1.1.1 ≫ P'.presheaf.map (homOfLE tp.2.choose_spec).op).hom)
              (ideal_le_comap_pair eq tp.1.1 tp.1.2 tp.2.choose_spec))) ≫
              (GradedChart i).cover.f tp.1.1) := by
          rw [←Category.assoc, hℓfst]
      _ = Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
            ((q.app (Scheme.AffineZariskiSite.basicOpen (tp.1.1 : P.AffineZariskiSite) fP).toOpens ≫
              P'.presheaf.map (homOfLE leV).op).hom)
            (ideal_le_comap_pair eq ⟨(Scheme.AffineZariskiSite.basicOpen (tp.1.1 : P.AffineZariskiSite) fP).toOpens,
              (Scheme.AffineZariskiSite.basicOpen (tp.1.1 : P.AffineZariskiSite) fP).property⟩ (tq.1.2.basicOpen ftq) leV))) ≫
          (GradedChart i).cover.f (Scheme.AffineZariskiSite.basicOpen (tp.1.1 : P.AffineZariskiSite) fP) := by
          rw [←Category.assoc, specMap_grMap_restr_source eq tp.1.1 k_tp tp.2.choose_spec le₁'',
            hcovVtp, ←Category.assoc, hfunVtp, ←Spec.map_comp, ←CommRingCat.ofHom_comp,
            Ideal.AssociatedGraded.map_comp _ _
              (ideal_le_comap_pair eq ⟨(Scheme.AffineZariskiSite.basicOpen (tp.1.1 : P.AffineZariskiSite) fP).toOpens,
                (Scheme.AffineZariskiSite.basicOpen (tp.1.1 : P.AffineZariskiSite) fP).property⟩ (tq.1.2.basicOpen ftq) leV) hrVtp
              (by rw [grMap_comp_restr_ring (Scheme.AffineZariskiSite.toOpens_mono (leOfHom kVtp)) le₁'' leV]; exact ideal_le_comap_pair eq tp.1.1 (tq.1.2.basicOpen ftq) le₁'')]
          simp only [grMap_comp_restr_ring (Scheme.AffineZariskiSite.toOpens_mono (leOfHom kVtp)) le₁'' leV]
      _ = (GradedChart i').functor.map k_tq ≫
            (Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
              ((q.app tq.1.1.1 ≫ P'.presheaf.map (homOfLE tq.2.choose_spec).op).hom)
              (ideal_le_comap_pair eq tq.1.1 tq.1.2 tq.2.choose_spec))) ≫
              (GradedChart i).cover.f tq.1.1) := by
          rw [hcovVtq, ←Category.assoc, hfunVtq, ←Spec.map_comp, ←CommRingCat.ofHom_comp,
            Ideal.AssociatedGraded.map_comp _ _
              (ideal_le_comap_pair eq ⟨(Scheme.AffineZariskiSite.basicOpen (tp.1.1 : P.AffineZariskiSite) fP).toOpens,
                (Scheme.AffineZariskiSite.basicOpen (tp.1.1 : P.AffineZariskiSite) fP).property⟩ (tq.1.2.basicOpen ftq) leV) hrVtq
              (by rw [grMap_comp_restr_ring (Scheme.AffineZariskiSite.toOpens_mono (leOfHom kVtq)) le₂'' leV]; exact ideal_le_comap_pair eq tq.1.1 (tq.1.2.basicOpen ftq) le₂'')]
          simp only [grMap_comp_restr_ring (Scheme.AffineZariskiSite.toOpens_mono (leOfHom kVtq)) le₂'' leV]
          rw [←specMap_grMap_restr_source eq tq.1.1 k_tq tq.2.choose_spec le₂'', Category.assoc]
      _ = ℓ ≫ (pullback.snd ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) ≫
            (Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
              ((q.app tq.1.1.1 ≫ P'.presheaf.map (homOfLE tq.2.choose_spec).op).hom)
              (ideal_le_comap_pair eq tq.1.1 tq.1.2 tq.2.choose_spec))) ≫
              (GradedChart i).cover.f tq.1.1)) := by
          conv_rhs => rw [←Category.assoc]
          rw [hℓsnd]
      _ = ℓ.isoOpensRange.hom ≫ (ℓ.opensRange.ι ≫ (pullback.snd ((chartComponentCover O').f tp) ((chartComponentCover O').f tq) ≫
            (Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
              ((q.app tq.1.1.1 ≫ P'.presheaf.map (homOfLE tq.2.choose_spec).op).hom)
              (ideal_le_comap_pair eq tq.1.1 tq.1.2 tq.2.choose_spec))) ≫
              (GradedChart i).cover.f tq.1.1))) := by
          conv_rhs => rw [←Category.assoc]
          rw [Scheme.Hom.isoOpensRange_hom_ι]

/-- Compatible morphisms on the members of a scheme open cover glue to a morphism
on the whole scheme, and the glued morphism restricts to each member. -/
private theorem exists_glue_morphisms {X Y : Scheme.{u}} (𝒰 : X.OpenCover)
    (F : ∀ p : 𝒰.I₀, 𝒰.X p ⟶ Y)
    (hc : ∀ p r : 𝒰.I₀,
      pullback.fst (𝒰.f p) (𝒰.f r) ≫ F p =
        pullback.snd (𝒰.f p) (𝒰.f r) ≫ F r) :
    ∃ comp : X ⟶ Y, ∀ p : 𝒰.I₀, 𝒰.f p ≫ comp = F p :=
  ⟨𝒰.glueMorphisms F hc, fun p => Scheme.Cover.ι_glueMorphisms 𝒰 F hc p⟩

set_option backward.isDefEq.respectTransparency false in
/-- The component of the glued chart map at a chart `O'`: glued from the spectrum
maps of `Ideal.AssociatedGraded.map` over affine chart pairs. -/
theorem exists_chart_component (O' : P'.affineOpens) :
    ∃ comp : Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded) ⟶ (GradedChart i).glued,
      ∀ (O : P.affineOpens) (O'' : P'.AffineZariskiSite) (k : O'' ⟶ (O' : P'.AffineZariskiSite))
        (h₂ : O''.toOpens ≤ q ⁻¹ᵁ O.1),
        (GradedChart i').functor.map k ≫ comp =
          Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
            ((q.app O.1 ≫ P'.presheaf.map (homOfLE h₂).op).hom)
            (ideal_le_comap_pair eq O O'' h₂))) ≫ (GradedChart i).cover.f O := by
  let F : ∀ p : (chartComponentCover O').I₀,
      (chartComponentCover O').X p ⟶ (GradedChart i).glued :=
    fun p => Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
      ((q.app p.1.1.1 ≫ P'.presheaf.map (homOfLE p.2.choose_spec).op).hom)
      (ideal_le_comap_pair eq p.1.1 p.1.2 p.2.choose_spec))) ≫
      (GradedChart i).cover.f p.1.1
  obtain ⟨comp, H⟩ := exists_glue_morphisms (chartComponentCover O') F
    (chartComponentCover_compat eq O')
  refine ⟨comp, fun O O'' k h₂ => ?_⟩
  exact H ⟨(O, O''), ⟨k, h₂⟩⟩

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
