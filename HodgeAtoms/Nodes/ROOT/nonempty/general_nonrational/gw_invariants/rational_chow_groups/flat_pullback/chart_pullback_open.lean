module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.ResidueField

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The represented pullback of a representable open immersion along a morphism of
presheaves whose map on points has dense range: an integral common chart with both
projections dominant. -/
@[blueprint "flat_pullback_chart_pullback_open"]
theorem chartPullbackOpen_of_dense {MZ MW : SchemePresheaf.{u}}
    {VZ VW : Scheme.{u}} [IsIntegral VZ] [IsIntegral VW]
    (jZ : yoneda.obj VZ ⟶ MZ) (jW : yoneda.obj VW ⟶ MW)
    (hjW : (@IsOpenImmersion).presheaf jW)
    (hdW : DenseRange (Points.map jW))
    (cph : MZ ⟶ MW) (hg : DenseRange (Points.map (jZ ≫ cph))) :
    ∃ (U : Scheme.{u}) (i : U ⟶ VZ) (j : U ⟶ VW),
      yoneda.map i ≫ jZ ≫ cph = yoneda.map j ≫ jW ∧
      IsOpenImmersion i ∧ DenseRange i ∧ IsIntegral U ∧ IsDominant i ∧ IsDominant j := by
  set g := jZ ≫ cph with hgdef
  have hcont_chart : ∀ {Y : Scheme.{u}} {F : SchemePresheaf.{u}} (φ : yoneda.obj Y ⟶ F),
      Continuous (fun y : Y => Points.map φ (schemePoint Y y)) := by
    intro Y F φ
    exact continuous_iff_coinduced_le.mpr
      (le_iSup₂ (f := fun (V : Scheme.{u}) (u : yoneda.obj V ⟶ F) =>
        TopologicalSpace.coinduced (fun y : V => Points.map u (schemePoint V y)) inferInstance) Y φ)
  have hsurj : ∀ (X : Scheme.{u}) (p : Points (yoneda.obj X)),
      ∃ x : X, schemePoint X x = p := by
    intro X p
    induction p using Points.ind with
    | mk a =>
      obtain ⟨K, hK, ⟨e⟩⟩ := a.isSpecOfField
      letI : Field K := hK.toField
      set f : Spec (CommRingCat.of K) ⟶ X := e.inv ≫ a.x with hfdef
      refine ⟨f (IsLocalRing.closedPoint K), ?_⟩
      rw [schemePoint_eq]
      apply Points.sound
      refine ⟨Spec (CommRingCat.of K), ⟨K, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        Spec.map (X.descResidueField (Scheme.stalkClosedPointTo f)), e.inv, ?_⟩
      calc (yoneda.obj X).map
            (Spec.map (X.descResidueField (Scheme.stalkClosedPointTo f))).op
            (X.fromSpecResidueField (f (IsLocalRing.closedPoint K)))
          = Spec.map (X.descResidueField (Scheme.stalkClosedPointTo f)) ≫
              X.fromSpecResidueField (f (IsLocalRing.closedPoint K)) := by simp
        _ = f := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X f
        _ = e.inv ≫ a.x := rfl
        _ = (yoneda.obj X).map e.inv.op a.x := by simp
  have hsp : ∀ {T : Scheme.{u}} (u : yoneda.obj T ⟶ MW) (w : VW) (t : T),
      Points.map jW (schemePoint VW w) = Points.map u (schemePoint T t) ↔
        ∃ p : hjW.rep.pullback u, hjW.rep.fst' u p = w ∧ hjW.rep.snd u p = t := by
    intro T u w t
    constructor
    · intro heq
      let xy : Spec (VW.residueField w) ⟶ VW := VW.fromSpecResidueField w
      let xz : Spec (T.residueField t) ⟶ T := T.fromSpecResidueField t
      obtain ⟨L, hL, i, k, he⟩ := (points_mk_eq_iff (X := MW)
        (a := ⟨Spec (VW.residueField w), ⟨VW.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          jW.app _ xy⟩)
        (b := ⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          u.app _ xz⟩)).1 (by simpa only [schemePoint_eq, Points.map_mk, xy, xz] using heq)
      have hEq : jW.app (op L) (i ≫ xy) = u.app (op L) (k ≫ xz) := by
        calc jW.app (op L) (i ≫ xy)
            = jW.app (op L) ((yoneda.obj VW).map i.op xy) := by simp
          _ = MW.map i.op (jW.app (op (Spec (VW.residueField w))) xy) := by
              simpa using (jW.naturality_apply i.op xy)
          _ = MW.map k.op (u.app (op (Spec (T.residueField t))) xz) := he
          _ = u.app (op L) ((yoneda.obj T).map k.op xz) := by
              simpa using (u.naturality_apply k.op xz).symm
          _ = u.app (op L) (k ≫ xz) := by simp
      have hnat : yoneda.map (i ≫ xy) ≫ jW = yoneda.map (k ≫ xz) ≫ u := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
        exact hEq
      let ℓ : L ⟶ hjW.rep.pullback u := hjW.rep.lift' (i ≫ xy) (k ≫ xz) hnat
      let pt : L := Classical.choice (isSpecOfField_subsingleton hL).2
      refine ⟨ℓ pt, ?_, ?_⟩
      · rw [← Scheme.Hom.comp_apply ℓ (hjW.rep.fst' u),
          hjW.rep.lift'_fst (i ≫ xy) (k ≫ xz) hnat, Scheme.Hom.comp_apply]
        exact Scheme.fromSpecResidueField_apply w (i pt)
      · rw [← Scheme.Hom.comp_apply ℓ (hjW.rep.snd u),
          hjW.rep.lift'_snd (i ≫ xy) (k ≫ xz) hnat, Scheme.Hom.comp_apply]
        exact Scheme.fromSpecResidueField_apply t (k pt)
    · rintro ⟨p, hpy, hpz⟩
      have hw : yoneda.map (hjW.rep.fst' u) ≫ jW = yoneda.map (hjW.rep.snd u) ≫ u := by
        simpa [hjW.rep.map_fst' u] using hjW.rep.w u
      calc Points.map jW (schemePoint VW w)
          = Points.map jW (schemePoint VW (hjW.rep.fst' u p)) := by rw [hpy]
        _ = Points.map jW (Points.map (yoneda.map (hjW.rep.fst' u))
            (schemePoint (hjW.rep.pullback u) p)) := by rw [← schemePoint_map]
        _ = Points.map u (schemePoint T (hjW.rep.snd u p)) := by
            rw [← pointsMap_comp, hw, pointsMap_comp, schemePoint_map]
        _ = Points.map u (schemePoint T t) := by rw [hpz]
  have hchart_open : ∀ {W : Set VW}, IsOpen W →
      IsOpen ((fun w : VW => Points.map jW (schemePoint VW w)) '' W) := by
    intro W hW
    rw [isOpen_iSup_iff]
    intro U₀
    rw [isOpen_iSup_iff]
    intro u
    rw [isOpen_coinduced]
    have hset :
        (fun z : U₀ => Points.map u (schemePoint U₀ z)) ⁻¹'
            ((fun w : VW => Points.map jW (schemePoint VW w)) '' W) =
          hjW.rep.snd u '' (hjW.rep.fst' u ⁻¹' W) := by
      ext z
      constructor
      · intro hz
        obtain ⟨w, hwW, hwz⟩ := hz
        obtain ⟨p, hpw, hpz⟩ := (hsp u w z).1 hwz
        refine ⟨p, ?_, hpz⟩
        rw [Set.mem_preimage, hpw]
        exact hwW
      · intro hz
        obtain ⟨p, hp, rfl⟩ := hz
        refine ⟨hjW.rep.fst' u p, hp, ?_⟩
        exact (hsp u (hjW.rep.fst' u p) (hjW.rep.snd u p)).2 ⟨p, rfl, rfl⟩
    rw [hset]
    have hpre : IsOpen (hjW.rep.fst' u ⁻¹' W) := hW.preimage (hjW.rep.fst' u).continuous
    have hsnd : IsOpenImmersion (hjW.rep.snd u) := hjW.property_snd u
    exact (hjW.rep.snd u).isOpenEmbedding.isOpenMap _ hpre
  have hlift_j : ∀ (w : VW),
      (∃ p : Points (yoneda.obj VZ), Points.map g p =
        Points.map jW (schemePoint VW w)) →
      ∃ u₀ : hjW.rep.pullback g, hjW.rep.fst' g u₀ = w := by
    intro w ⟨p, hp⟩
    obtain ⟨z, hz⟩ := hsurj VZ p
    obtain ⟨u₀, hu₀, -⟩ := (hsp g w z).1 (by rw [hz]; exact hp.symm)
    exact ⟨u₀, hu₀⟩
  have hmem_i : genericPoint VZ ∈ Set.range ⇑(hjW.rep.snd g) := by
    have hRWopen : IsOpen (Set.range (Points.map jW)) :=
      presheafOpen_range_isOpen jW hjW
    have hRWne : (Set.range (Points.map jW)).Nonempty :=
      ⟨Points.map jW (schemePoint VW (genericPoint VW)), Set.mem_range_self _⟩
    set ηZ := genericPoint VZ with hηdef
    set ξ := Points.map g (schemePoint VZ ηZ) with hξdef
    have hgen_eq : closure ({ηZ} : Set VZ) = Set.univ := genericPoint_spec VZ
    have hcont_bZ : Continuous (fun z : VZ => Points.map g (schemePoint VZ z)) :=
      hcont_chart g
    have hsurjVZ : Function.Surjective (schemePoint VZ) := fun p => hsurj VZ p
    have hrange_bZ :
        Set.range (fun z : VZ => Points.map g (schemePoint VZ z)) =
          Set.range (Points.map g) := by
      have hfun : (fun z : VZ => Points.map g (schemePoint VZ z)) =
          Points.map g ∘ (schemePoint VZ) := rfl
      rw [hfun, Set.range_comp, hsurjVZ.range_eq, Set.image_univ]
    have hclosure_range :
        closure (Set.range (fun z : VZ => Points.map g (schemePoint VZ z))) = Set.univ := by
      rw [hrange_bZ]
      have hg' := hg
      unfold DenseRange at hg'
      exact hg'.closure_eq
    have hclosure_ξ : closure ({ξ} : Set (Points MW)) = Set.univ := by
      apply Set.eq_univ_of_univ_subset
      rw [← hclosure_range]
      apply closure_minimal _ isClosed_closure
      have himage : (fun z : VZ => Points.map g (schemePoint VZ z)) ''
            closure ({ηZ} : Set VZ) ⊆
          closure ((fun z : VZ => Points.map g (schemePoint VZ z)) '' ({ηZ} : Set VZ)) :=
        image_closure_subset_closure_image hcont_bZ
      rw [hgen_eq, Set.image_univ] at himage
      have hsing : (fun z : VZ => Points.map g (schemePoint VZ z)) '' ({ηZ} : Set VZ) =
          ({ξ} : Set (Points MW)) := by
        rw [Set.image_singleton]
      rwa [hsing] at himage
    have hξmem : ξ ∈ Set.range (Points.map jW) := by
      by_contra hnot
      have hsub : ({ξ} : Set (Points MW)) ⊆ (Set.range (Points.map jW))ᶜ :=
        Set.singleton_subset_iff.mpr hnot
      have hcl : closure ({ξ} : Set (Points MW)) ⊆ (Set.range (Points.map jW))ᶜ :=
        closure_minimal hsub (isClosed_compl_iff.mpr hRWopen)
      rw [hclosure_ξ] at hcl
      obtain ⟨x, hx⟩ := hRWne
      exact hcl (Set.mem_univ x) hx
    have hpre := chartPreimage_eq_sndRange jW hjW.rep g
    rw [← hpre]
    exact hξmem
  have hmem_i2 := hmem_i
  obtain ⟨u₀, hu₀⟩ := hmem_i
  haveI : Nonempty (hjW.rep.pullback g) := ⟨u₀⟩
  haveI hi_open : IsOpenImmersion (hjW.rep.snd g) := hjW.property_snd g
  haveI hIntU : IsIntegral (hjW.rep.pullback g) :=
    isIntegral_of_isOpenImmersion (hjW.rep.snd g)
  have hdi : DenseRange ⇑(hjW.rep.snd g) := by
    unfold DenseRange
    rw [dense_iff_closure_eq]
    apply Set.eq_univ_of_univ_subset
    have hgen_eq : closure ({genericPoint VZ} : Set VZ) = Set.univ :=
      genericPoint_spec VZ
    rw [← hgen_eq]
    exact closure_mono (Set.singleton_subset_iff.mpr hmem_i2)
  have hdj : DenseRange ⇑(hjW.rep.fst' g) := by
    unfold DenseRange
    rw [dense_iff_inter_open]
    intro W hWopen hWne
    have hopen := hchart_open hWopen
    have hne : ((fun w : VW => Points.map jW (schemePoint VW w)) '' W).Nonempty := by
      obtain ⟨w, hw⟩ := hWne
      exact ⟨_, ⟨w, hw, rfl⟩⟩
    have hg' := hg
    unfold DenseRange at hg'
    obtain ⟨q, hqg, hqimg⟩ := hg'.exists_mem_open hopen hne
    obtain ⟨w, hwW, rfl⟩ := hqimg
    obtain ⟨p, hp⟩ := hqg
    obtain ⟨u₀, hu₀⟩ := hlift_j w ⟨p, hp⟩
    exact ⟨w, hwW, ⟨u₀, hu₀⟩⟩
  have hsq : yoneda.map (hjW.rep.fst' g) ≫ jW =
      yoneda.map (hjW.rep.snd g) ≫ g := by
    simpa [hjW.rep.map_fst' g] using hjW.rep.w g
  refine ⟨hjW.rep.pullback g, hjW.rep.snd g, hjW.rep.fst' g, ?_, hi_open, hdi,
    inferInstance, ⟨hdi⟩, ⟨hdj⟩⟩
  calc yoneda.map (hjW.rep.snd g) ≫ jZ ≫ cph
      = yoneda.map (hjW.rep.snd g) ≫ g := by rw [hgdef]
    _ = yoneda.map (hjW.rep.fst' g) ≫ jW := hsq.symm

end HodgeAtoms.Stack
