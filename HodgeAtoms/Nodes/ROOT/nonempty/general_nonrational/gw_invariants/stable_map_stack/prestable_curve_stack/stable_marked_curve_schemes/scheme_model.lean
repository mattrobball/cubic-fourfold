module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family»
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.curve_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.scheme_model_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.scheme_model_glue
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.prestack
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_marked_curve_chart.stable_family_iso
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family».api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedPullbackIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointed_genusZero

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack



set_option backward.isDefEq.respectTransparency false in
/-- Every stable algebraic-space family of genus zero is a scheme family: given a universal
stable marked curve over `M` over `B`, a genus-zero marked algebraic-space family `X` over a
`B`-scheme `T` that is stable has a scheme model, namely the pullback of the universal family
along its classifying morphism. The classifying morphism is obtained by descending the
classifying morphisms of etale-local scheme models of `X`, which agree on overlaps by
uniqueness, through the moduli scheme; no ampleness is used. -/
theorem exists_schemeModel_of_stable {B : Scheme.{u}} {r : ℕ} {M : Over B}
    (U : universalStableMarkedCurve M r) {T : Over B} (X : MarkedCurveFamily T.left r)
    (hXg : X.GenusZero) (hXs : X.IsStable) :
    ∃ x : (stableMapSlicePseudofunctor (𝟙 B) r).obj ⟨op T⟩,
      Nonempty (MarkedCurveFamily.ofPointed x.obj.of.obj.curve ≅ X) := by
  obtain ⟨𝒰, h𝒰⟩ := X.etaleLocally
  choose Pp ee hPbase hPmark using h𝒰
  have het : ∀ i, Etale (𝒰.f i) := fun i => 𝒰.map_prop i
  have hgen : ∀ i, Stack.GenusZero (Pp i).toBase :=
    fun i => hXg _ (𝒰.f i) (het i) (Pp i) (ee i) (hPbase i) (hPmark i)
  -- Scheme models over any base change of a chart.
  have hmodel : ∀ (i : 𝒰.I₀) {W : Scheme.{u}} (x : W ⟶ 𝒰.X i),
      ∃ e : yoneda.obj ((Pp i).pullback x).total ≅ (X.pullback (x ≫ 𝒰.f i)).space.left.obj,
        e.hom ≫ (X.pullback (x ≫ 𝒰.f i)).space.hom.hom =
            yoneda.map ((Pp i).pullback x).toBase ∧
          ∀ j, yoneda.map (((Pp i).pullback x).marking j) ≫ e.hom =
            ((X.pullback (x ≫ 𝒰.f i)).marking j).hom :=
    fun i _ x => schemeModelIso_of_stable_chart hPbase hPmark i x
  have hbase : ∀ i, (ee i).inv ≫ pullback.snd X.space.hom.hom (yoneda.map (𝒰.f i)) =
      yoneda.map (Pp i).toBase := by
    intro i
    rw [← hPbase i]
    simp [Category.assoc]
  have hloc : ∀ i, Nonempty (MarkedCurveFamily.ofPointed (Pp i) ≅ X.pullback (𝒰.f i)) := by
    intro i
    have hmark : ∀ j, yoneda.map ((Pp i).marking j) ≫ (ee i).inv =
        ((X.pullback (𝒰.f i)).marking j).hom := by
      intro j
      apply pullback.hom_ext
      · exact (Category.assoc _ _ _).trans ((hPmark i j).trans
          ((congrArg (· ≫ (X.marking j).hom) (AlgSpace.ofScheme_map_hom (𝒰.f i))).symm.trans
            (pullback.lift_fst _ _ _).symm))
      · exact (Category.assoc _ _ _).trans ((congrArg
            (yoneda.map ((Pp i).marking j) ≫ ·) (hbase i)).trans
          ((yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map
            ((Pp i).marking_comp_toBase j)).trans
            ((yoneda.map_id _).trans (pullback.lift_snd _ _ _).symm))))
    refine ⟨{
      hom := MarkedCurveFamily.homMk (ee i).inv (hbase i) hmark
      inv := MarkedCurveFamily.homMk (ee i).hom (hPbase i) ?_
      hom_inv_id := MarkedCurveFamily.hom_ext (ee i).inv_hom_id
      inv_hom_id := MarkedCurveFamily.hom_ext (ee i).hom_inv_id }⟩
    intro j
    apply (cancel_mono (ee i).inv).mp
    exact ((Category.assoc _ _ _).trans ((congrArg _
      (Iso.hom_inv_id (ee i))).trans (Category.comp_id _))).trans (hmark j).symm
  have hstabPp : ∀ i (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ 𝒰.X i),
      ((Pp i).pullback s).dualGraph.IsStable := by
    intro i Ω _ _ s
    obtain ⟨e, he1, he2⟩ := hmodel i s
    rw [MarkedCurveFamily.isStable_def] at hXs
    have h := hXs Ω (s ≫ 𝒰.f i) ((Pp i).pullback s) e ⟨he1, he2⟩
    have hfib := (PrestableMap.isStableMap_iff _).mp h Ω (𝟙 (Spec (.of Ω)))
    have hconst : (PrestableMap.const ((Pp i).pullback s) (𝟙 (Spec (.of Ω)))
        (Category.comp_id _) : PrestableMap (𝟙 (Spec (.of Ω))) r).IsStableFiber := by
      exact PrestableMap.IsStableFiber.of_iso
        (PrestableMap.isoMk (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _)))
        (PrestableMap.IsStableFiber.of_iso (PrestableMap.pullbackIdIso _)
          ((PrestableMap.isStableFiber_postcomp_iff _ _ _).mpr hfib))
    exact (PrestableMap.isStableFiber_const_iff _ _ _).mp hconst
  let σf : ∀ i, 𝒰.X i ⟶ pullback (𝟙 B) (𝒰.f i ≫ T.hom) :=
    fun i => pullback.lift (𝒰.f i ≫ T.hom) (𝟙 (𝒰.X i)) (by simp)
  let vi : ∀ i, (stableMapSlicePseudofunctor (𝟙 B) r).obj
      (LocallyDiscrete.mk (op (Over.mk (𝒰.f i ≫ T.hom)))) :=
    fun i => ⟨⟨⟨PrestableMap.const (Pp i) (σf i) (pullback.lift_snd _ _ _),
      by rw [PrestableMap.const_curve]; exact hgen i⟩⟩, by
      show PrestableMap.IsStableMap
        (PrestableMap.const (Pp i) (σf i) (pullback.lift_snd _ _ _))
      exact (PrestableMap.isStableMap_const_iff _ _ _).mpr (hstabPp i)⟩
  choose ai hai haiuniq using fun i =>
    U.existsUnique_classifyingMap (Over.mk (𝒰.f i ≫ T.hom)) (vi i)
  have hoverlap : ∀ {W : Scheme.{u}} {i j : 𝒰.I₀} (g : W ⟶ 𝒰.X i) (h : W ⟶ 𝒰.X j),
      g ≫ 𝒰.f i = h ≫ 𝒰.f j → g ≫ (ai i).left = h ≫ (ai j).left := by
    intro W i j g h hg
    let OW : Over B := Over.mk ((g ≫ 𝒰.f i) ≫ T.hom)
    let gi : OW ⟶ Over.mk (𝒰.f i ≫ T.hom) := Over.homMk g (Category.assoc _ _ _).symm
    let hj : OW ⟶ Over.mk (𝒰.f j ≫ T.hom) :=
      Over.homMk h ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.hom) hg.symm))
    have hclassi : Nonempty
        (((stableMapSlicePseudofunctor (𝟙 B) r).map gi.op.toLoc).toFunctor.obj (vi i) ≅
          ((stableMapSlicePseudofunctor (𝟙 B) r).map (gi ≫ ai i).op.toLoc).toFunctor.obj
            U.family) := by
      refine ⟨((stableMapSlicePseudofunctor (𝟙 B) r).map gi.op.toLoc).toFunctor.mapIso
        (hai i).some ≪≫ ?_⟩
      let ecomp := (stableMapSlicePseudofunctor (𝟙 B) r).mapComp' (ai i).op.toLoc gi.op.toLoc
        (gi ≫ ai i).op.toLoc rfl
      exact { hom := ecomp.inv.toNatTrans.app U.family
              inv := ecomp.hom.toNatTrans.app U.family
              hom_inv_id := by
                simpa using congrArg (fun t => t.toNatTrans.app U.family) ecomp.inv_hom_id
              inv_hom_id := by
                simpa using congrArg (fun t => t.toNatTrans.app U.family) ecomp.hom_inv_id }
    have hclassj : Nonempty
        (((stableMapSlicePseudofunctor (𝟙 B) r).map hj.op.toLoc).toFunctor.obj (vi j) ≅
          ((stableMapSlicePseudofunctor (𝟙 B) r).map (hj ≫ ai j).op.toLoc).toFunctor.obj
            U.family) := by
      refine ⟨((stableMapSlicePseudofunctor (𝟙 B) r).map hj.op.toLoc).toFunctor.mapIso
        (hai j).some ≪≫ ?_⟩
      let ecomp := (stableMapSlicePseudofunctor (𝟙 B) r).mapComp' (ai j).op.toLoc hj.op.toLoc
        (hj ≫ ai j).op.toLoc rfl
      exact { hom := ecomp.inv.toNatTrans.app U.family
              inv := ecomp.hom.toNatTrans.app U.family
              hom_inv_id := by
                simpa using congrArg (fun t => t.toNatTrans.app U.family) ecomp.inv_hom_id
              inv_hom_id := by
                simpa using congrArg (fun t => t.toNatTrans.app U.family) ecomp.hom_inv_id }
    have hcurve : Nonempty
        ((((stableMapSlicePseudofunctor (𝟙 B) r).map gi.op.toLoc).toFunctor.obj (vi i)).obj.of.obj.curve ≅
          (((stableMapSlicePseudofunctor (𝟙 B) r).map hj.op.toLoc).toFunctor.obj (vi j)).obj.of.obj.curve) := by
      rw [stableMapSlice_map_obj_curve, stableMapSlice_map_obj_curve]
      show Nonempty ((Pp i).pullback g ≅ (Pp j).pullback h)
      have hspace : Nonempty
          (MarkedCurveFamily.ofPointed ((Pp i).pullback g) ≅
            MarkedCurveFamily.ofPointed ((Pp j).pullback h)) :=
        ⟨MarkedCurveFamily.ofPointedPullbackIso g (Pp i) ≪≫
          (MarkedCurveFamily.pullbackFunctor g r).mapIso (hloc i).some ≪≫
          ((MarkedCurveFamily.pullbackCompIso (𝒰.f i) g r).app X).symm ≪≫
          eqToIso (congrArg (fun f => X.pullback f) hg) ≪≫
          (MarkedCurveFamily.pullbackCompIso (𝒰.f j) h r).app X ≪≫
          (MarkedCurveFamily.pullbackFunctor h r).mapIso (hloc j).some.symm ≪≫
          (MarkedCurveFamily.ofPointedPullbackIso h (Pp j)).symm⟩
      obtain ⟨espace⟩ := hspace
      let φhom : ((Pp i).pullback g).total ⟶ ((Pp j).pullback h).total :=
        yonedaEquiv espace.hom.1.left.hom
      let φinv : ((Pp j).pullback h).total ⟶ ((Pp i).pullback g).total :=
        yonedaEquiv espace.inv.1.left.hom
      have hφhom : yoneda.map φhom = espace.hom.1.left.hom := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_yoneda_map]
        rfl
      have hφinv : yoneda.map φinv = espace.inv.1.left.hom := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_yoneda_map]
        rfl
      refine ⟨PointedPrestableFamily.isoMk ⟨φhom, φinv, ?_, ?_⟩ ?_ ?_⟩
      · have key : yoneda.map (φhom ≫ φinv) = yoneda.map (𝟙 _) := by
          simp only [yoneda.map_comp, yoneda.map_id, hφhom, hφinv]
          show espace.hom.1.left.hom ≫ espace.inv.1.left.hom =
            𝟙 ((MarkedCurveFamily.ofPointed ((Pp i).pullback g)).space.left.obj)
          have hid := congrArg (fun t => t.1.left.hom) espace.hom_inv_id
          simpa only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] using hid
        exact yonedaEquiv.symm.injective key
      · have key : yoneda.map (φinv ≫ φhom) = yoneda.map (𝟙 _) := by
          simp only [yoneda.map_comp, yoneda.map_id, hφhom, hφinv]
          show espace.inv.1.left.hom ≫ espace.hom.1.left.hom =
            𝟙 ((MarkedCurveFamily.ofPointed ((Pp j).pullback h)).space.left.obj)
          have hid := congrArg (fun t => t.1.left.hom) espace.inv_hom_id
          simpa only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] using hid
        exact yonedaEquiv.symm.injective key
      · have key : yoneda.map (φhom ≫ ((Pp j).pullback h).toBase) =
            yoneda.map (((Pp i).pullback g).toBase) := by
          simp only [yoneda.map_comp, hφhom]
          exact congrArg (fun t => t.hom) (Over.w espace.hom.1)
        exact yonedaEquiv.symm.injective key
      · intro k
        have key : yoneda.map (((Pp i).pullback g).marking k ≫ φhom) =
            yoneda.map (((Pp j).pullback h).marking k) := by
          simp only [yoneda.map_comp, hφhom]
          exact congrArg (fun t => t.hom) (espace.hom.2 k)
        exact yonedaEquiv.symm.injective key
    obtain ⟨eW⟩ := (nonempty_iso_stableMapSlice_iff _ _).mpr hcurve
    obtain ⟨a0, -, huniq⟩ := U.existsUnique_classifyingMap OW
      (((stableMapSlicePseudofunctor (𝟙 B) r).map gi.op.toLoc).toFunctor.obj (vi i))
    have h1 : gi ≫ ai i = a0 := huniq (gi ≫ ai i) hclassi
    have h2 : hj ≫ ai j = a0 := huniq (hj ≫ ai j) ⟨eW ≪≫ hclassj.some⟩
    have h3 : gi ≫ ai i = hj ≫ ai j := h1.trans h2.symm
    exact congrArg (fun f => f.left) h3
  have hS : 𝒰.sieve₀ ∈ Scheme.fppfTopology T.left := by
    have hle_prop : ∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z), Etale f →
        Flat f ∧ LocallyOfFinitePresentation f := by
      intro Y Z f hf
      haveI := hf
      exact ⟨inferInstance, inferInstance⟩
    have hle : Scheme.etaleTopology ≤ Scheme.fppfTopology :=
      Precoverage.toGrothendieck_mono
        (Scheme.precoverage_mono (fun _ _ _ hf => hle_prop _ hf))
    exact hle _ (Precoverage.generate_mem_toGrothendieck 𝒰.mem₀)
  have haex : ∃ a : T ⟶ M, ∀ i, 𝒰.f i ≫ a.left = (ai i).left := by
    have hxchar : ∀ {W : Scheme.{u}} (f : W ⟶ T.left) (hf : 𝒰.sieve₀ f),
        ∃ w : W ⟶ M.left, ∀ (i : 𝒰.I₀) (g : W ⟶ 𝒰.X i), g ≫ 𝒰.f i = f →
          w = g ≫ (ai i).left := by
      intro W f hf
      obtain ⟨i, g, hg⟩ := Sieve.ofArrows.exists hf
      exact ⟨g ≫ (ai i).left, fun i' g' hg' => (hoverlap g' g (hg'.trans hg)).symm⟩
    let xfamF : Presieve.FamilyOfElements (yoneda.obj M.left) 𝒰.sieve₀.arrows :=
      fun {W} f hf => (Classical.choose (hxchar f hf) : (yoneda.obj M.left).obj (op W))
    have hxfam : ∀ {W : Scheme.{u}} (f : W ⟶ T.left) (hf : 𝒰.sieve₀ f) (i : 𝒰.I₀)
        (g : W ⟶ 𝒰.X i), g ≫ 𝒰.f i = f → xfamF f hf = g ≫ (ai i).left := by
      intro W f hf i g hg
      exact Classical.choose_spec (hxchar f hf) i g hg
    have hxcomp : xfamF.Compatible := by
      rw [Presieve.compatible_iff_sieveCompatible]
      intro W W' g k hg
      obtain ⟨i, gi, hgi⟩ := Sieve.ofArrows.exists hg
      have e1 := hxfam g hg i gi hgi.symm
      have e2 := hxfam (k ≫ g) (𝒰.sieve₀.downward_closed hg k) i (k ≫ gi)
        (by rw [Category.assoc, hgi])
      rw [e2, e1]
      exact Category.assoc _ _ _
    have hsheafFor : Presieve.IsSheafFor (yoneda.obj M.left) 𝒰.sieve₀.arrows :=
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _).isSheafFor _
        (by simpa using hS)
    set am : T.left ⟶ M.left := hsheafFor.amalgamate xfamF hxcomp with ham
    have hvalid : ∀ {W : Scheme.{u}} (f : W ⟶ T.left) (hf : 𝒰.sieve₀ f),
        f ≫ am = xfamF f hf := fun f hf => hsheafFor.valid_glue hxcomp f hf
    have hrestrict : ∀ i, 𝒰.f i ≫ am = (ai i).left := by
      intro i
      calc 𝒰.f i ≫ am = xfamF (𝒰.f i) (𝒰.sieve₀_f i) := hvalid (𝒰.f i) (𝒰.sieve₀_f i)
        _ = (ai i).left := by
            rw [hxfam (𝒰.f i) (𝒰.sieve₀_f i) i (𝟙 (𝒰.X i)) (by simp), Category.id_comp]
    refine ⟨Over.homMk am ?_, hrestrict⟩
    apply ((GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (yoneda.obj B)).isSeparated 𝒰.sieve₀ hS).ext
    intro W f hf
    obtain ⟨i, g, hg⟩ := Sieve.ofArrows.exists hf
    have e1 : f ≫ am = g ≫ (ai i).left := (hvalid f hf).trans (hxfam f hf i g hg.symm)
    change f ≫ am ≫ M.hom = f ≫ T.hom
    calc f ≫ am ≫ M.hom = (g ≫ (ai i).left) ≫ M.hom := by
          rw [← Category.assoc, e1]
      _ = g ≫ (𝒰.f i ≫ T.hom) := by
            rw [Category.assoc, Over.w (ai i)]
            rfl
      _ = f ≫ T.hom := by rw [← Category.assoc, hg]
  obtain ⟨a, ha⟩ := haex
  exact exists_iso_ofPointed_pullback_of_classifying U X hXg hloc
    (fun i => prestableCurveIsoOfIso ((ObjectProperty.ι _).mapIso (hai i).some.hom.hom.iso))
    a ha hS

end HodgeAtoms.Stack
