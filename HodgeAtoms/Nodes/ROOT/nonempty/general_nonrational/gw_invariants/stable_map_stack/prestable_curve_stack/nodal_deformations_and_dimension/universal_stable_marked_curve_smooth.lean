module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Limits
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
public import StacksFrontier.RingTheory.Noetherian.ULift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.nodal_deformations_and_dimension.infinitesimal_smoothness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.nodal_deformations_and_dimension.lift_of_small_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.nodal_deformations_and_dimension.lift_proper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.nodal_deformations_and_dimension.lift_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.nodal_deformations_and_dimension.lift_geometric_fibres
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.nodal_deformations_and_dimension.prestable_fibre_lci_and_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.stable_descends
import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
import StacksFrontier.Deformation.Artin.Obstruction.NaiveVersalityOpenRestriction
import StacksFrontier.AlgebraicGeometry.Curves.NodalFamilyCriterion
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The fine moduli scheme of stable genus-zero `r`-marked curves (`r ≥ 3`) is smooth over
its base, without using the smoothness assertion of
`nodalDeformationsAndDimension`: the infinitesimal lifting criterion reduces to lifting a
stable family over a small extension, which is supplied by deformation theory of its lci
special fibre, properness and section lifting along nilpotent thickenings, and uniqueness of the
classifying map. -/
theorem universalStableMarkedCurve_smooth {S : Scheme.{u}} (r : Nat) (hr : 3 ≤ r)
    (M : Over S) (U : universalStableMarkedCurve M r) : Smooth M.hom := by
  classical
  obtain ⟨MZ, hMZlfp, UZ, hB⟩ := stableMarkedCurveSchemes.{u} r hr
  have hMZ_smooth : Smooth MZ.hom := by
    let Z : Scheme.{u} := Spec (CommRingCat.of (ULift.{u} ℤ))
    haveI : IsLocallyNoetherian Z := by
      dsimp [Z]
      infer_instance
    haveI : LocallyOfFinitePresentation MZ.hom := hMZlfp
    haveI : LocallyOfFiniteType MZ.hom := inferInstance
    refine smooth_of_isPullback_of_lifts_small_extension
      (X := MZ.left) (Y := MZ.left) (S := Z) (Z := Z)
      (p := 𝟙 MZ.left) (q := MZ.hom) (g := MZ.hom) (i := 𝟙 Z) ?_ ?_
    · exact IsPullback.of_horiz_isIso (CommSq.mk (by simp))
    · intro B' B φ hφ α β hcomm
      let Rb : Type u := B
      let Rb' : Type u := B'
      let φr : Rb' →+* Rb := φ.hom
      have hφr : Stacks.InfinitesimalLifting.IsSmallExtension
          (CommRingCat.ofHom φr) := by
        simpa [φr] using hφ
      haveI hlocB' : IsLocalRing Rb' := hφr.1
      haveI hlocB : IsLocalRing Rb := hφr.2.1
      haveI hArtB' : IsArtinianRing Rb' := hφr.2.2.1
      haveI hArtB : IsArtinianRing Rb := hφr.2.2.2.1
      let T_B : Over Z := Over.mk (specULiftZIsTerminal.from (Spec (CommRingCat.of Rb)))
      let T_B' : Over Z := Over.mk (specULiftZIsTerminal.from (Spec (CommRingCat.of Rb')))
      have hαbase : α ≫ MZ.hom = T_B.hom :=
        specULiftZIsTerminal.hom_ext (α ≫ MZ.hom) T_B.hom
      let α_over : T_B ⟶ MZ := Over.homMk α hαbase
      let vB : (stableMapSlicePseudofunctor (𝟙 Z) r).obj
          (LocallyDiscrete.mk (op T_B)) :=
        ((stableMapSlicePseudofunctor (𝟙 Z) r).map α_over.op.toLoc).toFunctor.obj UZ.family
      let P_B : PointedPrestableFamily (Spec (CommRingCat.of Rb)) r := vB.obj.of.obj.curve
      let X : Scheme.{u} := P_B.total
      let f : X ⟶ Spec (CommRingCat.of Rb) := P_B.toBase
      let s : Fin r → (Spec (CommRingCat.of Rb) ⟶ X) := P_B.marking
      have hgen_f : GenusZero f := vB.obj.of.property
      have hstabB : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap vB.obj.of.obj :=
        (stableMapObjectProperty_prop_iff (sY := 𝟙 Z) (n := r)
          (T := LocallyDiscrete.mk (op T_B)) (ξ := vB.obj)).mp vB.property
      -- The special fibre is lci, of dimension one, with finitely many non-smooth points.
      let kB : Type u := IsLocalRing.ResidueField Rb
      let pt : Spec (CommRingCat.of kB) ⟶ Spec (CommRingCat.of Rb) :=
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue Rb))
      let X0 : Scheme.{u} := pullback f pt
      let f0 : X0 ⟶ Spec (CommRingCat.of kB) := pullback.snd f pt
      haveI hPrest0 : PrestableFamily f0 := inferInstance
      obtain ⟨hlci0, hdim0, hfinite0⟩ :=
        prestable_fibre_lci_and_finite (k := kB) f0
      have hdim : topologicalKrullDim X0 ≤ 1 := le_of_eq hdim0
      -- Lift the family over the small extension.
      obtain ⟨X', f', p, hflat', hsq0⟩ :=
        HodgeAtoms.Stack.exists_flat_lift_of_small_extension
          (B' := Rb') (B := Rb) φr hφr (X := X) (f := f)
          (by simpa [X0, pt] using hdim)
          (by simpa [X0, f0, pt] using hlci0)
          (by simpa [X0, f0, pt] using hfinite0)
      haveI : Flat f' := hflat'
      have hproper' : IsProper f' := by
        refine HodgeAtoms.Stack.isProper_of_flat_lift_small_extension
          (B' := Rb') (B := Rb) (φ := φr) hφr (X := X) (X' := X') (f := f) (f' := f')
          (p := p) ?_
        exact hsq0
      haveI : IsProper f' := hproper'
      haveI : IsNoetherianRing Rb' := inferInstance
      haveI : IsLocallyNoetherian (Spec (CommRingCat.of Rb')) := inferInstance
      haveI : LocallyOfFiniteType f' := hproper'.toLocallyOfFiniteType
      haveI : LocallyOfFinitePresentation f' := inferInstance
      have hsq : IsPullback p f f' (Spec.map (CommRingCat.ofHom φr)) := hsq0
      obtain ⟨hPrest', hgen'⟩ :=
        HodgeAtoms.Stack.prestableFamily_and_genusZero_of_flat_lift_small_extension
          (B' := Rb') (B := Rb) φr hφr (X := X) (X' := X') (f := f) (f' := f')
          p hsq hgen_f
      -- Lift the markings inside the smooth locus.
      haveI : LocallyOfFinitePresentation f := inferInstance
      have hsmoothL : f.smoothLocus = p ⁻¹ᵁ f'.smoothLocus :=
        Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
          (f := f') (g := Spec.map (CommRingCat.ofHom φr)) (f' := f) (g' := p) hsq
          (Or.inl (inferInstance : Flat f'))
      let t0 : Spec (CommRingCat.of Rb) := IsLocalRing.closedPoint Rb
      have hmem : ∀ j, p (s j t0) ∈ f'.smoothLocus := by
        intro j
        have hx : s j t0 ∈ f.smoothLocus :=
          P_B.range_marking_subset_smoothLocus j ⟨t0, rfl⟩
        rw [hsmoothL] at hx
        simpa using hx
      let iS : Spec (CommRingCat.of Rb) ⟶ Spec (CommRingCat.of Rb') :=
        Spec.map (CommRingCat.ofHom φr)
      have hex : ∀ j, ∃ U : X'.Opens, IsAffine U.toScheme ∧
          p (s j t0) ∈ U ∧ (U : Set X') ⊆ (f'.smoothLocus : Set X') := by
        intro j
        obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUl⟩ :=
          X'.isBasis_affineOpens.exists_subset_of_mem_open (hmem j) f'.smoothLocus.is_open'
        exact ⟨U, hU, hxU, hUl⟩
      choose U hUaff hxU hUsub using hex
      have hU_range : ∀ j, Set.range (s j ≫ p) ⊆ (U j : Set X') := by
        intro j
        rintro y ⟨t, rfl⟩
        have ht : t = t0 :=
          Stacks.Deformation.Artin.subsingleton_spec_of_isArtinianRing Rb t t0
        rw [ht]
        simpa [Scheme.Hom.comp_apply] using hxU j
      have hSmoothU : ∀ j, Smooth ((U j).ι ≫ f') := fun j =>
        (Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus f' (U j)).mpr (hUsub j)
      obtain ⟨s', hsec', hred', hrange', hdisj'⟩ :=
        HodgeAtoms.Stack.exists_section_lifts_of_smooth_open
          (B' := Rb') (B := Rb) φr hφr (X := X) (X' := X') (f := f) (f' := f')
          p hsq r s P_B.marking_comp_toBase P_B.pairwise_disjoint_range
          U hUaff hU_range hSmoothU
      let P' : PointedPrestableFamily (Spec (CommRingCat.of Rb')) r :=
        { total := X'
          toBase := f'
          prestableFamily := hPrest'
          marking := s'
          marking_comp_toBase := hsec'
          pairwise_disjoint_range := hdisj'
          range_marking_subset_smoothLocus := hrange' }
      -- Build the class of the lifted family in the stable slice.
      have isIso_pullback_snd_id : ∀ {A B0 : Scheme.{u}} (g : A ⟶ B0),
          IsIso (pullback.snd (𝟙 B0) g) := by
        intro A B0 g
        let hinv : A ⟶ pullback (𝟙 B0) g :=
          pullback.lift g (𝟙 A) (by simp)
        refine ⟨hinv, ?_, ?_⟩
        · apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst]
            simpa using (pullback.condition (f := 𝟙 B0) (g := g)).symm
          · rw [Category.assoc, pullback.lift_snd]
            simp
        · exact pullback.lift_snd _ _ _
      haveI hqLift : IsIso (pullback.snd (𝟙 Z) T_B'.hom) :=
        isIso_pullback_snd_id T_B'.hom
      haveI hqT : IsIso (pullback.snd (𝟙 Z) T_B.hom) :=
        isIso_pullback_snd_id T_B.hom
      let Fmap : PrestableMap (pullback.snd (𝟙 Z) T_B'.hom) r :=
        { curve := P'
          map := P'.toBase ≫ inv (pullback.snd (𝟙 Z) T_B'.hom)
          w := by
            rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] }
      let ξLift_inner : MarkedMapObject (𝟙 Z) T_B'.hom r :=
        { of := { obj := Fmap, property := hgen' } }
      -- The restriction to the closed base is isomorphic to the original stable object.
      let g_over : T_B ⟶ T_B' :=
        Over.homMk iS (specULiftZIsTerminal.hom_ext (iS ≫ T_B'.hom) T_B.hom)
      have hsurj_iS : Surjective iS := by
        constructor
        intro y
        refine ⟨IsLocalRing.closedPoint Rb, ?_⟩
        exact Stacks.Deformation.Artin.subsingleton_spec_of_isArtinianRing Rb' (iS _) y
      haveI : Surjective g_over.left := by
        change Surjective iS
        exact hsurj_iS
      let ξRestr : MarkedMapObject (𝟙 Z) T_B.hom r :=
        (markedMapPull (𝟙 Z) r g_over).obj ξLift_inner
      let C1 : PointedPrestableFamily (Spec (CommRingCat.of Rb)) r := P'.pullback g_over.left
      let e_scheme : C1.total ≅ P_B.total := by
        change pullback f' iS ≅ X
        exact hsq.isoPullback.symm
      have he_base : e_scheme.hom ≫ P_B.toBase = C1.toBase := by
        change hsq.isoPullback.inv ≫ f = pullback.snd f' iS
        exact hsq.isoPullback_inv_snd
      have hmark_eq : ∀ j, P_B.marking j ≫ hsq.isoPullback.hom = C1.marking j := by
        intro j
        apply pullback.hom_ext
        · rw [Category.assoc, hsq.isoPullback_hom_fst]
          change P_B.marking j ≫ p = C1.marking j ≫ pullback.fst f' iS
          rw [show C1.marking j ≫ pullback.fst f' iS = iS ≫ s' j from by
            simpa [C1, P', iS, g_over] using
              PointedPrestableFamily.pullback_marking_fst (P := P') g_over.left j]
          exact (hred' j).symm
        · rw [Category.assoc, hsq.isoPullback_hom_snd]
          change P_B.marking j ≫ f = C1.marking j ≫ pullback.snd f' iS
          rw [P_B.marking_comp_toBase j]
          exact (show C1.marking j ≫ pullback.snd f' iS = 𝟙 _ from by
            simpa [C1, P', iS, g_over, T_B] using
              PointedPrestableFamily.pullback_marking_snd (P := P') g_over.left j).symm
      have hm : ∀ j, C1.marking j ≫ e_scheme.hom = P_B.marking j := by
        intro j
        change C1.marking j ≫ hsq.isoPullback.inv = P_B.marking j
        calc
          C1.marking j ≫ hsq.isoPullback.inv
              = (P_B.marking j ≫ hsq.isoPullback.hom) ≫ hsq.isoPullback.inv := by
                  rw [hmark_eq j]
                  rfl
          _ = P_B.marking j ≫ (hsq.isoPullback.hom ≫ hsq.isoPullback.inv) :=
                Category.assoc _ _ _
          _ = P_B.marking j := by rw [Iso.hom_inv_id, Category.comp_id]
      let eCurve : C1 ≅ P_B :=
        PointedPrestableFamily.isoMk e_scheme he_base hm
      let F_restricted : PrestableMap (pullback.snd (𝟙 Z) T_B.hom) r := ξRestr.of.obj
      let G : PrestableMap (pullback.snd (𝟙 Z) T_B.hom) r := vB.obj.of.obj
      let eCurve' : F_restricted.curve ≅ G.curve := by
        change C1 ≅ P_B
        exact eCurve
      have he_map : eCurve'.hom.hom ≫ G.map = F_restricted.map := by
        rw [← cancel_mono (pullback.snd (𝟙 Z) T_B.hom)]
        calc
          (eCurve'.hom.hom ≫ G.map) ≫ pullback.snd (𝟙 Z) T_B.hom
              = eCurve'.hom.hom ≫ (G.map ≫ pullback.snd (𝟙 Z) T_B.hom) :=
                  Category.assoc _ _ _
          _ = eCurve'.hom.hom ≫ G.curve.toBase := by rw [G.w]
          _ = F_restricted.curve.toBase := eCurve'.hom.hom_comp_toBase
          _ = F_restricted.map ≫ pullback.snd (𝟙 Z) T_B.hom := (F_restricted.w).symm
      let ePM : F_restricted ≅ G := PrestableMap.isoMk eCurve' he_map
      let eFull : ξRestr.of ≅ vB.obj.of :=
        ObjectProperty.isoMk
          (P := fun F : PrestableMap (pullback.snd (𝟙 Z) T_B.hom) r =>
            GenusZero F.curve.toBase) ePM
      let eMarked : ξRestr ≅ vB.obj := Core.isoMk eFull
      have hstabRestr : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap F_restricted :=
        TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap.of_iso ePM.symm hstabB
      have hstab : (stableMapObjectProperty (𝟙 Z) r).prop
          (LocallyDiscrete.mk (op T_B')) ξLift_inner := by
        refine HodgeAtoms.Stack.stableMapObjectProperty_of_surjective
          (sY := 𝟙 Z) (n := r) (A := T_B') (A' := T_B) g_over ξLift_inner ?_
        have hEq : ((markedMapSlicePseudofunctor (𝟙 Z) r).map
              g_over.op.toLoc).toFunctor.obj ξLift_inner = ξRestr :=
          markedMapSlicePseudofunctor_map_obj (𝟙 Z) r g_over ξLift_inner
        rw [hEq]
        exact (stableMapObjectProperty_prop_iff (sY := 𝟙 Z) (n := r)
          (T := LocallyDiscrete.mk (op T_B)) (ξ := ξRestr)).mpr hstabRestr
      let vLift : (stableMapSlicePseudofunctor (𝟙 Z) r).obj
          (LocallyDiscrete.mk (op T_B')) :=
        { obj := ξLift_inner, property := hstab }
      -- Classify the lifted family.
      obtain ⟨a, ⟨ea⟩, huniq⟩ := UZ.existsUnique_classifyingMap T_B' vLift
      let mappedObj : (stableMapSlicePseudofunctor (𝟙 Z) r).obj
          (LocallyDiscrete.mk (op T_B)) :=
        ((stableMapSlicePseudofunctor (𝟙 Z) r).map g_over.op.toLoc).toFunctor.obj vLift
      have hmappedObj : mappedObj.obj = ξRestr := by
        change ((markedMapSlicePseudofunctor (𝟙 Z) r).map
          g_over.op.toLoc).toFunctor.obj ξLift_inner = ξRestr
        exact markedMapSlicePseudofunctor_map_obj (𝟙 Z) r g_over ξLift_inner
      let eMapped : mappedObj ≅ vB :=
        ObjectProperty.isoMk
          (P := (stableMapObjectProperty (𝟙 Z) r).prop (LocallyDiscrete.mk (op T_B)))
          (eqToIso hmappedObj ≪≫ eMarked)
      let mapIso := ((stableMapSlicePseudofunctor (𝟙 Z) r).map
        g_over.op.toLoc).toFunctor.mapIso ea
      let eComp := (Cat.Hom.toNatIso
        ((stableMapSlicePseudofunctor (𝟙 Z) r).mapComp'
          a.op.toLoc g_over.op.toLoc ((g_over ≫ a).op.toLoc))).app UZ.family
      let eClass : vB ≅
          ((stableMapSlicePseudofunctor (𝟙 Z) r).map
            (g_over ≫ a).op.toLoc).toFunctor.obj UZ.family :=
        eMapped.symm ≪≫ mapIso ≪≫ eComp.symm
      obtain ⟨α0, hα0, huniqB⟩ := UZ.existsUnique_classifyingMap T_B vB
      have hα_eq : α_over = α0 := huniqB α_over ⟨Iso.refl vB⟩
      have hcomp_eq : g_over ≫ a = α0 := huniqB (g_over ≫ a) ⟨eClass⟩
      have hOverEq : g_over ≫ a = α_over := hcomp_eq.trans hα_eq.symm
      refine ⟨a.left, ?_, ?_⟩
      · have hleft := congrArg (fun f : T_B ⟶ MZ => f.left) hOverEq
        simpa [g_over, α_over, iS, φr] using hleft
      · exact specULiftZIsTerminal.hom_ext _ _
  -- Apply to the given universal family.
  obtain ⟨M0, -, U0, p0, -, -, hpull0, -⟩ := hB S
  have univIso : ∀ {N P : Over S} (V : universalStableMarkedCurve N r)
      (W : universalStableMarkedCurve P r), Nonempty (N ≅ P) := by
    intro N P V W
    obtain ⟨α, ⟨eα⟩, -⟩ := V.existsUnique_classifyingMap P W.family
    obtain ⟨β, ⟨eβ⟩, -⟩ := W.existsUnique_classifyingMap N V.family
    have hβα : β ≫ α = 𝟙 N := by
      obtain ⟨c, -, hc⟩ := V.existsUnique_classifyingMap N V.family
      have ecomp : Nonempty (V.family ≅
          ((stableMapSlicePseudofunctor (𝟙 S) r).map (β ≫ α).op.toLoc).toFunctor.obj
            V.family) :=
        ⟨eβ ≪≫ ((stableMapSlicePseudofunctor (𝟙 S) r).map β.op.toLoc).toFunctor.mapIso eα ≪≫
          ((Cat.Hom.toNatIso ((stableMapSlicePseudofunctor (𝟙 S) r).mapComp'
            α.op.toLoc β.op.toLoc (β ≫ α).op.toLoc)).app V.family).symm⟩
      have eid : Nonempty (V.family ≅
          ((stableMapSlicePseudofunctor (𝟙 S) r).map (𝟙 N).op.toLoc).toFunctor.obj
            V.family) :=
        ⟨((Cat.Hom.toNatIso ((stableMapSlicePseudofunctor (𝟙 S) r).mapId
          (LocallyDiscrete.mk (op N)))).app V.family).symm⟩
      exact (hc _ ecomp).trans (hc _ eid).symm
    have hαβ : α ≫ β = 𝟙 P := by
      obtain ⟨c, -, hc⟩ := W.existsUnique_classifyingMap P W.family
      have ecomp : Nonempty (W.family ≅
          ((stableMapSlicePseudofunctor (𝟙 S) r).map (α ≫ β).op.toLoc).toFunctor.obj
            W.family) :=
        ⟨eα ≪≫ ((stableMapSlicePseudofunctor (𝟙 S) r).map α.op.toLoc).toFunctor.mapIso eβ ≪≫
          ((Cat.Hom.toNatIso ((stableMapSlicePseudofunctor (𝟙 S) r).mapComp'
            β.op.toLoc α.op.toLoc (α ≫ β).op.toLoc)).app W.family).symm⟩
      have eid : Nonempty (W.family ≅
          ((stableMapSlicePseudofunctor (𝟙 S) r).map (𝟙 P).op.toLoc).toFunctor.obj
            W.family) :=
        ⟨((Cat.Hom.toNatIso ((stableMapSlicePseudofunctor (𝟙 S) r).mapId
          (LocallyDiscrete.mk (op P)))).app W.family).symm⟩
      exact (hc _ ecomp).trans (hc _ eid).symm
    exact ⟨⟨β, α, hβα, hαβ⟩⟩
  obtain ⟨e⟩ := univIso U U0
  haveI : IsIso e.hom.left :=
    ⟨e.inv.left,
      congrArg (fun f : M ⟶ M => f.left) e.hom_inv_id,
      congrArg (fun f : M0 ⟶ M0 => f.left) e.inv_hom_id⟩
  have hM0_smooth : Smooth M0.hom :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) hpull0 hMZ_smooth
  have hfac : M.hom = e.hom.left ≫ M0.hom := (Over.w e.hom).symm
  rw [hfac]
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @Smooth)
    e.hom.left M0.hom).mpr hM0_smooth

end HodgeAtoms.Stack
