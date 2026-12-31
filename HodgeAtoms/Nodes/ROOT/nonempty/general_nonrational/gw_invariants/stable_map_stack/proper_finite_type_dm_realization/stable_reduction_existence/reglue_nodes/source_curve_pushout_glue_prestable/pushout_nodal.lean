module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions
public import StacksFrontier.AlgebraicGeometry.Pushout.InducedSmooth
public import StacksFrontier.AlgebraicGeometry.Pushout.TopologicalRestriction
public import StacksFrontier.AlgebraicGeometry.Thickenings.OpenRestriction
public import StacksFrontier.AlgebraicGeometry.DeformationNormalCone.ConormalNaturality
import StacksFrontier.AlgebraicGeometry.FormalGeometry.AlgebraizationCoherentFormal.NonAlgebraizableLevelEpi
public import StacksFrontier.AlgebraicGeometry.Limits.FiniteTypeApproximation.Induction
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.node_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.section_chart

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Given two closed immersions `i : Z ⟶ X` and `j : Z ⟶ Y` and opens `U ⊆ X`,
`V ⊆ Y`, there are opens `O₁ ≤ U` and `O₂ ≤ V` with the same preimage in `Z`, namely
the intersection of the preimages of `U` and `V`. -/
theorem pushoutNodal_exists_common_opens {Z X Y : Scheme.{u}} (i : Z ⟶ X) (j : Z ⟶ Y)
    [IsClosedImmersion i] [IsClosedImmersion j] (U : X.Opens) (V : Y.Opens) :
    ∃ (O₁ : X.Opens) (O₂ : Y.Opens),
      O₁ ≤ U ∧ O₂ ≤ V ∧
        i ⁻¹ᵁ O₁ = i ⁻¹ᵁ U ⊓ j ⁻¹ᵁ V ∧ j ⁻¹ᵁ O₂ = i ⁻¹ᵁ U ⊓ j ⁻¹ᵁ V := by
  classical
  let W : Z.Opens := i ⁻¹ᵁ U ⊓ j ⁻¹ᵁ V
  obtain ⟨O₁, hO₁⟩ := Stacks.Deformation.exists_opens_preimage_eq i W
  obtain ⟨O₂, hO₂⟩ := Stacks.Deformation.exists_opens_preimage_eq j W
  have hpre₁ : i ⁻¹ᵁ (O₁ ⊓ U) = W := by
    rw [Scheme.Hom.preimage_inf, hO₁, inf_eq_left.mpr inf_le_left]
  have hpre₂ : j ⁻¹ᵁ (O₂ ⊓ V) = W := by
    rw [Scheme.Hom.preimage_inf, hO₂, inf_eq_left.mpr inf_le_right]
  exact ⟨O₁ ⊓ U, O₂ ⊓ V, inf_le_right, inf_le_right, hpre₁, hpre₂⟩

/-- Restriction of a morphism to an open and its exact preimage is cartesian; after
composing both maps to a third scheme with a monomorphism this remains cartesian. -/
theorem pushoutNodal_isPullback_resLE_comp_mono {Z Y X : Scheme.{u}} (f : Z ⟶ Y)
    {O : Y.Opens} {V : Z.Opens} (h : f ⁻¹ᵁ O = V) (g : Y ⟶ X) [Mono g] :
    IsPullback (f.resLE O V h.ge) V.ι (O.ι ≫ g) (f ≫ g) :=
  (Stacks.Thickenings.isPullback_resLE_of_preimage_eq f h).comp_mono g

/-- Restricting a pullback square with first leg a morphism `f.resLE U (f⁻¹ U)` to an
open `O ≤ U` and an open `W ≤ f⁻¹ U` with `f⁻¹ O = W` gives a pullback square. -/
theorem pushoutNodal_isPullback_resLE_target {Z X A0 A1 : Scheme.{u}} (f : Z ⟶ X)
    (U : X.Opens) (q : (f ⁻¹ᵁ U).toScheme ⟶ A0) (π : U.toScheme ⟶ A1)
    (b : A0 ⟶ A1) (H : IsPullback (f.resLE U (f ⁻¹ᵁ U) le_rfl) q π b)
    (O : X.Opens) (hOU : O ≤ U) (W : Z.Opens) (hW : f ⁻¹ᵁ O = W) :
    IsPullback (f.resLE O W hW.ge)
      (Z.homOfLE (by rw [← hW]; exact Scheme.Hom.preimage_mono (f := f) hOU) ≫ q)
      (X.homOfLE hOU ≫ π) b := by
  classical
  let i1 := f.resLE U (f ⁻¹ᵁ U) le_rfl
  let OU : U.toScheme.Opens := U.ι ⁻¹ᵁ O
  let W1 : (f ⁻¹ᵁ U).toScheme.Opens := (f ⁻¹ᵁ U).ι ⁻¹ᵁ W
  have hpre : i1 ⁻¹ᵁ OU = W1 := by
    dsimp only [i1, OU, W1]
    rw [← Scheme.Hom.comp_preimage (f.resLE U (f ⁻¹ᵁ U) le_rfl) U.ι O,
      Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_preimage, hW]
  let i' := f.resLE O W hW.ge
  let hmap : W.toScheme ⟶ A0 :=
    Z.homOfLE (by rw [← hW]; exact Scheme.Hom.preimage_mono (f := f) hOU) ≫ q
  let f' : O.toScheme ⟶ A1 := X.homOfLE hOU ≫ π
  have Hrest : IsPullback (i1.resLE OU W1 hpre.ge) (W1.ι ≫ q) (OU.ι ≫ π) b := by
    exact (Stacks.Thickenings.isPullback_resLE_of_preimage_eq i1 hpre).paste_vert H
  let eW : W.toScheme ≅ W1.toScheme :=
    Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage (f ⁻¹ᵁ U)
      (by rw [← hW]; exact Scheme.Hom.preimage_mono (f := f) hOU)
  let eO : O.toScheme ≅ OU.toScheme :=
    Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage U hOU
  have hcomm_fst : eW.hom ≫ i1.resLE OU W1 hpre.ge = i' ≫ eO.hom := by
    apply (cancel_mono OU.ι).mp
    simp only [Category.assoc]
    rw [Scheme.Hom.resLE_comp_ι]
    rw [← Category.assoc, Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage_hom_ι]
    dsimp only [i1, i']
    rw [Scheme.Hom.map_resLE]
    rw [Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage_hom_ι]
    rw [Scheme.Hom.resLE_map]
  have hcomm_snd : eW.hom ≫ (W1.ι ≫ q) = hmap ≫ 𝟙 A0 := by
    rw [Category.comp_id]
    simp only [hmap]
    rw [← Category.assoc, Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage_hom_ι]
  have hcomm_f : eO.hom ≫ (OU.ι ≫ π) = f' ≫ 𝟙 A1 := by
    rw [Category.comp_id]
    simp only [f']
    rw [← Category.assoc, Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage_hom_ι]
  have hcomm_g : (𝟙 A0) ≫ b = b ≫ 𝟙 A1 := by simp
  have hout := Hrest.of_iso' eW eO (Iso.refl A0) (Iso.refl A1)
    hcomm_fst hcomm_snd hcomm_f hcomm_g
  simpa only [i', hmap, f'] using hout

/-- Away from the glued locus on one side of a pushout of closed immersions, the
restriction to the complement of the other side is an open immersion onto a chart. -/
theorem pushoutNodal_side_local {S Z X Y P : Scheme.{u}} {i : Z ⟶ X} {j : Z ⟶ Y}
    {a : X ⟶ P} {b : Y ⟶ P} [IsClosedImmersion i] [IsClosedImmersion j]
    (h : IsPushout i j a b) (p : P ⟶ S)
    (hX : AtWorstNodalOfRelativeDimensionOne (a ≫ p))
    (x : X) (hxi : x ∉ Set.range i) :
    ∃ (T : Scheme.{u}) (e : T ⟶ P), Etale e ∧ a x ∈ Set.range e ∧
      AtWorstNodalOfRelativeDimensionOne (e ≫ p) := by
  classical
  obtain ⟨ha, hb, hpb, hcov⟩ := pushoutBasic_A4 (S := S) h
  haveI : IsClosedImmersion a := ha
  haveI : IsClosedImmersion b := hb
  let U : P.Opens := ⟨(Set.range ⇑b)ᶜ,
    isOpen_compl_iff.mpr (inferInstance : IsClosedImmersion b).isClosedEmbedding.2⟩
  have hbU : b ⁻¹ᵁ U = ⊥ := by
    ext y
    simp [U]
  have haxU : a x ∈ U := by
    show a x ∉ Set.range ⇑b
    rintro ⟨y, hxy⟩
    obtain ⟨z, hz1, hz2⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := a) (g := b)
        x y hxy.symm
    have hweq : i (hpb.isoPullback.inv z) = x := by
      rw [← Scheme.Hom.comp_apply, hpb.isoPullback_inv_fst, hz1]
    exact hxi ⟨hpb.isoPullback.inv z, hweq⟩
  haveI : IsIso (a ∣_ U) :=
    Stacks.AlgebraicGeometry.isIso_morphismRestrict_of_isPushout_of_preimage_eq_bot h U hbU
  let V : X.Opens := a ⁻¹ᵁ U
  have hxV : x ∈ V := haxU
  let xV : V.toScheme := ⟨x, hxV⟩
  have hopen : IsOpenImmersion (V.ι ≫ a) := by
    have h := morphismRestrict_ι a U
    change IsOpenImmersion ((a ⁻¹ᵁ U).ι ≫ a)
    rw [← h]
    infer_instance
  haveI : IsOpenImmersion (V.ι ≫ a) := hopen
  refine ⟨V.toScheme, V.ι ≫ a, inferInstance, ⟨xV, ?_⟩, ?_⟩
  · rw [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
  · have heq : (V.ι ≫ a) ≫ p = V.ι ≫ (a ≫ p) := Category.assoc V.ι a p
    rw [heq]
    exact hX.comp_of_etale V.ι

/-- At a glued point, the local node chart of either side glues to give an étale chart
of the pushout which is at worst nodal over the base. -/
theorem pushoutNodal_glued_local {S Z X Y P : Scheme.{u}} {i : Z ⟶ X} {j : Z ⟶ Y}
    {a : X ⟶ P} {b : Y ⟶ P} [IsClosedImmersion i] [IsClosedImmersion j]
    (h : IsPushout i j a b) (p : P ⟶ S) [Etale (i ≫ a ≫ p)]
    (VX : X.Opens) (hVX : Set.range i ⊆ VX) (hsX : SmoothOfRelativeDimension 1 (VX.ι ≫ a ≫ p))
    (VY : Y.Opens) (hVY : Set.range j ⊆ VY) (hsY : SmoothOfRelativeDimension 1 (VY.ι ≫ b ≫ p))
    (z : Z) :
    ∃ (T : Scheme.{u}) (e : T ⟶ P), Etale e ∧ a (i z) ∈ Set.range e ∧
      AtWorstNodalOfRelativeDimensionOne (e ≫ p) := by
  classical
  have hVX' : Set.range i ⊆ Set.range VX.ι := by simpa using hVX
  have hVY' : Set.range j ⊆ Set.range VY.ι := by simpa using hVY
  let iV : Z ⟶ VX.toScheme := IsOpenImmersion.lift VX.ι i hVX'
  let jV : Z ⟶ VY.toScheme := IsOpenImmersion.lift VY.ι j hVY'
  have hiV_fac : iV ≫ VX.ι = i := IsOpenImmersion.lift_fac VX.ι i hVX'
  have hjV_fac : jV ≫ VY.ι = j := IsOpenImmersion.lift_fac VY.ι j hVY'
  haveI : IsClosedImmersion iV := by
    haveI : IsClosedImmersion (iV ≫ VX.ι) := by
      rw [hiV_fac]
      infer_instance
    exact IsClosedImmersion.of_comp iV VX.ι
  haveI : IsClosedImmersion jV := by
    haveI : IsClosedImmersion (jV ≫ VY.ι) := by
      rw [hjV_fac]
      infer_instance
    exact IsClosedImmersion.of_comp jV VY.ι
  haveI hSmoothX : SmoothOfRelativeDimension 1 (VX.ι ≫ a ≫ p) := hsX
  haveI hSmoothY : SmoothOfRelativeDimension 1 (VY.ι ≫ b ≫ p) := hsY
  have hEqX : iV ≫ (VX.ι ≫ a ≫ p) = i ≫ a ≫ p := by
    calc
      iV ≫ (VX.ι ≫ a ≫ p) = (iV ≫ VX.ι) ≫ (a ≫ p) :=
        (Category.assoc iV VX.ι (a ≫ p)).symm
      _ = i ≫ (a ≫ p) := by rw [hiV_fac]
  have hEqY : jV ≫ (VY.ι ≫ b ≫ p) = i ≫ a ≫ p := by
    calc
      jV ≫ (VY.ι ≫ b ≫ p) = (jV ≫ VY.ι) ≫ (b ≫ p) :=
        (Category.assoc jV VY.ι (b ≫ p)).symm
      _ = j ≫ (b ≫ p) := by rw [hjV_fac]
      _ = (j ≫ b) ≫ p := (Category.assoc j b p).symm
      _ = (i ≫ a) ≫ p := by rw [h.w]
      _ = i ≫ (a ≫ p) := Category.assoc i a p
  have hEtX : Etale (iV ≫ (VX.ι ≫ a ≫ p)) := by
    rw [hEqX]
    infer_instance
  have hEtY : Etale (jV ≫ (VY.ι ≫ b ≫ p)) := by
    rw [hEqY]
    infer_instance
  let A0 : Scheme.{u} := AffineSpace (ULift.{u} (Fin 0)) S
  let A1s : Scheme.{u} := AffineSpace (ULift.{u} (Fin (0 + 1))) S
  let A0over : A0 ⟶ S := (AffineSpace.over (ULift.{u} (Fin 0)) S).hom
  let A1over : A1s ⟶ S := (AffineSpace.over (ULift.{u} (Fin (0 + 1))) S).hom
  let cse : A0 ⟶ A1s := Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1
  haveI : IsClosedImmersion cse :=
    Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding_isClosedImmersion S 0 1
  have hcse_over : cse ≫ A1over = A0over :=
    Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding_over S 0 1
  let nodeMap : pushout cse cse ⟶ S := pushout.desc A1over A1over rfl
  have hNode : AtWorstNodalOfRelativeDimensionOne nodeMap := A2 S
  obtain ⟨U1, hzU1, π1, q1, hπ1et, hπ1over, hsq1⟩ :=
    A3 (VX.ι ≫ a ≫ p) iV z
  obtain ⟨U2, hzU2, π2, q2, hπ2et, hπ2over, hsq2⟩ :=
    A3 (VY.ι ≫ b ≫ p) jV z
  let W0 : Z.Opens := iV ⁻¹ᵁ U1 ⊓ jV ⁻¹ᵁ U2
  obtain ⟨O1, O2, hO1U1, hO2U2, hO1pre, hO2pre⟩ :=
    pushoutNodal_exists_common_opens iV jV U1 U2
  have hO1W : iV ⁻¹ᵁ O1 = W0 := hO1pre
  have hO2W : jV ⁻¹ᵁ O2 = W0 := hO2pre
  have hW0Z1 : W0 ≤ iV ⁻¹ᵁ U1 := by
    dsimp only [W0]
    exact inf_le_left
  have hW0Z2 : W0 ≤ jV ⁻¹ᵁ U2 := by
    dsimp only [W0]
    exact inf_le_right
  have hzW0 : z ∈ W0 := ⟨hzU1, hzU2⟩
  let i' : W0.toScheme ⟶ O1.toScheme := iV.resLE O1 W0 hO1W.ge
  let j' : W0.toScheme ⟶ O2.toScheme := jV.resLE O2 W0 hO2W.ge
  haveI : IsClosedImmersion i' :=
    Stacks.AlgebraicGeometry.Scheme.Hom.isClosedImmersion_resLE iV hO1W
  haveI : IsClosedImmersion j' :=
    Stacks.AlgebraicGeometry.Scheme.Hom.isClosedImmersion_resLE jV hO2W
  let fX1 : O1.toScheme ⟶ X := O1.ι ≫ VX.ι
  let gY1 : O2.toScheme ⟶ Y := O2.ι ≫ VY.ι
  haveI : Etale fX1 := by
    dsimp only [fX1]
    infer_instance
  haveI : Etale gY1 := by
    dsimp only [gY1]
    infer_instance
  have hX1 : IsPullback i' W0.ι fX1 i := by
    have h0 := pushoutNodal_isPullback_resLE_comp_mono iV hO1W VX.ι
    rw [hiV_fac] at h0
    dsimp only [i', fX1]
    exact h0
  have hY1 : IsPullback j' W0.ι gY1 j := by
    have h0 := pushoutNodal_isPullback_resLE_comp_mono jV hO2W VY.ι
    rw [hjV_fac] at h0
    dsimp only [j', gY1]
    exact h0
  have w1 : i' ≫ fX1 ≫ pushout.inl i j = j' ≫ gY1 ≫ pushout.inr i j := by
    calc
      i' ≫ fX1 ≫ pushout.inl i j = (i' ≫ fX1) ≫ pushout.inl i j :=
        (Category.assoc i' fX1 (pushout.inl i j)).symm
      _ = (W0.ι ≫ i) ≫ pushout.inl i j := by rw [hX1.w]
      _ = W0.ι ≫ (i ≫ pushout.inl i j) := Category.assoc W0.ι i (pushout.inl i j)
      _ = W0.ι ≫ (j ≫ pushout.inr i j) := by rw [pushout.condition]
      _ = (W0.ι ≫ j) ≫ pushout.inr i j := (Category.assoc W0.ι j (pushout.inr i j)).symm
      _ = (j' ≫ gY1) ≫ pushout.inr i j := by rw [hY1.w]
      _ = j' ≫ gY1 ≫ pushout.inr i j := Category.assoc j' gY1 (pushout.inr i j)
  let desc1 : pushout i' j' ⟶ pushout i j :=
    pushout.desc (fX1 ≫ pushout.inl i j) (gY1 ≫ pushout.inr i j) w1
  haveI : Etale desc1 := by
    dsimp only [desc1]
    exact A1 hX1 hY1 w1
  let e1 : pushout i' j' ⟶ P := desc1 ≫ h.isoPushout.inv
  haveI : Etale e1 := by
    dsimp only [e1]
    infer_instance
  have hinl_inv : pushout.inl i j ≫ h.isoPushout.inv = a := by
    rw [← h.inl_isoPushout_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hinr_inv : pushout.inr i j ≫ h.isoPushout.inv = b := by
    rw [← h.inr_isoPushout_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hinl_e1 : pushout.inl i' j' ≫ e1 = fX1 ≫ a := by
    calc
      pushout.inl i' j' ≫ e1 = (pushout.inl i' j' ≫ desc1) ≫ h.isoPushout.inv :=
        (Category.assoc _ _ _).symm
      _ = (fX1 ≫ pushout.inl i j) ≫ h.isoPushout.inv := by
        rw [show pushout.inl i' j' ≫ desc1 = fX1 ≫ pushout.inl i j from
          pushout.inl_desc (fX1 ≫ pushout.inl i j) (gY1 ≫ pushout.inr i j) w1]
      _ = fX1 ≫ (pushout.inl i j ≫ h.isoPushout.inv) := Category.assoc _ _ _
      _ = fX1 ≫ a := by rw [hinl_inv]
  have hinr_e1 : pushout.inr i' j' ≫ e1 = gY1 ≫ b := by
    calc
      pushout.inr i' j' ≫ e1 = (pushout.inr i' j' ≫ desc1) ≫ h.isoPushout.inv :=
        (Category.assoc _ _ _).symm
      _ = (gY1 ≫ pushout.inr i j) ≫ h.isoPushout.inv := by
        rw [show pushout.inr i' j' ≫ desc1 = gY1 ≫ pushout.inr i j from
          pushout.inr_desc (fX1 ≫ pushout.inl i j) (gY1 ≫ pushout.inr i j) w1]
      _ = gY1 ≫ (pushout.inr i j ≫ h.isoPushout.inv) := Category.assoc _ _ _
      _ = gY1 ≫ b := by rw [hinr_inv]
  let hmap1 : W0.toScheme ⟶ A0 := Z.homOfLE hW0Z1 ≫ q1
  let hmap2 : W0.toScheme ⟶ A0 := Z.homOfLE hW0Z2 ≫ q2
  have hq1_base : q1 ≫ A0over = (iV ⁻¹ᵁ U1).ι ≫ ((i ≫ a) ≫ p) := by
    calc
      q1 ≫ A0over = q1 ≫ (cse ≫ A1over) := by rw [hcse_over]
      _ = (q1 ≫ cse) ≫ A1over := (Category.assoc q1 cse A1over).symm
      _ = ((iV.resLE U1 (iV ⁻¹ᵁ U1) le_rfl) ≫ π1) ≫ A1over := by rw [← hsq1.w]
      _ = (iV.resLE U1 (iV ⁻¹ᵁ U1) le_rfl) ≫ (π1 ≫ A1over) :=
        Category.assoc _ _ _
      _ = (iV.resLE U1 (iV ⁻¹ᵁ U1) le_rfl) ≫ (U1.ι ≫ (VX.ι ≫ a ≫ p)) := by
        rw [hπ1over]
      _ = ((iV.resLE U1 (iV ⁻¹ᵁ U1) le_rfl) ≫ U1.ι) ≫ (VX.ι ≫ a ≫ p) :=
        (Category.assoc _ _ _).symm
      _ = ((iV ⁻¹ᵁ U1).ι ≫ iV) ≫ (VX.ι ≫ a ≫ p) := by
        rw [Scheme.Hom.resLE_comp_ι]
      _ = (iV ⁻¹ᵁ U1).ι ≫ (iV ≫ (VX.ι ≫ a ≫ p)) := Category.assoc _ _ _
      _ = (iV ⁻¹ᵁ U1).ι ≫ (i ≫ a ≫ p) := by rw [hEqX]
      _ = (iV ⁻¹ᵁ U1).ι ≫ ((i ≫ a) ≫ p) := by rw [Category.assoc]
  have hq2_base : q2 ≫ A0over = (jV ⁻¹ᵁ U2).ι ≫ ((j ≫ b) ≫ p) := by
    have hEqY' : jV ≫ (VY.ι ≫ b ≫ p) = j ≫ b ≫ p := by
      calc
        jV ≫ (VY.ι ≫ b ≫ p) = (jV ≫ VY.ι) ≫ (b ≫ p) :=
          (Category.assoc jV VY.ι (b ≫ p)).symm
        _ = j ≫ (b ≫ p) := by rw [hjV_fac]
    calc
      q2 ≫ A0over = q2 ≫ (cse ≫ A1over) := by rw [hcse_over]
      _ = (q2 ≫ cse) ≫ A1over := (Category.assoc q2 cse A1over).symm
      _ = ((jV.resLE U2 (jV ⁻¹ᵁ U2) le_rfl) ≫ π2) ≫ A1over := by rw [← hsq2.w]
      _ = (jV.resLE U2 (jV ⁻¹ᵁ U2) le_rfl) ≫ (π2 ≫ A1over) :=
        Category.assoc _ _ _
      _ = (jV.resLE U2 (jV ⁻¹ᵁ U2) le_rfl) ≫ (U2.ι ≫ (VY.ι ≫ b ≫ p)) := by
        rw [hπ2over]
      _ = ((jV.resLE U2 (jV ⁻¹ᵁ U2) le_rfl) ≫ U2.ι) ≫ (VY.ι ≫ b ≫ p) :=
        (Category.assoc _ _ _).symm
      _ = ((jV ⁻¹ᵁ U2).ι ≫ jV) ≫ (VY.ι ≫ b ≫ p) := by
        rw [Scheme.Hom.resLE_comp_ι]
      _ = (jV ⁻¹ᵁ U2).ι ≫ (jV ≫ (VY.ι ≫ b ≫ p)) := Category.assoc _ _ _
      _ = (jV ⁻¹ᵁ U2).ι ≫ (j ≫ b ≫ p) := by rw [hEqY']
      _ = (jV ⁻¹ᵁ U2).ι ≫ ((j ≫ b) ≫ p) := by rw [Category.assoc]
  have hbase_eq : hmap1 ≫ A0over = hmap2 ≫ A0over := by
    calc
      hmap1 ≫ A0over = Z.homOfLE hW0Z1 ≫ (q1 ≫ A0over) :=
        Category.assoc (Z.homOfLE hW0Z1) q1 A0over
      _ = Z.homOfLE hW0Z1 ≫ ((iV ⁻¹ᵁ U1).ι ≫ ((i ≫ a) ≫ p)) := by rw [hq1_base]
      _ = (Z.homOfLE hW0Z1 ≫ (iV ⁻¹ᵁ U1).ι) ≫ ((i ≫ a) ≫ p) :=
        (Category.assoc _ _ _).symm
      _ = W0.ι ≫ ((i ≫ a) ≫ p) := by rw [Scheme.homOfLE_ι]
      _ = W0.ι ≫ ((j ≫ b) ≫ p) := by rw [h.w]
      _ = (Z.homOfLE hW0Z2 ≫ (jV ⁻¹ᵁ U2).ι) ≫ ((j ≫ b) ≫ p) := by
        rw [Scheme.homOfLE_ι]
      _ = Z.homOfLE hW0Z2 ≫ ((jV ⁻¹ᵁ U2).ι ≫ ((j ≫ b) ≫ p)) :=
        Category.assoc (Z.homOfLE hW0Z2) (jV ⁻¹ᵁ U2).ι ((j ≫ b) ≫ p)
      _ = Z.homOfLE hW0Z2 ≫ (q2 ≫ A0over) := by rw [hq2_base]
      _ = hmap2 ≫ A0over :=
        (Category.assoc (Z.homOfLE hW0Z2) q2 A0over).symm
  have hmap_eq : hmap1 = hmap2 := by
    apply AffineSpace.hom_ext
    · exact hbase_eq
    · intro i
      exact Fin.elim0 i.down
  let f1 : O1.toScheme ⟶ A1s := VX.toScheme.homOfLE hO1U1 ≫ π1
  let f2 : O2.toScheme ⟶ A1s := VY.toScheme.homOfLE hO2U2 ≫ π2
  haveI : Etale f1 := by
    dsimp only [f1]
    infer_instance
  haveI : Etale f2 := by
    dsimp only [f2]
    infer_instance
  have hX2 : IsPullback i' hmap1 f1 cse := by
    have h0 := pushoutNodal_isPullback_resLE_target iV U1 q1 π1 cse hsq1
      O1 hO1U1 W0 hO1W
    dsimp only [i', hmap1, f1, cse]
    exact h0
  have hY2' : IsPullback j' hmap2 f2 cse := by
    have h0 := pushoutNodal_isPullback_resLE_target jV U2 q2 π2 cse hsq2
      O2 hO2U2 W0 hO2W
    dsimp only [j', hmap2, f2, cse]
    exact h0
  have hY2 : IsPullback j' hmap1 f2 cse := by
    rw [hmap_eq]
    exact hY2'
  have w2 : i' ≫ f1 ≫ pushout.inl cse cse = j' ≫ f2 ≫ pushout.inr cse cse := by
    calc
      i' ≫ f1 ≫ pushout.inl cse cse = (i' ≫ f1) ≫ pushout.inl cse cse :=
        (Category.assoc i' f1 (pushout.inl cse cse)).symm
      _ = (hmap1 ≫ cse) ≫ pushout.inl cse cse := by rw [hX2.w]
      _ = hmap1 ≫ (cse ≫ pushout.inl cse cse) := Category.assoc _ _ _
      _ = hmap1 ≫ (cse ≫ pushout.inr cse cse) := by rw [pushout.condition]
      _ = (hmap1 ≫ cse) ≫ pushout.inr cse cse :=
        (Category.assoc hmap1 cse (pushout.inr cse cse)).symm
      _ = (j' ≫ f2) ≫ pushout.inr cse cse := by rw [hY2.w]
      _ = j' ≫ f2 ≫ pushout.inr cse cse := Category.assoc j' f2 (pushout.inr cse cse)
  let desc2 : pushout i' j' ⟶ pushout cse cse :=
    pushout.desc (f1 ≫ pushout.inl cse cse) (f2 ≫ pushout.inr cse cse) w2
  haveI : Etale desc2 := by
    dsimp only [desc2]
    exact A1 hX2 hY2 w2
  have hinl_node : pushout.inl cse cse ≫ nodeMap = A1over := by
    dsimp only [nodeMap]
    exact pushout.inl_desc A1over A1over rfl
  have hinr_node : pushout.inr cse cse ≫ nodeMap = A1over := by
    dsimp only [nodeMap]
    exact pushout.inr_desc A1over A1over rfl
  have hinl_desc2 : pushout.inl i' j' ≫ desc2 =
      f1 ≫ pushout.inl cse cse := by
    dsimp only [desc2]
    exact pushout.inl_desc _ _ _
  have hinr_desc2 : pushout.inr i' j' ≫ desc2 =
      f2 ≫ pushout.inr cse cse := by
    dsimp only [desc2]
    exact pushout.inr_desc _ _ _
  have hcomp_inl : pushout.inl i' j' ≫ (e1 ≫ p) =
      pushout.inl i' j' ≫ (desc2 ≫ nodeMap) := by
    have hlhs : pushout.inl i' j' ≫ (e1 ≫ p) =
        O1.ι ≫ VX.ι ≫ a ≫ p := by
      calc
        pushout.inl i' j' ≫ (e1 ≫ p) = (pushout.inl i' j' ≫ e1) ≫ p :=
          (Category.assoc _ _ _).symm
        _ = (fX1 ≫ a) ≫ p := by rw [hinl_e1]
        _ = fX1 ≫ (a ≫ p) := Category.assoc fX1 a p
        _ = O1.ι ≫ VX.ι ≫ a ≫ p := by
          dsimp only [fX1]
          rw [Category.assoc]
    have hrhs : pushout.inl i' j' ≫ (desc2 ≫ nodeMap) =
        O1.ι ≫ VX.ι ≫ a ≫ p := by
      calc
        pushout.inl i' j' ≫ (desc2 ≫ nodeMap) =
            (pushout.inl i' j' ≫ desc2) ≫ nodeMap := (Category.assoc _ _ _).symm
        _ = (f1 ≫ pushout.inl cse cse) ≫ nodeMap := by rw [hinl_desc2]
        _ = f1 ≫ (pushout.inl cse cse ≫ nodeMap) := Category.assoc _ _ _
        _ = f1 ≫ A1over := by rw [hinl_node]
        _ = (VX.toScheme.homOfLE hO1U1 ≫ π1) ≫ A1over := by dsimp only [f1]
        _ = VX.toScheme.homOfLE hO1U1 ≫ (π1 ≫ A1over) := Category.assoc _ _ _
        _ = VX.toScheme.homOfLE hO1U1 ≫ (U1.ι ≫ (VX.ι ≫ a ≫ p)) := by
          rw [hπ1over]
        _ = (VX.toScheme.homOfLE hO1U1 ≫ U1.ι) ≫ (VX.ι ≫ a ≫ p) :=
          (Category.assoc _ _ _).symm
        _ = O1.ι ≫ (VX.ι ≫ a ≫ p) := by rw [Scheme.homOfLE_ι]
        _ = O1.ι ≫ VX.ι ≫ a ≫ p := rfl
    exact hlhs.trans hrhs.symm
  have hcomp_inr : pushout.inr i' j' ≫ (e1 ≫ p) =
      pushout.inr i' j' ≫ (desc2 ≫ nodeMap) := by
    have hlhs : pushout.inr i' j' ≫ (e1 ≫ p) =
        O2.ι ≫ VY.ι ≫ b ≫ p := by
      calc
        pushout.inr i' j' ≫ (e1 ≫ p) = (pushout.inr i' j' ≫ e1) ≫ p :=
          (Category.assoc _ _ _).symm
        _ = (gY1 ≫ b) ≫ p := by rw [hinr_e1]
        _ = gY1 ≫ (b ≫ p) := Category.assoc gY1 b p
        _ = O2.ι ≫ VY.ι ≫ b ≫ p := by
          dsimp only [gY1]
          rw [Category.assoc]
    have hrhs : pushout.inr i' j' ≫ (desc2 ≫ nodeMap) =
        O2.ι ≫ VY.ι ≫ b ≫ p := by
      calc
        pushout.inr i' j' ≫ (desc2 ≫ nodeMap) =
            (pushout.inr i' j' ≫ desc2) ≫ nodeMap := (Category.assoc _ _ _).symm
        _ = (f2 ≫ pushout.inr cse cse) ≫ nodeMap := by rw [hinr_desc2]
        _ = f2 ≫ (pushout.inr cse cse ≫ nodeMap) := Category.assoc _ _ _
        _ = f2 ≫ A1over := by rw [hinr_node]
        _ = (VY.toScheme.homOfLE hO2U2 ≫ π2) ≫ A1over := by dsimp only [f2]
        _ = VY.toScheme.homOfLE hO2U2 ≫ (π2 ≫ A1over) := Category.assoc _ _ _
        _ = VY.toScheme.homOfLE hO2U2 ≫ (U2.ι ≫ (VY.ι ≫ b ≫ p)) := by
          rw [hπ2over]
        _ = (VY.toScheme.homOfLE hO2U2 ≫ U2.ι) ≫ (VY.ι ≫ b ≫ p) :=
          (Category.assoc _ _ _).symm
        _ = O2.ι ≫ (VY.ι ≫ b ≫ p) := by rw [Scheme.homOfLE_ι]
        _ = O2.ι ≫ VY.ι ≫ b ≫ p := rfl
    exact hlhs.trans hrhs.symm
  have he1p_eq : e1 ≫ p = desc2 ≫ nodeMap :=
    pushout.hom_ext hcomp_inl hcomp_inr
  have hnodal_e1p : AtWorstNodalOfRelativeDimensionOne (e1 ≫ p) := by
    rw [he1p_eq]
    exact hNode.comp_of_etale desc2
  have hO1z : O1.ι (i' ⟨z, hzW0⟩) = iV z := by
    dsimp only [i']
    change (iV.resLE O1 W0 hO1W.ge ⟨z, hzW0⟩).val = iV z
    exact Scheme.Hom.coe_resLE_apply (f := iV) (e := hO1W.ge) (x := ⟨z, hzW0⟩)
  have hpt : (fX1 ≫ a) (i' ⟨z, hzW0⟩) = a (i z) := by
    rw [Scheme.Hom.comp_apply]
    dsimp only [fX1]
    rw [Scheme.Hom.comp_apply, hO1z]
    exact congrArg a (by rw [← Scheme.Hom.comp_apply, hiV_fac])
  refine ⟨pushout i' j', e1, inferInstance, ?_, hnodal_e1p⟩
  refine ⟨pushout.inl i' j' (i' ⟨z, hzW0⟩), ?_⟩
  rw [← Scheme.Hom.comp_apply, hinl_e1]
  exact hpt

/-- Inserting a nodal curve pushout at glued points: if both sides are at worst nodal
of relative dimension one and the gluing section is étale over the base, then the
pushout is at worst nodal of relative dimension one. -/
theorem pushoutNodal_A5 {S Z X Y P : Scheme.{u}} {i : Z ⟶ X} {j : Z ⟶ Y}
    {a : X ⟶ P} {b : Y ⟶ P} [IsClosedImmersion i] [IsClosedImmersion j]
    (h : IsPushout i j a b) (p : P ⟶ S) [Etale (i ≫ a ≫ p)]
    (hX : AtWorstNodalOfRelativeDimensionOne (a ≫ p))
    (hY : AtWorstNodalOfRelativeDimensionOne (b ≫ p))
    (VX : X.Opens) (hVX : Set.range i ⊆ VX) (hsX : SmoothOfRelativeDimension 1 (VX.ι ≫ a ≫ p))
    (VY : Y.Opens) (hVY : Set.range j ⊆ VY) (hsY : SmoothOfRelativeDimension 1 (VY.ι ≫ b ≫ p)) :
    AtWorstNodalOfRelativeDimensionOne p := by
  classical
  have hcov : ∀ x : P, x ∈ Set.range a ∨ x ∈ Set.range b :=
    (pushoutBasic_A4 (S := S) h).2.2.2
  have hloc : ∀ x : P, ∃ (T : Scheme.{u}) (e : T ⟶ P),
      Etale e ∧ x ∈ Set.range e ∧ AtWorstNodalOfRelativeDimensionOne (e ≫ p) := by
    intro x
    rcases hcov x with hx | hx
    · obtain ⟨x0, rfl⟩ := hx
      by_cases hxi : x0 ∈ Set.range i
      · obtain ⟨z, rfl⟩ := hxi
        exact pushoutNodal_glued_local h p VX hVX hsX VY hVY hsY z
      · exact pushoutNodal_side_local h p hX x0 hxi
    · obtain ⟨y0, rfl⟩ := hx
      by_cases hyj : y0 ∈ Set.range j
      · obtain ⟨z, rfl⟩ := hyj
        have hpt : a (i z) = b (j z) := by
          have h0 := congrArg (fun φ : Z ⟶ P => φ z) h.w
          simpa [Scheme.Hom.comp_apply] using h0
        obtain ⟨T, e, het, hit, hnod⟩ :=
          pushoutNodal_glued_local h p VX hVX hsX VY hVY hsY z
        refine ⟨T, e, het, ?_, hnod⟩
        rw [← hpt]
        exact hit
      · exact pushoutNodal_side_local h.flip p hY y0 hyj
  let U : P → Scheme.{u} := fun x => Classical.choose (hloc x)
  let e : ∀ x, U x ⟶ P :=
    fun x => Classical.choose (Classical.choose_spec (hloc x))
  haveI : ∀ x, Etale (e x) :=
    fun x => (Classical.choose_spec (Classical.choose_spec (hloc x))).1
  have he_cover : ∀ x : P, ∃ i, x ∈ Set.range (e i) :=
    fun x => ⟨x, (Classical.choose_spec (Classical.choose_spec (hloc x))).2.1⟩
  have he_nodal : ∀ x, AtWorstNodalOfRelativeDimensionOne (e x ≫ p) :=
    fun x => (Classical.choose_spec (Classical.choose_spec (hloc x))).2.2
  exact AtWorstNodalOfRelativeDimensionOne.of_etale_cover p e he_cover he_nodal

end HodgeAtoms.Stack

