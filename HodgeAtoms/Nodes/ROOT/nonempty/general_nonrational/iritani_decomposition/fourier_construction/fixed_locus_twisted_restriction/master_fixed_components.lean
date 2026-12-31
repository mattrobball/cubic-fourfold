module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component.api
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.master_normal_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_fixed_point_classification
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- For the master degeneration of a smooth projective complex variety along a smooth integral
centre of codimension at least two, the infinity copy `X`, the strict transform `Bl_Z X`, and
the centre `Z` (transported along the canonical isomorphism from `masterCenterNormalData`) are
each connected components of the torus fixed-point locus of the master blowup. -/
theorem masterFixedComponents_isTorusFixedComponent
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := masterEquivariantTarget X I
    letI : ModObj (T).X W.over := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let Xt := smoothCenterBlowupVariety X I r hr hcodim
    let centre := masterCenterNormalData X I r hr hcodim
    let Z : SmoothProjectiveComplexVariety := centre.1
    IsTorusFixedComponent W X g.infinityComponent ∧
    IsTorusFixedComponent W Xt g.special ∧
    IsTorusFixedComponent W Z (centre.2.1.hom ≫ g.centerComponent) := by
  let W := masterEquivariantTarget X I
  let : ModObj (T).X W.over := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let Xt := smoothCenterBlowupVariety X I r hr hcodim
  let centre := masterCenterNormalData X I r hr hcodim
  let Z : SmoothProjectiveComplexVariety := centre.1
  let eZ : Z.over ≅ Z[X.over, I] := centre.2.1
  let iX : X.over ⟶ W.over := g.infinityComponent
  let iXt : Xt.over ⟶ W.over := g.special
  let iZ : Z.over ⟶ W.over := eZ.hom ≫ g.centerComponent
  -- Closed immersion and equivariance data from `seidelMasterFixedNormalData`.
  have hnorm := seidelMasterFixedNormalData X.over I r hr hcodim g
  obtain ⟨hXcl, hXmod, -⟩ := hnorm.1
  obtain ⟨hZ0cl, hZ0mod, -⟩ := hnorm.2.1
  obtain ⟨hXtcl, hXtmod, -⟩ := hnorm.2.2
  have hZcl : IsClosedImmersion iZ.left := by
    change IsClosedImmersion (eZ.hom.left ≫ g.centerComponent.left)
    have : IsIso eZ.hom.left := (Over.forget S).map_isIso eZ.hom
    have : IsClosedImmersion g.centerComponent.left := hZ0cl
    infer_instance
  have hZmod :
      letI : ModObj (T).X Z.over := ModObj.trivialAction (T).X Z.over
      IsModHom (T).X iZ := by
    let : ModObj (T).X Z.over := ModObj.trivialAction (T).X Z.over
    let : ModObj (T).X Z[X.over, I] := ModObj.trivialAction (T).X Z[X.over, I]
    refine ⟨?_⟩
    change (snd (T).X Z.over) ≫ (eZ.hom ≫ g.centerComponent) =
      ((T).X ◁ (eZ.hom ≫ g.centerComponent)) ≫ g.action.smul
    have hZ0eq : snd (T).X Z[X.over, I] ≫ g.centerComponent =
        ((T).X ◁ g.centerComponent) ≫ g.action.smul := hZ0mod.smul_hom
    rw [whiskerLeft_comp, Category.assoc, ← hZ0eq, whiskerLeft_snd_assoc]
  -- Fixed-point space and maps into it.
  let Fix := MulAction.fixedPoints ℂˣ (ComplexPoint W.over)
  let components : (X.over ⨿ Bl[X.over, I]) ⨿ Z[X.over, I] ⟶ masterBlowup X.over I :=
    coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
  have hcomp_cl : IsClosedImmersion components.left := g.fixed_closed
  have : Mono components := Over.mono_of_mono_left components
  have hinf_comp :
      (coprod.inl : X.over ⟶ X.over ⨿ Bl[X.over, I]) ≫
        (coprod.inl : X.over ⨿ Bl[X.over, I] ⟶ (X.over ⨿ Bl[X.over, I]) ⨿ Z[X.over, I]) ≫
        components = g.infinityComponent := by
    dsimp only [components]
    rw [coprod.inl_desc, coprod.inl_desc]
  have hsp_comp :
      (coprod.inr : Bl[X.over, I] ⟶ X.over ⨿ Bl[X.over, I]) ≫
        (coprod.inl : X.over ⨿ Bl[X.over, I] ⟶ (X.over ⨿ Bl[X.over, I]) ⨿ Z[X.over, I]) ≫
        components = g.special := by
    dsimp only [components]
    rw [coprod.inl_desc, coprod.inr_desc]
  have hcen_comp :
      (coprod.inr : Z[X.over, I] ⟶ (X.over ⨿ Bl[X.over, I]) ⨿ Z[X.over, I]) ≫
        components = g.centerComponent := by
    dsimp only [components]
    rw [coprod.inr_desc]
  have hfX_mem : ∀ x : ComplexPoint X.over, Point.map iX x ∈ Fix := by
    intro x
    rw [MulAction.mem_fixedPoints]
    intro t
    exact (masterFixedInclusion_equivariant g
      ((coprod.inl : X.over ⟶ X.over ⨿ Bl[X.over, I]) ≫ coprod.inl)
      (by rw [Category.assoc]; exact hinf_comp) t x).symm
  have hfXt_mem : ∀ x : ComplexPoint Xt.over, Point.map iXt x ∈ Fix := by
    intro x
    rw [MulAction.mem_fixedPoints]
    intro t
    exact (masterFixedInclusion_equivariant g
      ((coprod.inr : Bl[X.over, I] ⟶ X.over ⨿ Bl[X.over, I]) ≫ coprod.inl)
      (by rw [Category.assoc]; exact hsp_comp) t x).symm
  have hfZ_mem : ∀ z : ComplexPoint Z.over, Point.map iZ z ∈ Fix := by
    intro z
    rw [MulAction.mem_fixedPoints]
    intro t
    have hz := masterFixedInclusion_equivariant g
      (coprod.inr : Z[X.over, I] ⟶ (X.over ⨿ Bl[X.over, I]) ⨿ Z[X.over, I])
      hcen_comp t (Point.map eZ.hom z)
    exact hz.symm
  let fX : ComplexPoint X.over → Fix := fun x => ⟨Point.map iX x, hfX_mem x⟩
  let fXt : ComplexPoint Xt.over → Fix := fun x => ⟨Point.map iXt x, hfXt_mem x⟩
  let fZ : ComplexPoint Z.over → Fix := fun z => ⟨Point.map iZ z, hfZ_mem z⟩
  have hfX_cont : Continuous fX := (Point.continuous_map iX).subtype_mk hfX_mem
  have hfXt_cont : Continuous fXt := (Point.continuous_map iXt).subtype_mk hfXt_mem
  have hfZ_cont : Continuous fZ := (Point.continuous_map iZ).subtype_mk hfZ_mem
  -- Covering of `Fix` by the three ranges.
  have hcover : Set.range fX ∪ Set.range fXt ∪ Set.range fZ = Set.univ := by
    ext p
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    have hpfix : ∀ t : ℂˣ, t • p.1 = p.1 := MulAction.mem_fixedPoints.mp p.2
    have hcl := masterFixedPointClassification X.over I g p.1 hpfix
    rcases hcl with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨z, hz⟩
    · exact Or.inl (Or.inl ⟨x, Subtype.ext hx⟩)
    · exact Or.inl (Or.inr ⟨x, Subtype.ext hx⟩)
    · refine Or.inr ⟨Point.map eZ.inv z, Subtype.ext ?_⟩
      change (z ≫ eZ.inv) ≫ eZ.hom ≫ g.centerComponent = p.1
      rw [Category.assoc, Iso.inv_hom_id_assoc]
      exact hz
  -- Pairwise disjointness of the three ranges using `Mono components` and two distinct ℂ-points.
  let B2 : Over S := Over.mk
    (Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id ℂ) (RingHom.id ℂ))))
  let e0 : 𝟙_ (Over S) ⟶ B2 := Over.homMk (Spec.map (CommRingCat.ofHom (RingHom.fst ℂ ℂ))) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 S
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom (RingHom.prod (RingHom.id ℂ) (RingHom.id ℂ)) ≫
        CommRingCat.ofHom (RingHom.fst ℂ ℂ) = 𝟙 (CommRingCat.of ℂ) := rfl
    rw [h, Spec.map_id])
  let e1 : 𝟙_ (Over S) ⟶ B2 := Over.homMk (Spec.map (CommRingCat.ofHom (RingHom.snd ℂ ℂ))) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 S
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom (RingHom.prod (RingHom.id ℂ) (RingHom.id ℂ)) ≫
        CommRingCat.ofHom (RingHom.snd ℂ ℂ) = 𝟙 (CommRingCat.of ℂ) := rfl
    rw [h, Spec.map_id])
  have he01 : e0 ≠ e1 := by
    intro h
    have hleft : Spec.map (CommRingCat.ofHom (RingHom.fst ℂ ℂ)) =
        Spec.map (CommRingCat.ofHom (RingHom.snd ℂ ℂ)) := congrArg CommaMorphism.left h
    have hring := Spec.map_injective hleft
    have hval := congrArg (fun φ : CommRingCat.of (ℂ × ℂ) ⟶ CommRingCat.of ℂ => φ.hom (1, 0)) hring
    exact one_ne_zero hval
  have over_inl_ne_inr : ∀ {A B : Over S} (a : ComplexPoint A) (b : ComplexPoint B),
      a ≫ (coprod.inl : A ⟶ A ⨿ B) ≠ b ≫ (coprod.inr : B ⟶ A ⨿ B) := by
    intro A B a b h
    let sep : A ⨿ B ⟶ B2 := coprod.desc (toUnit A ≫ e0) (toUnit B ≫ e1)
    have hsep := congrArg (fun q => q ≫ sep) h
    dsimp only [sep] at hsep
    rw [Category.assoc, Category.assoc, coprod.inl_desc, coprod.inr_desc,
      ← Category.assoc, ← Category.assoc,
      toUnit_unique (a ≫ toUnit A) (𝟙 _), toUnit_unique (b ≫ toUnit B) (𝟙 _),
      Category.id_comp, Category.id_comp] at hsep
    exact he01 hsep
  have coprod3_disj_ab : ∀ {A B C : Over S} (a : ComplexPoint A) (b : ComplexPoint B),
      a ≫ (coprod.inl : A ⟶ A ⨿ B) ≫ (coprod.inl : A ⨿ B ⟶ (A ⨿ B) ⨿ C) ≠
      b ≫ (coprod.inr : B ⟶ A ⨿ B) ≫ (coprod.inl : A ⨿ B ⟶ (A ⨿ B) ⨿ C) := by
    intro A B C a b h
    let sep : (A ⨿ B) ⨿ C ⟶ B2 :=
      coprod.desc (coprod.desc (toUnit A ≫ e0) (toUnit B ≫ e1)) (toUnit C ≫ e0)
    have hsep := congrArg (fun q => q ≫ sep) h
    dsimp only [sep] at hsep
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      coprod.inl_desc, coprod.inl_desc, coprod.inr_desc,
      ← Category.assoc, ← Category.assoc,
      toUnit_unique (a ≫ toUnit A) (𝟙 _), toUnit_unique (b ≫ toUnit B) (𝟙 _),
      Category.id_comp, Category.id_comp] at hsep
    exact he01 hsep
  have hdisj_XXt : Disjoint (Set.range fX) (Set.range fXt) := by
    rw [Set.disjoint_left]
    rintro p ⟨x, rfl⟩ ⟨b, hb⟩
    let b' : ComplexPoint Bl[X.over, I] := b
    have hval : x ≫ g.infinityComponent = b' ≫ g.special :=
      (congrArg Subtype.val hb).symm
    have hcop : (x ≫ (coprod.inl : X.over ⟶ X.over ⨿ Bl[X.over, I]) ≫
          (coprod.inl : X.over ⨿ Bl[X.over, I] ⟶ (X.over ⨿ Bl[X.over, I]) ⨿ Z[X.over, I])) ≫
          components =
        (b' ≫ (coprod.inr : Bl[X.over, I] ⟶ X.over ⨿ Bl[X.over, I]) ≫
          (coprod.inl : X.over ⨿ Bl[X.over, I] ⟶ (X.over ⨿ Bl[X.over, I]) ⨿ Z[X.over, I])) ≫
          components := by
      simp only [Category.assoc, hinf_comp, hsp_comp]
      exact hval
    exact coprod3_disj_ab x b' ((cancel_mono components).mp hcop)
  have hdisj_XZ : Disjoint (Set.range fX) (Set.range fZ) := by
    rw [Set.disjoint_left]
    rintro p ⟨x, rfl⟩ ⟨z, hz⟩
    have hval : x ≫ iX = (z ≫ eZ.hom) ≫ g.centerComponent := by
      have hv : x ≫ iX = z ≫ eZ.hom ≫ g.centerComponent := (congrArg Subtype.val hz).symm
      simpa only [Category.assoc] using hv
    have hcop : ((x ≫ (coprod.inl : X.over ⟶ X.over ⨿ Bl[X.over, I])) ≫
          (coprod.inl : X.over ⨿ Bl[X.over, I] ⟶ (X.over ⨿ Bl[X.over, I]) ⨿ Z[X.over, I])) ≫
          components =
        ((z ≫ eZ.hom) ≫
          (coprod.inr : Z[X.over, I] ⟶ (X.over ⨿ Bl[X.over, I]) ⨿ Z[X.over, I])) ≫
          components := by
      simp only [Category.assoc, hinf_comp, hcen_comp]
      exact hval
    exact over_inl_ne_inr (x ≫ coprod.inl) (z ≫ eZ.hom) ((cancel_mono components).mp hcop)
  have hdisj_XtZ : Disjoint (Set.range fXt) (Set.range fZ) := by
    rw [Set.disjoint_left]
    rintro p ⟨b, rfl⟩ ⟨z, hz⟩
    let b' : ComplexPoint Bl[X.over, I] := b
    have hval : b' ≫ g.special = (z ≫ eZ.hom) ≫ g.centerComponent := by
      have hv : b' ≫ g.special = z ≫ eZ.hom ≫ g.centerComponent := (congrArg Subtype.val hz).symm
      simpa only [Category.assoc] using hv
    have hcop : ((b' ≫ (coprod.inr : Bl[X.over, I] ⟶ X.over ⨿ Bl[X.over, I])) ≫
          (coprod.inl : X.over ⨿ Bl[X.over, I] ⟶ (X.over ⨿ Bl[X.over, I]) ⨿ Z[X.over, I])) ≫
          components =
        ((z ≫ eZ.hom) ≫
          (coprod.inr : Z[X.over, I] ⟶ (X.over ⨿ Bl[X.over, I]) ⨿ Z[X.over, I])) ≫
          components := by
      simp only [Category.assoc, hsp_comp, hcen_comp]
      exact hval
    exact over_inl_ne_inr (b' ≫ coprod.inr) (z ≫ eZ.hom)
      ((cancel_mono components).mp hcop)
  -- Compactness, closedness, connectedness, and nonemptiness of the three ranges.
  have : T2Space (ComplexPoint W.over) := IsProjective.complexPoint_t2Space
  have : T2Space Fix := inferInstance
  have : CompactSpace (ComplexPoint X.over) := IsProjective.complexPoint_compactSpace
  have : CompactSpace (ComplexPoint Xt.over) := IsProjective.complexPoint_compactSpace
  have : CompactSpace (ComplexPoint Z.over) := IsProjective.complexPoint_compactSpace
  have : ConnectedSpace (ComplexPoint X.over) := complexPoint_connectedSpace X.over
  have : ConnectedSpace (ComplexPoint Xt.over) := complexPoint_connectedSpace Xt.over
  have : ConnectedSpace (ComplexPoint Z.over) := complexPoint_connectedSpace Z.over
  have hSX_closed : IsClosed (Set.range fX) := (isCompact_range hfX_cont).isClosed
  have hSXt_closed : IsClosed (Set.range fXt) := (isCompact_range hfXt_cont).isClosed
  have hSZ_closed : IsClosed (Set.range fZ) := (isCompact_range hfZ_cont).isClosed
  -- Helper: any clopen, preconnected, nonempty subset of `Fix` is one connected component.
  have component_of_clopen
      (s : Set Fix) (hs_clopen : IsClopen s) (hs_conn : IsPreconnected s)
      (hs_ne : s.Nonempty) :
      ∃ c : ConnectedComponents Fix, ∀ p : Fix, ConnectedComponents.mk p = c ↔ p ∈ s := by
    obtain ⟨p0, hp0⟩ := hs_ne
    refine ⟨ConnectedComponents.mk p0, fun p => ?_⟩
    rw [ConnectedComponents.coe_eq_coe']
    exact ⟨fun hp => hs_clopen.connectedComponent_subset hp0 hp,
      fun hp => hs_conn.subset_connectedComponent hp0 hp⟩
  have hSX_clopen : IsClopen (Set.range fX) := by
    refine ⟨hSX_closed, ?_⟩
    have hcompl : (Set.range fX)ᶜ = Set.range fXt ∪ Set.range fZ := by
      ext p
      constructor
      · intro hp
        have hu : p ∈ Set.range fX ∪ Set.range fXt ∪ Set.range fZ := by
          rw [hcover]; trivial
        rcases hu with (h | h) | h
        · exact False.elim (hp h)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h) hp
        · exact Set.disjoint_left.mp hdisj_XXt hp h
        · exact Set.disjoint_left.mp hdisj_XZ hp h
    rw [← isClosed_compl_iff, hcompl]
    exact hSXt_closed.union hSZ_closed
  have hSXt_clopen : IsClopen (Set.range fXt) := by
    refine ⟨hSXt_closed, ?_⟩
    have hcompl : (Set.range fXt)ᶜ = Set.range fX ∪ Set.range fZ := by
      ext p
      constructor
      · intro hp
        have hu : p ∈ Set.range fX ∪ Set.range fXt ∪ Set.range fZ := by
          rw [hcover]; trivial
        rcases hu with (h | h) | h
        · exact Or.inl h
        · exact False.elim (hp h)
        · exact Or.inr h
      · rintro (h | h) hp
        · exact Set.disjoint_left.mp hdisj_XXt h hp
        · exact Set.disjoint_left.mp hdisj_XtZ hp h
    rw [← isClosed_compl_iff, hcompl]
    exact hSX_closed.union hSZ_closed
  have hSZ_clopen : IsClopen (Set.range fZ) := by
    refine ⟨hSZ_closed, ?_⟩
    have hcompl : (Set.range fZ)ᶜ = Set.range fX ∪ Set.range fXt := by
      ext p
      constructor
      · intro hp
        have hu : p ∈ Set.range fX ∪ Set.range fXt ∪ Set.range fZ := by
          rw [hcover]; trivial
        rcases hu with (h | h) | h
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hp h)
      · rintro (h | h) hp
        · exact Set.disjoint_left.mp hdisj_XZ h hp
        · exact Set.disjoint_left.mp hdisj_XtZ h hp
    rw [← isClosed_compl_iff, hcompl]
    exact hSX_closed.union hSXt_closed
  refine ⟨?_, ?_, ?_⟩
  · refine (isTorusFixedComponent_iff W X iX).mpr ⟨hXcl, hXmod, ?_⟩
    obtain ⟨c, hc⟩ := component_of_clopen (Set.range fX) hSX_clopen
      (isPreconnected_range hfX_cont) (Set.range_nonempty fX)
    refine ⟨c, fun p => (hc p).trans ?_⟩
    exact ⟨fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩, fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩
  · refine (isTorusFixedComponent_iff W Xt iXt).mpr ⟨hXtcl, hXtmod, ?_⟩
    obtain ⟨c, hc⟩ := component_of_clopen (Set.range fXt) hSXt_clopen
      (isPreconnected_range hfXt_cont) (Set.range_nonempty fXt)
    refine ⟨c, fun p => (hc p).trans ?_⟩
    exact ⟨fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩, fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩
  · refine (isTorusFixedComponent_iff W Z iZ).mpr ⟨hZcl, hZmod, ?_⟩
    obtain ⟨c, hc⟩ := component_of_clopen (Set.range fZ) hSZ_clopen
      (isPreconnected_range hfZ_cont) (Set.range_nonempty fZ)
    refine ⟨c, fun p => (hc p).trans ?_⟩
    exact ⟨fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩, fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩

end HodgeAtoms
