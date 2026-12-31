module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points
public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.master_infinity_restriction_kernel.submanifold_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.master_infinity_restriction_kernel.slice_homotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.master_infinity_restriction_kernel.blowup_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.master_infinity_restriction_kernel.chern_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.master_infinity_restriction_kernel.line_degree
import HodgeAtoms.Nodes.Concepts.AnalyticProductCompatibility.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_analytic_point_homeomorph.projective_space_complex_points_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.smooth_integral_complex_points_connected
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "pull₂(" f ")" =>
  TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
    (TopCat.ofHom (Point.continuousMap f)) 2
local notation "pullC(" f ")" =>
  TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
    (TopCat.ofHom f) 2

/-- Only the two divisor directions remain after restriction to the infinity component. -/
@[blueprint "master_infinity_restriction_kernel"]
theorem masterInfinityRestrictionKernel
    (X : Over Base) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hInf : (scalingActionEndpoint (B := Base) 1).left.ker.IsEffectiveCartier)
    (x : (TopCat.of (ComplexPoint (masterBlowup X I))).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2)
    (hx : pull₂(g.infinityComponent) x = 0) :
    let B := Over.mk ((masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom)
    let L := hInf.toInvertibleSheaf
    let J := g.deformationCartier.toInvertibleSheaf
    let F := topologicalLineBundleOnPoints Pline L.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)
    let E := topologicalLineBundleOnPoints B J.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible J.obj)
    ∃ m n : ℤ, x =
      m • pull₂(masterBlowupBlowdown X I ≫ snd X Pline)
        (integralLineFirstChernClass (ComplexPoint Pline) ℂ F.Fiber (Module.finrank_self ℂ)) +
      n • pull₂((masterBlowupIso X I).hom)
        (integralLineFirstChernClass (ComplexPoint B) ℂ E.Fiber (Module.finrank_self ℂ)) := by
  intro Bl L J F E
  suffices h : ∃ m n : ℤ, x =
      m • pull₂(masterBlowupBlowdown X I ≫ snd X Pline)
        (integralLineFirstChernClass (ComplexPoint Pline) ℂ
          (generalAnalyticLineBundle Pline L).Fiber (Module.finrank_self ℂ)) +
      n • pull₂((masterBlowupIso X I).hom)
        (integralLineFirstChernClass (ComplexPoint Bl) ℂ
          (generalAnalyticLineBundle Bl J).Fiber (Module.finrank_self ℂ)) by
    rw [generalAnalyticLineBundle_eq, generalAnalyticLineBundle_eq] at h
    exact h
  set cL := integralLineFirstChernClass (ComplexPoint Pline) ℂ
    (generalAnalyticLineBundle Pline L).Fiber (Module.finrank_self ℂ) with hcL
  set cJ := integralLineFirstChernClass (ComplexPoint Bl) ℂ
    (generalAnalyticLineBundle Bl J).Fiber (Module.finrank_self ℂ) with hcJ
  -- the geometry
  obtain ⟨n, d, hd, hX, hM, hC, hB, hE, hMint, hMproj, hEconn⟩ :=
    masterBlowupCentre_geometry X I r hr hcodim
  let C := masterBlowupCentre X I
  let M : Over Base := X ⊗ Pline
  let e := masterBlowupIso X I
  let q : Bl ⟶ M := Over.homMk C.blowUpπ rfl
  let j : Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ M.hom) ⟶ Bl :=
    Over.homMk C.exceptionalDivisor.subschemeι rfl
  let i : Over.mk (C.subschemeι ≫ M.hom) ⟶ M := Over.homMk C.subschemeι rfl
  have : SmoothOfRelativeDimension n X.hom := hX
  have : SmoothOfRelativeDimension (n + 1) M.hom := hM
  have : SmoothOfRelativeDimension d (Over.mk (C.subschemeι ≫ M.hom)).hom := hC
  have : SmoothOfRelativeDimension (n + 1) Bl.hom := hB
  have : SmoothOfRelativeDimension n
      (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ M.hom)).hom := hE
  have : IsClosedImmersion j.left := by
    change IsClosedImmersion C.exceptionalDivisor.subschemeι
    infer_instance
  have : IsClosedImmersion i.left := by
    change IsClosedImmersion C.subschemeι
    infer_instance
  have : IsProjective Bl.hom := (masterBlowup_exists_ample X I).1
  have : IsProper Bl.hom := IsProjective.isProper
  have : Smooth Bl.hom := SmoothOfRelativeDimension.smooth (n + 1) _
  have : IsProjective M.hom := hMproj
  have : IsProper M.hom := IsProjective.isProper
  have : Smooth M.hom := SmoothOfRelativeDimension.smooth (n + 1) _
  have : IsIntegral M.left := hMint
  have : IsProper X.hom := IsProjective.isProper
  have : SmoothOfRelativeDimension 1 (Pline).hom := by
    simpa using projective_space_smooth_relative_dimension 1
  have : Smooth (Pline).hom := SmoothOfRelativeDimension.smooth 1 _
  have : IsProjective (Pline).hom := ⟨⟨{
    ambientDimension := 1
    immersion := 𝟙 (Pline).left
    immersion_toBase := Category.id_comp _ }⟩⟩
  have : IsProper (Pline).hom := IsProjective.isProper
  have : SecondCountableTopology (ComplexPoint M) :=
    generalAnalyticLineBundle_finite_type_second_countable M
  have : SecondCountableTopology (ComplexPoint Bl) :=
    generalAnalyticLineBundle_finite_type_second_countable Bl
  -- functoriality
  have hcomp : ∀ {S T U : Type} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
      (f : C(S, T)) (g : C(T, U)) (w), pullC(g.comp f) w = pullC(f) (pullC(g) w) := by
    intro S T U _ _ _ f g w
    rw [TopCat.ofHom_comp]
    exact TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℤ ℤ) (k := ℤ)
      (M := ModuleCat.of ℤ ℤ) _ _ 2 w
  have hpt : ∀ {A₁ A₂ A₃ : Over Base} (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃) (w),
      pull₂(f ≫ g) w = pull₂(f) (pull₂(g) w) := by
    intro A₁ A₂ A₃ f g' w
    have h : Point.continuousMap (f ≫ g') =
        (Point.continuousMap g').comp (Point.continuousMap f) := by
      ext z : 1
      exact (Category.assoc z f g').symm
    rw [h]
    exact hcomp _ _ w
  have hid : ∀ {A : Over Base} (w), pull₂(𝟙 A) w = w := by
    intro A w
    have h : TopCat.ofHom (Point.continuousMap (𝟙 A)) = 𝟙 (TopCat.of (ComplexPoint A)) := by
      ext z : 1
      exact Category.comp_id z
    rw [h, TopCat.singularCohomologyMap_id]
    rfl
  obtain ⟨x', hx'⟩ : ∃ w, w = pull₂(e.inv) x := ⟨_, rfl⟩
  have hxx' : x = pull₂(e.hom) x' := by
    rw [hx', ← hpt, e.hom_inv_id, hid]
  -- degrees on projective lines
  let : (Pline).left.Over Base := ⟨(Pline).hom⟩
  obtain ⟨ψ, hψ⟩ := projectiveLine_chern_pairing
  obtain ⟨fline, hline⟩ := exists_exceptionalLine_eulerDegree_one X I r hr hcodim g
  -- purity away from the centre
  obtain ⟨h, hh⟩ := blowUp_complexPoint_compl_homeomorph M C
  let valE : C(↥(Set.range (Point.map j))ᶜ, ComplexPoint Bl) :=
    ⟨Subtype.val, continuous_subtypeVal⟩
  let valZ : C(↥(Set.range (Point.map i))ᶜ, ComplexPoint M) :=
    ⟨Subtype.val, continuous_subtypeVal⟩
  let hm : C(↥(Set.range (Point.map j))ᶜ, ↥(Set.range (Point.map i))ᶜ) := ⟨h, h.continuous⟩
  let hmi : C(↥(Set.range (Point.map i))ᶜ, ↥(Set.range (Point.map j))ᶜ) :=
    ⟨h.symm, h.symm.continuous⟩
  obtain ⟨y, hy⟩ := holomorphicEmbedding_restrict_compl_surjective (Point.map i)
    (closedImmersion_complexPoint_isSmoothEmbedding i (n + 1) d)
    (ComplexPoint.isClosed_range_map_of_closedImmersion i) hd (pullC(valE.comp hmi) x')
  have ha : pullC(valE) (x' - pull₂(q) y) = 0 := by
    have h1 : (Point.continuousMap q).comp valE = valZ.comp hm := by
      ext b : 1
      exact (hh b).symm
    have h2 : (valE.comp hmi).comp hm = valE := by
      ext b : 1
      exact congrArg Subtype.val (h.symm_apply_apply b)
    have h3 : pullC(valE) (pull₂(q) y) = pullC(valE) x' := by
      refine (hcomp _ _ y).symm.trans ?_
      rw [h1, hcomp, hy, ← hcomp, h2]
    rw [map_sub, sub_eq_zero]
    exact h3.symm
  -- the exceptional divisor
  have hcv : pullC(valE) cJ = 0 := by
    refine analyticChern_restrict_compl_divisor (Y := Bl) C.exceptionalDivisor
      g.deformationCartier _ fun z hz => ?_
    rw [ComplexPoint.range_map_of_closedImmersion j] at hz
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact hz
  have : ConnectedSpace
      (ComplexPoint (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ M.hom))) := hEconn
  have hunit : IsUnit (ψ (pull₂(fline) cJ)) := by
    have h1 : ψ (pull₂(fline) cJ) =
        -((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback fline.left).obj J).eulerDegree ℂ :=
      hψ Bl fline J
    rw [h1, hline]
    exact isUnit_one.neg
  obtain ⟨k, hk⟩ := holomorphicEmbedding_exists_eq_zsmul_of_restrict_compl (Point.map j)
    (closedImmersion_complexPoint_isSmoothEmbedding j (n + 1) n)
    (ComplexPoint.isClosed_range_map_of_closedImmersion j) (x' - pull₂(q) y) cJ ha hcv
    (ψ.comp (pull₂(fline)).hom.toAddMonoidHom) hunit
  -- restriction to the component at infinity
  let zinf : ComplexPoint Pline := scalingActionEndpoint (B := Base) 1
  let slice : X ⟶ M := lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (B := Base) 1)
  let sinf : X ⟶ Bl := g.infinityComponent ≫ e.hom
  have hsq : sinf ≫ q = slice := by
    rw [Category.assoc, masterBlowupIso_hom_comp_blowdown]
    exact g.infinity_over
  have hslice_snd (z : ComplexPoint X) : Point.map (snd X Pline) (Point.map slice z) = zinf := by
    change (z ≫ slice) ≫ snd X Pline = scalingActionEndpoint (B := Base) 1
    rw [Category.assoc, lift_snd, ← Category.assoc, toUnit_unique (z ≫ toUnit X) (𝟙 _),
      Category.id_comp]
  have hends : (scalingActionEndpoint (B := Base) 0).left ≠
      (scalingActionEndpoint (B := Base) 1).left := by
    intro heq
    have h0 := scalingActionEndpoint_preimage_basicOpen (B := Base) 0 0
    have h1 := scalingActionEndpoint_preimage_basicOpen (B := Base) 1 0
    rw [← heq, h0, ite_eq_left rfl, ite_eq_right zero_ne_one, Scheme.basicOpen_of_isUnit _ isUnit_one,
      Scheme.basicOpen_zero] at h1
    exact Set.univ_nonempty.ne_empty (congrArg (fun U : (Base).Opens => (U : Set Base)) h1)
  have hcentre (w : ComplexPoint M) (hw : Point.map (snd X Pline) w = zinf) :
      w.underlying ∉ (C.support : Set M.left) := by
    intro hmem
    have hr : w ∈ Set.range (Point.map i) := by
      rw [ComplexPoint.range_map_of_closedImmersion i]
      change w.underlying ∈ Set.range C.subschemeι
      rw [Scheme.IdealSheafData.range_subschemeι]
      exact hmem
    obtain ⟨v, rfl⟩ := hr
    apply hends
    let a := masterBlowupCentreSubschemeIso X I
    have h2 : C.subschemeι ≫ (snd X Pline).left =
        a.inv ≫ I.subschemeι ≫ X.hom ≫ (scalingActionEndpoint (B := Base) 0).left := by
      rw [← masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd X I, a.inv_hom_id_assoc]
    have h3 : a.inv ≫ I.subschemeι ≫ X.hom = C.subschemeι ≫ M.hom := by
      rw [← a.cancel_iso_hom_left, a.hom_inv_id_assoc,
        ← Over.w (fst X Pline), ← Category.assoc C.subschemeι,
        ← Category.assoc a.hom, masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst]
    have h4 : v.left ≫ C.subschemeι ≫ M.hom = 𝟙 Base := Over.w v
    have h5 : v.left ≫ C.subschemeι ≫ (snd X Pline).left =
        (scalingActionEndpoint (B := Base) 1).left := congrArg CommaMorphism.left hw
    rw [h2, reassoc_of% h3, reassoc_of% h4] at h5
    exact h5
  have havoid (z : ComplexPoint X) : Point.map sinf z ∈ (Set.range (Point.map j))ᶜ := by
    intro hmem
    rw [ComplexPoint.range_map_of_closedImmersion j] at hmem
    change (Point.map sinf z).underlying ∈ Set.range C.exceptionalDivisor.subschemeι at hmem
    rw [Scheme.IdealSheafData.range_subschemeι] at hmem
    change (Point.map sinf z).underlying ∈ ((C.comap C.blowUpπ).support : Set C.blowUp) at hmem
    rw [Scheme.IdealSheafData.support_comap] at hmem
    have h6 : Point.map q (Point.map sinf z) = Point.map slice z := by
      change (z ≫ sinf) ≫ q = z ≫ slice
      rw [Category.assoc, hsq]
    refine hcentre (Point.map slice z) (hslice_snd z) ?_
    rw [← h6]
    exact hmem
  let s' : C(ComplexPoint X, ↥(Set.range (Point.map j))ᶜ) :=
    ⟨fun z => ⟨Point.map sinf z, havoid z⟩, (Point.continuous_map sinf).subtype_mk _⟩
  have hs' : Point.continuousMap sinf = valE.comp s' := by
    ext z : 1
    rfl
  have hinf : pull₂(sinf) x' = 0 := by
    have h7 : sinf ≫ e.inv = g.infinityComponent := by
      rw [Category.assoc, e.hom_inv_id, Category.comp_id]
    rw [hx', ← hpt, h7]
    exact hx
  have hcs : pull₂(sinf) cJ = 0 := by
    rw [hs', hcomp, hcv, map_zero]
  have hy0 : pull₂(slice) y = 0 := by
    have h8 := congrArg (pull₂(sinf)) hk
    rw [map_sub, map_zsmul, hinf, hcs] at h8
    have h9 := neg_eq_zero.mp ((zero_sub _).symm.trans (h8.trans (zsmul_zero k)))
    rw [← hpt, hsq] at h9
    exact h9
  -- the slice at infinity
  obtain ⟨κ⟩ := projectiveSpaceComplexPointsHomeomorph 1
  let hP : ComplexPoint Pline ≃ₜ OnePoint ℂ :=
    κ.trans ((TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 1).trans
      (OnePoint.diffeomorphProjectivization ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)).toHomeomorph.symm)
  let eM : ComplexPoint M ≃ₜ ComplexPoint X × OnePoint ℂ :=
    (analyticProductCompatibility X Pline).trans ((Homeomorph.refl _).prodCongr hP)
  have heM (w : ComplexPoint M) :
      eM w = (Point.map (fst X Pline) w, hP (Point.map (snd X Pline) w)) := by
    have h9 := analyticProductCompatibility_apply X Pline w
    exact congrArg (fun u => (u.1, hP u.2)) h9
  have hslice_fst (z : ComplexPoint X) : Point.map (fst X Pline) (Point.map slice z) = z := by
    change (z ≫ slice) ≫ fst X Pline = z
    rw [Category.assoc, lift_fst, Category.comp_id]
  have hy1 := singularCohomology_restrict_compl_slice_eq_zero eM (hP zinf)
    (Point.continuousMap slice) (fun z => by
      change eM (Point.map slice z) = (z, hP zinf)
      rw [heM, hslice_fst, hslice_snd]) y hy0
  have : IsClosedImmersion slice.left := by
    have h10 : slice.left ≫ (fst X Pline).left = 𝟙 X.left :=
      congrArg CommaMorphism.left (lift_fst (𝟙 X) (toUnit X ≫ scalingActionEndpoint (B := Base) 1))
    have : IsSeparated (fst X Pline).left := by
      change IsSeparated (Limits.pullback.fst X.hom (Pline).hom)
      infer_instance
    exact Scheme.Hom.isClosedImmersion_of_comp_eq_id slice.left h10
  have hXc := smoothIntegralComplexPointsConnected X
  have : ConnectedSpace (ComplexPoint X) := hXc.2
  obtain ⟨x₀⟩ : Nonempty (ComplexPoint X) := hXc.1
  let cP := pull₂(snd X Pline) cL
  have hcvX : pullC((⟨Subtype.val, continuous_subtypeVal⟩ :
      C(↥(Set.range (Point.map slice))ᶜ, ComplexPoint M))) cP = 0 := by
    let Iinf := (scalingActionEndpoint (B := Base) 1).left.ker
    let S : Set (ComplexPoint Pline) := {p | p.underlying ∉ (Iinf.support : Set (Pline).left)}
    have : IsClosedImmersion (scalingActionEndpoint (B := Base) 1).left :=
      Scheme.Hom.isClosedImmersion_of_comp_eq_id _
        (Over.w (scalingActionEndpoint (B := Base) 1))
    have hmem (w : ↥(Set.range (Point.map slice))ᶜ) :
        Point.map (snd X Pline) w.1 ∈ S := by
      intro hsupp
      apply w.2
      have h11 : Point.map (snd X Pline) w.1 ∈
          Set.range (Point.map (scalingActionEndpoint (B := Base) 1)) := by
        rw [ComplexPoint.range_map_of_closedImmersion]
        change (Point.map (snd X Pline) w.1).underlying ∈
          Set.range (scalingActionEndpoint (B := Base) 1).left
        rw [Scheme.Hom.support_ker,
          (scalingActionEndpoint (B := Base) 1).left.isClosedEmbedding.isClosed_range.closure_eq]
          at hsupp
        exact hsupp
      obtain ⟨v, hv⟩ := h11
      have h12 : Point.map (snd X Pline) w.1 = zinf := by
        rw [← hv]
        change v ≫ scalingActionEndpoint (B := Base) 1 = scalingActionEndpoint (B := Base) 1
        rw [toUnit_unique v (𝟙 _), Category.id_comp]
      refine ⟨Point.map (fst X Pline) w.1, eM.injective ?_⟩
      rw [heM, heM, hslice_fst, hslice_snd, h12]
    let t : C(↥(Set.range (Point.map slice))ᶜ, ↥S) :=
      ⟨fun w => ⟨Point.map (snd X Pline) w.1, hmem w⟩,
        ((Point.continuous_map (snd X Pline)).comp continuous_subtypeVal).subtype_mk _⟩
    have h13 : (Point.continuousMap (snd X Pline)).comp
        (⟨Subtype.val, continuous_subtypeVal⟩ :
          C(↥(Set.range (Point.map slice))ᶜ, ComplexPoint M)) =
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥S, ComplexPoint Pline)).comp t := by
      ext w : 1
      rfl
    have h14 := analyticChern_restrict_compl_divisor (Y := Pline) Iinf hInf S fun _ hz => hz
    refine (hcomp _ _ cL).symm.trans ?_
    rw [h13, hcomp]
    exact (congrArg _ h14).trans (map_zero _)
  let slice₀ : (Pline : Over Base) ⟶ M := lift (toUnit _ ≫ x₀) (𝟙 _)
  have hunit' : IsUnit (ψ (pull₂(slice₀) cP)) := by
    have h15 : pull₂(slice₀) cP = pull₂(𝟙 (Pline : Over Base)) cL := by
      rw [← hpt, lift_snd]
    have h16 : ψ (pull₂(𝟙 (Pline : Over Base)) cL) =
        -((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (𝟙 (Pline).left)).obj
          L).eulerDegree ℂ :=
      hψ Pline (𝟙 _) L
    rw [h15, h16, endpointIdeal_eulerDegree hInf]
    exact isUnit_one.neg.neg
  obtain ⟨m, hmy⟩ := holomorphicEmbedding_exists_eq_zsmul_of_restrict_compl (Point.map slice)
    (closedImmersion_complexPoint_isSmoothEmbedding slice (n + 1) n)
    (ComplexPoint.isClosed_range_map_of_closedImmersion slice) y cP hy1 hcvX
    (ψ.comp (pull₂(slice₀)).hom.toAddMonoidHom) hunit'
  -- assembly
  refine ⟨m, k, ?_⟩
  have h17 : x' = pull₂(q) y + k • cJ := by
    rw [← hk, add_sub_cancel]
  have h18 : pull₂(masterBlowupBlowdown X I ≫ snd X Pline) cL = pull₂(e.hom) (pull₂(q) cP) := by
    rw [← masterBlowupIso_hom_comp_blowdown X I, Category.assoc, hpt, hpt]
  rw [hxx', h17, hmy, map_add, map_zsmul, map_zsmul, map_zsmul, h18]

end HodgeAtoms
