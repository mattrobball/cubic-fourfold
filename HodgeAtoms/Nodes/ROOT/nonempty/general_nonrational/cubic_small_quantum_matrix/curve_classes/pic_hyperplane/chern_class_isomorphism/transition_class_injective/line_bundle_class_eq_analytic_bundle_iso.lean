module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.line_bundle_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_helpers
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace

import TauCeti.Algebra.Homology.Ext.Realization
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.local_normal_form.child1
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.fiber_equivalences_from_compatible_frames

open AlgebraicGeometry CategoryTheory Bundle Opposite TopologicalSpace
open scoped Manifold ContDiff

public section

namespace HodgeAtoms

/-- An endpoint-fixing isomorphism between the frame extensions of two holomorphic line bundles
on a complex manifold induces a holomorphic isomorphism of the line bundles: the degree-one
sections recover the torsor of holomorphic frames, so the isomorphism induces an equivariant
isomorphism of frame torsors. -/
@[blueprint "line_bundle_class_eq_analytic_bundle_iso.bundle_iso_of_frame_extensions_iso"]
private theorem bundleIsoOfFrameExtensionsIso
    (Y : Type) [TopologicalSpace Y] (d : ℕ)
    [ChartedSpace (Fin d → ℂ) Y] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
    (E E' : Y → Type)
    [∀ x, AddCommMonoid (E x)] [∀ x, AddCommMonoid (E' x)]
    [∀ x, Module ℂ (E x)] [∀ x, Module ℂ (E' x)]
    [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (E' x)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E')]
    [FiberBundle ℂ E] [FiberBundle ℂ E']
    [VectorBundle ℂ ℂ E] [VectorBundle ℂ ℂ E']
    [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)]
    [ContMDiffVectorBundle ω ℂ E' 𝓘(ℂ, Fin d → ℂ)]
    (F : FrameExtension d Y E) (F' : FrameExtension d Y E')
    (e : F.X ≅ F'.X) (hf : F.f ≫ e.hom = F'.f) (hg : e.hom ≫ F'.g = F.g) :
    ∃ φ : ∀ x : Y, E x ≃L[ℂ] E' x,
      ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
        (fun p : Bundle.TotalSpace ℂ E =>
          Bundle.TotalSpace.mk' ℂ p.1 (φ p.1 p.2)) := by
  classical
  let O := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y
  let UnitsSh := (Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology (TopCat.of Y))).obj O
  let value {U : Opens Y} (u : UnitsSh.obj.obj (op U)) : U → ℂ :=
    fun x => (Additive.toMul u : (O.obj.obj (op U))ˣ).val x
  have value_ne {U : Opens Y} (u : UnitsSh.obj.obj (op U)) (x : U) : value u x ≠ 0 := by
    let v : (O.obj.obj (op U))ˣ := Additive.toMul u
    change v.val x ≠ 0
    have h := congrArg (fun z : O.obj.obj (op U) => z x) v.val_inv
    rw [TauCeti.holomorphicStructureSheaf.mul_apply,
      TauCeti.holomorphicStructureSheaf.one_apply] at h
    intro h0
    rw [h0, zero_mul] at h
    exact zero_ne_one h
  have chartFrame (L : Y → Type) [∀ x, AddCommMonoid (L x)] [∀ x, Module ℂ (L x)]
      [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
      [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)]
      (i : Y) (U : Opens Y) (hU : ∀ x : U, x.1 ∈ (trivializationAt ℂ L i).baseSet)
      (a : U → ℂ) (ha : ∀ x, a x ≠ 0) (ha' : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω a) :
      ∃ s : LocalFrame d Y L U, ∀ x : U,
        (trivializationAt ℂ L i).linearEquivAt ℂ x.1 (hU x) (s.toSection x) = a x := by
    let b := trivializationAt ℂ L i
    let σ (x : U) := (b.linearEquivAt ℂ x.1 (hU x)).symm (a x)
    have hσ (x : U) : b.linearEquivAt ℂ x.1 (hU x) (σ x) = a x :=
      (b.linearEquivAt ℂ x.1 (hU x)).apply_symm_apply (a x)
    refine ⟨⟨σ, LocalFrame.isLocalFrameOn_of_ne_zero_contMDiff (d := d) σ ?_ ?_⟩, hσ⟩
    · intro x
      exact (map_ne_zero_iff _ (b.linearEquivAt ℂ x.1 (hU x)).symm.injective).mpr (ha x)
    · rw [b.contMDiff_iff (fun x : U => b.mem_source.mpr (hU x))]
      exact ⟨contMDiff_subtypeVal, ha'.congr hσ⟩
  let U (i : Y) : Opens Y :=
    ⟨(trivializationAt ℂ E i).baseSet ∩ (trivializationAt ℂ E' i).baseSet,
      (trivializationAt ℂ E i).open_baseSet.inter (trivializationAt ℂ E' i).open_baseSet⟩
  have hi (i : Y) : i ∈ U i :=
    ⟨mem_baseSet_trivializationAt ℂ E i, mem_baseSet_trivializationAt ℂ E' i⟩
  have hcover : IsOpenCover U := IsOpenCover.mk (top_le_iff.mp fun i _ => Opens.mem_iSup.mpr ⟨i, hi i⟩)
  choose s hs using fun i => chartFrame E i (U i) (fun x => x.2.1)
    (fun _ => 1) (fun _ => one_ne_zero) contMDiff_const
  choose t₀ ht₀ using fun i => chartFrame E' i (U i) (fun x => x.2.2)
    (fun _ => 1) (fun _ => one_ne_zero) contMDiff_const
  -- The frame difference has degree zero, so it comes from a holomorphic unit.
  have coeff (i : Y) : ∃ u : UnitsSh.obj.obj (op (U i)),
      e.hom.hom.app (op (U i)) (F.frameSection (U i) (s i)) =
        F'.f.hom.app (op (U i)) u + F'.frameSection (U i) (t₀ i) := by
    let a := e.hom.hom.app (op (U i)) (F.frameSection (U i) (s i))
    let b := F'.frameSection (U i) (t₀ i)
    have hdeg : F'.g.hom.app (op (U i)) (a - b) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact (congrArg (fun k => k.hom.app (op (U i)) (F.frameSection (U i) (s i))) hg).trans
        ((F.degree_one (U i) (s i)).trans (F'.degree_one (U i) (t₀ i)).symm)
    have hex := F'.shortExact.exact.map_of_mono_of_preservesKernel
      (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (U i))) F'.shortExact.mono_f inferInstance
    obtain ⟨u, hu⟩ := (ShortComplex.ab_exact_iff _).mp hex (a - b) hdeg
    exact ⟨u, (sub_eq_iff_eq_add.mp hu.symm)⟩
  choose u hu using coeff
  choose t ht using fun i => chartFrame E' i (U i) (fun x => x.2.2)
    (value (u i)) (value_ne _) (TauCeti.holomorphicStructureSheaf.contMDiff (Additive.toMul (u i)).val)
  have matchFrame (i : Y) : e.hom.hom.app (op (U i)) (F.frameSection (U i) (s i)) =
      F'.frameSection (U i) (t i) := by
    rw [hu]
    apply (F'.scale_frame _ _ _ (u i) ?_).symm
    intro x
    apply ((trivializationAt ℂ E' i).linearEquivAt ℂ x.1 x.2.2).injective
    rw [ht, map_smul, ht₀, smul_eq_mul, mul_one]
  -- On an overlap, restriction and rescaling calculate the difference of the two frames.
  have transition (L : Y → Type) [∀ x, AddCommMonoid (L x)] [∀ x, Module ℂ (L x)]
      [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
      [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)]
      (G : FrameExtension d Y L) (i j : Y) (a : LocalFrame d Y L (U i))
      (b : LocalFrame d Y L (U j)) :
      let W := U i ⊓ U j
      ∃ v : UnitsSh.obj.obj (op W),
        (∀ x : W, b.toSection ⟨x.1, x.2.2⟩ = value v x • a.toSection ⟨x.1, x.2.1⟩) ∧
        G.X.obj.map (homOfLE (show W ≤ U j from inf_le_right)).op (G.frameSection (U j) b) =
          G.f.hom.app (op W) v +
          G.X.obj.map (homOfLE (show W ≤ U i from inf_le_left)).op (G.frameSection (U i) a) := by
    intro W
    let res {V : Opens Y} (h : W ≤ V) (r : LocalFrame d Y L V) : LocalFrame d Y L W :=
      ⟨fun x => r.toSection ⟨x.1, h x.2⟩, by
        let _ : ∀ x, AddCommGroup (L x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
        exact (r.isLocalFrameOn.mono h).congr fun _ x hx => by
          simp only [show x ∈ W from hx, show x ∈ V from h hx, ↓reduceDIte]⟩
    let aW := res (show W ≤ U i from inf_le_left) a
    let bW := res (show W ≤ U j from inf_le_right) b
    obtain ⟨v, hv, _⟩ := localFrame_ratio_exists d Y L (U i) a W inf_le_left bW
    refine ⟨v, hv, ?_⟩
    rw [G.restrict_frame _ _ inf_le_right b bW (fun _ => rfl),
      G.restrict_frame _ _ inf_le_left a aW (fun _ => rfl)]
    exact G.scale_frame W aW bW v hv
  have shared (i j : Y) : ∃ v : UnitsSh.obj.obj (op (U i ⊓ U j)),
      ∀ x : (U i ⊓ U j : Opens Y),
        (s j).toSection ⟨x.1, x.2.2⟩ = value v x • (s i).toSection ⟨x.1, x.2.1⟩ ∧
        (t j).toSection ⟨x.1, x.2.2⟩ = value v x • (t i).toSection ⟨x.1, x.2.1⟩ := by
    let W := U i ⊓ U j
    obtain ⟨v, hv, hsChange⟩ := transition E F i j (s i) (s j)
    obtain ⟨w, hw, htChange⟩ := transition E' F' i j (t i) (t j)
    have hres (k : Y) (h : W ≤ U k) :
        e.hom.hom.app (op W) (F.X.obj.map (homOfLE h).op (F.frameSection (U k) (s k))) =
        F'.X.obj.map (homOfLE h).op (F'.frameSection (U k) (t k)) := by
      rw [NatTrans.naturality_apply, matchFrame]
    have hone : e.hom.hom.app (op W) (F.f.hom.app (op W) v) = F'.f.hom.app (op W) v :=
      congrArg (fun k => k.hom.app (op W) v) hf
    have htrans := congrArg (e.hom.hom.app (op W)) hsChange
    rw [map_add, hres j inf_le_right, hres i inf_le_left, hone, htChange] at htrans
    let G := sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat ⋙
      (evaluation _ _).obj (op W)
    let _ : Mono F'.f := F'.shortExact.mono_f
    have hmono : Function.Injective (F'.f.hom.app (op W)) :=
      (AddCommGrpCat.mono_iff_injective (G.map F'.f)).mp (inferInstance : Mono (G.map F'.f))
    have hwv : w = v := hmono (add_right_cancel htrans)
    exact ⟨v, fun x => ⟨hv x, hwv ▸ hw x⟩⟩
  choose c hc using shared
  let identity : C^ω⟮𝓘(ℂ, Fin d → ℂ), Y; 𝓘(ℂ, Fin d → ℂ), Y⟯ := ContMDiffMap.id
  obtain ⟨φ, hφ⟩ := fiber_equivalences_from_compatible_frames identity E E' U U hcover
    (fun _ x => x.2) s t (fun i j => value (c i j)) hc
  let ψ (y : Y) : E y ≃L[ℂ] E' y := φ y
  have hψ (i : Y) (x : U i) : ψ x.1 ((s i).toSection x) = (t i).toSection x := hφ i x
  refine ⟨ψ, fun p => ?_⟩
  -- In the charts centred at p, the fibre map is multiplication by the local coefficient.
  let i := p.1
  let a : Y → ℂ := fun x => if hx : x ∈ U i then value (u i) ⟨x, hx⟩ else 0
  have ha : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω a (⟨i, hi i⟩ : U i).1 := by
    rw [← contMDiffAt_subtype_iff]
    have huHol : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (value (u i)) :=
      TauCeti.holomorphicStructureSheaf.contMDiff (Additive.toMul (u i)).val
    apply (huHol ⟨i, hi i⟩).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun x => dif_pos x.2
  have hcoord := (Bundle.contMDiffAt_totalSpace_iff.mp
    (contMDiffAt_id : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ))
      (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω id p)).2
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨Bundle.contMDiffAt_proj E, ?_⟩
  apply (hcoord.mul (ha.comp p (Bundle.contMDiffAt_proj E))).congr_of_eventuallyEq
  have hneigh : {q : TotalSpace ℂ E | q.1 ∈ U i} ∈ nhds p :=
    (FiberBundle.continuous_proj (F := ℂ) (E := E)).continuousAt.preimage_mem_nhds
      ((U i).isOpen.mem_nhds (hi i))
  filter_upwards [hneigh] with q hq
  let x : U i := ⟨q.1, hq⟩
  let l := (trivializationAt ℂ E i).linearEquivAt ℂ q.1 x.2.1
  let l' := (trivializationAt ℂ E' i).linearEquivAt ℂ q.1 x.2.2
  have hv : q.2 = l q.2 • (s i).toSection x := by
    apply l.injective
    rw [map_smul, show l ((s i).toSection x) = 1 from hs i x, smul_eq_mul, mul_one]
  change l' (ψ q.1 q.2) = l q.2 * a q.1
  calc
    l' (ψ q.1 q.2) = l' (ψ q.1 (l q.2 • (s i).toSection x)) :=
      congrArg (fun z : E q.1 => l' (ψ q.1 z)) hv
    _ = l q.2 * value (u i) x := by
      rw [map_smul, hψ i x, map_smul, show l' ((t i).toSection x) = value (u i) x from ht i x,
        smul_eq_mul]
    _ = _ := by simp [a, x, hq]

/-- On a smooth projective complex scheme, algebraic invertible sheaves whose frame-extension
(Yoneda) classes agree have holomorphically isomorphic analytified line bundles: the isomorphism
of the graded frame sheaves attached to the two analytifications induces, through the local
normal form of the frame sheaf, a holomorphic isomorphism of the underlying holomorphic line
bundles. -/
@[blueprint "line_bundle_class_eq_analytic_bundle_iso"]
theorem lineBundleClass_eq_analyticBundleIso
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [IsProjective Y.hom] [SmoothOfRelativeDimension d Y.hom]
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    letI : (generalAnalyticLineBundle Y L).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Y L).1 d
    letI : (generalAnalyticLineBundle Y M).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Y M).1 d
    lineBundleClass d (ComplexPoint Y) (generalAnalyticLineBundle Y L).Fiber =
      lineBundleClass d (ComplexPoint Y) (generalAnalyticLineBundle Y M).Fiber →
    ∃ φ : ∀ x : ComplexPoint Y,
        (generalAnalyticLineBundle Y L).Fiber x ≃L[ℂ] (generalAnalyticLineBundle Y M).Fiber x,
      ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
        (fun p : Bundle.TotalSpace ℂ (generalAnalyticLineBundle Y L).Fiber =>
          Bundle.TotalSpace.mk' ℂ p.1 (φ p.1 p.2)) := by
  intro hClass
  letI : (generalAnalyticLineBundle Y L).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Y L).1 d
  letI : (generalAnalyticLineBundle Y M).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Y M).1 d
  let F := Classical.choice (frameExtension_class_well_defined d (ComplexPoint Y)
    (generalAnalyticLineBundle Y L).Fiber).1
  let F' := Classical.choice (frameExtension_class_well_defined d (ComplexPoint Y)
    (generalAnalyticLineBundle Y M).Fiber).1
  have hExt : F.shortExact.extClass = F'.shortExact.extClass := by
    rw [← lineBundleClass_eq_extClass d (ComplexPoint Y) _ F,
        ← lineBundleClass_eq_extClass d (ComplexPoint Y) _ F']
    exact hClass
  obtain ⟨e, he₁, he₃⟩ :=
    (F.shortExact.exists_iso_iff_extClass_comp_eq F'.shortExact (Iso.refl _) (Iso.refl _)).mpr
      (by simpa using hExt)
  refine bundleIsoOfFrameExtensionsIso (Y := ComplexPoint Y) (d := d)
    (E := (generalAnalyticLineBundle Y L).Fiber)
    (E' := (generalAnalyticLineBundle Y M).Fiber) F F' (ShortComplex.π₂.mapIso e) ?_ ?_
  · simpa [he₁] using e.hom.comm₁₂.symm
  · simpa [he₃] using e.hom.comm₂₃

end HodgeAtoms
