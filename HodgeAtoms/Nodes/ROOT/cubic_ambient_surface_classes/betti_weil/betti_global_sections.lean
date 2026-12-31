module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_kunneth_global
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.GlobalSectionsAxiom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import StacksFrontier.AlgebraicGeometry.ProperGeomConnected.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.ConnectedIrreducible
import StacksFrontier.AlgebraicGeometry.Picard.CurveLineBundles.RiemannRoch
import StacksFrontier.AlgebraicGeometry.Picard.TorsionSmoothProjectiveCurve.PicardFunctorPoints
import StacksFrontier.AlgebraicGeometry.Smooth.CechTorsorAssembly

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DirectSum Opposite
open scoped MonoidalCategory
open Stacks.WeilCohomology Stacks.WeilCohomology.SmoothProjectiveScheme

namespace HodgeAtoms.BettiWeil

/-- A smooth projective integral complex variety has path-connected complex points. -/
theorem pathConnectedSpace_complexPoint_of_isIntegral
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] :
    PathConnectedSpace (ComplexPoint Y) := by
  have : ConnectedSpace (ComplexPoint Y) := complexPoint_connectedSpace Y
  obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension (f := Y.hom)
  have : SmoothOfRelativeDimension d Y.hom := hd
  have hC : IsManifold (modelWithCornersSelf ℂ (Fin d → ℂ)) ⊤ (ComplexPoint Y) :=
    ComplexPoint.isManifold_omega Y d
  have : LocallyPathConnectedSpace (ComplexPoint Y) := by
    rw [locallyPathConnectedSpace_iff_isOpen_pathComponentIn]
    intro x U hU
    rw [isOpen_iff_mem_nhds]
    intro y hy
    let φ := chartAt (Fin d → ℂ) y
    have hyφ : y ∈ φ.source := mem_chart_source _ y
    have hball : ∃ r > 0, Metric.ball (φ y) r ⊆ φ '' (φ.source ∩ U) := by
      have hopen : IsOpen (φ '' (φ.source ∩ U)) :=
        φ.isOpen_image_of_subset_source (φ.open_source.inter hU) Set.inter_subset_left
      exact Metric.isOpen_iff.mp hopen (φ y) ⟨y, ⟨hyφ, pathComponentIn_subset hy⟩, rfl⟩
    obtain ⟨r, hr, hsub⟩ := hball
    have hpre : φ.source ∩ φ ⁻¹' Metric.ball (φ y) r ∈ nhds y :=
      Filter.inter_mem (φ.open_source.mem_nhds hyφ)
        ((φ.continuousAt hyφ).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
    refine Filter.mem_of_superset hpre fun z hz => ?_
    have hconv : JoinedIn (Metric.ball (φ y) r) (φ y) (φ z) :=
      (convex_ball (φ y) r).isPathConnected (Metric.nonempty_ball.2 hr) |>.joinedIn
        (φ y) (Metric.mem_ball_self hr) (φ z) hz.2
    have hjoined : JoinedIn (φ.source ∩ U) y z := by
      have htgt : Metric.ball (φ y) r ⊆ φ.target := hsub.trans (by
        rintro _ ⟨w, hw, rfl⟩; exact φ.map_source hw.1)
      have hmap := hconv.map (f := φ.symm) (φ.continuousOn_symm.mono htgt)
      have hmem : ∀ w ∈ Metric.ball (φ y) r, φ.symm w ∈ φ.source ∩ U := fun w hw => by
        obtain ⟨u, hu, huw⟩ := hsub hw
        rw [← huw, φ.left_inv hu.1]
        exact hu
      have hjoined' : JoinedIn (φ.symm '' Metric.ball (φ y) r) (φ.symm (φ y)) (φ.symm (φ z)) :=
        hmap
      rw [φ.left_inv hyφ, φ.left_inv hz.1] at hjoined'
      exact hjoined'.mono (Set.image_subset_iff.2 hmem)
    exact hy.trans (hjoined.mono Set.inter_subset_right)
  have hopen_pc : ∀ z : ComplexPoint Y, IsOpen (pathComponent z) := fun z => by
    rw [← pathComponentIn_univ]
    exact isOpen_univ.pathComponentIn z
  obtain ⟨x₀⟩ := ‹ConnectedSpace (ComplexPoint Y)›.toNonempty
  have hclopen : IsClopen (pathComponent x₀) := by
    refine ⟨?_, hopen_pc x₀⟩
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    refine Filter.mem_of_superset ((hopen_pc z).mem_nhds (mem_pathComponent_self z)) fun w hw => ?_
    intro hwx₀
    exact hz (hwx₀.trans hw.symm)
  have huniv : pathComponent x₀ = Set.univ :=
    hclopen.eq_univ ⟨x₀, mem_pathComponent_self x₀⟩
  exact ⟨⟨x₀⟩, fun x y => by
    have hx : x ∈ pathComponent x₀ := huniv.symm ▸ Set.mem_univ x
    have hy : y ∈ pathComponent x₀ := huniv.symm ▸ Set.mem_univ y
    exact hx.symm.trans hy⟩

/-- Degree-zero pullback bijectivity lifts to `bettiGrade _ 0`. -/
private theorem bijective_bettiGrade_zero_pullback
    {X T : (SmoothProjectiveScheme ℂ).FullSubcategory} (g : X ⟶ T)
    (hg : Function.Bijective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℚ))
      (k := ℚ) (M := 𝟙_ (ModuleCat.{0} ℚ)) (bettiMap g) 0).hom) :
    Function.Bijective fun a : bettiGrade T 0 =>
      (⟨bettiPull g a.val, bettiPull_grade g 0 a.val a.property⟩ : bettiGrade X 0) := by
  have hmem0 : ∀ {Z : (SmoothProjectiveScheme ℂ).FullSubcategory} {a : bettiCohomology Z},
      a ∈ bettiGrade Z 0 → DirectSum.of (bettiNatPiece Z) 0 (a 0) = a := by
    intro Z a ha
    have hdec_nat : ∀ (b : bettiCohomology Z) (n : ℕ),
        ((DirectSum.decompose (bettiGrade Z) b (n : ℤ) : bettiGrade Z (n : ℤ)) : bettiCohomology Z) =
          DirectSum.of (bettiNatPiece Z) n (b n) := by
      intro b n
      induction b using DirectSum.induction_on with
      | zero => simp
      | of m v =>
        rw [DirectSum.decompose_of_mem (bettiGrade Z) (of_mem_bettiGrade Z m v)]
        by_cases hmn : m = n
        · subst hmn
          simp [DirectSum.of_eq_same]
        · have hmnZ : (m : ℤ) ≠ (n : ℤ) := by exact_mod_cast hmn
          rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmnZ), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn),
            ZeroMemClass.coe_zero, map_zero]
      | add b₁ b₂ hb₁ hb₂ =>
        change ((DirectSum.decomposeAddEquiv (bettiGrade Z) (b₁ + b₂) (n : ℤ) :
            bettiGrade Z (n : ℤ)) : bettiCohomology Z) = _
        rw [map_add, DirectSum.add_apply, Submodule.coe_add]
        exact (congrArg₂ (· + ·) hb₁ hb₂).trans (by rw [DirectSum.add_apply, map_add])
    have hdec := DirectSum.decompose_of_mem (bettiGrade Z) ha
    apply DirectSum.ext
    intro n
    by_cases hn : n = 0
    · subst hn; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hn]
      have h0 : DirectSum.of (bettiNatPiece Z) n (a n) = 0 := by
        rw [← hdec_nat a n, hdec]
        have hnZ : (0 : ℤ) ≠ (n : ℤ) := by exact_mod_cast (Ne.symm hn)
        rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hnZ), ZeroMemClass.coe_zero]
      exact (DirectSum.of_injective n (h0.trans (map_zero _).symm)).symm
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have h : bettiPull g a = bettiPull g b := congrArg Subtype.val hab
    rw [← hmem0 ha, ← hmem0 hb, bettiPull_of, bettiPull_of] at h
    exact Subtype.ext ((hmem0 ha).symm.trans
      ((congrArg (DirectSum.of (bettiNatPiece T) 0) (hg.1 (DirectSum.of_injective 0 h))).trans
        (hmem0 hb)))
  · rintro ⟨c, hc⟩
    obtain ⟨x, hx⟩ := hg.2 (c 0)
    refine ⟨⟨DirectSum.of (bettiNatPiece T) 0 x, of_mem_bettiGrade T 0 x⟩, Subtype.ext ?_⟩
    change bettiPull g (DirectSum.of (bettiNatPiece T) 0 x) = c
    rw [bettiPull_of, hx, hmem0 hc]

/-- Each connected component of a smooth projective complex scheme is integral. -/
private theorem betti_clopen_component_isIntegral
    (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (U : X.obj.left.Opens) (hU : IsClopen (U : Set X.obj.left))
    (hconn : ConnectedSpace (clopen X U hU).obj.left) :
    AlgebraicGeometry.IsIntegral (clopen X U hU).obj.left := by
  have : Smooth (clopen X U hU).obj.hom := (clopen X U hU).property.1
  have : CompactSpace (clopen X U hU).obj.left := SmoothProjectiveScheme.compactSpace (clopen X U hU)
  have : IsLocallyNoetherian (clopen X U hU).obj.left :=
    LocallyOfFiniteType.isLocallyNoetherian (clopen X U hU).obj.hom
  have : AlgebraicGeometry.IsNoetherian (clopen X U hU).obj.left := {}
  have : IrreducibleSpace (clopen X U hU).obj.left :=
    Stacks.AlgebraicGeometry.irreducibleSpace_of_smooth_of_connectedSpace (clopen X U hU).obj.hom
  have : AlgebraicGeometry.IsReduced (clopen X U hU).obj.left :=
    isReduced_of_smooth (clopen X U hU).obj.hom
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- The ring hom `Γ(X, ⊤) →+* ℂ` associated to a complex point of `Spec Γ(X, ⊤)` is injective
and splits the structure map `ℂ → Γ(X, ⊤)`. -/
private theorem toSpecGlobalSections_toRing_props
    (X : (SmoothProjectiveScheme ℂ).FullSubcategory) :
    let Y := spec ℂ (globalSections X)
    let toRing : ComplexPoint Y.obj → (Γ(X.obj.left, ⊤) →+* ℂ) := fun p =>
      ((Scheme.ΓSpecIso (.of (globalSections X))).inv ≫ p.left.appTop ≫
        (Scheme.ΓSpecIso (.of ℂ)).hom).hom
    Function.Injective toRing ∧
      (∀ (p : ComplexPoint Y.obj) (z : ℂ),
        toRing p (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.obj.hom.appTop).hom z) = z) ∧
      (∀ (x : ComplexPoint X.obj) (r : Γ(X.obj.left, ⊤)),
        toRing (bettiMap (toSpecGlobalSections X) x) r =
          ((Scheme.ΓSpecIso (.of ℂ)).hom).hom (x.left.appTop.hom r)) := by
  let Y := spec ℂ (globalSections X)
  let toRing : ComplexPoint Y.obj → (Γ(X.obj.left, ⊤) →+* ℂ) := fun p =>
    ((Scheme.ΓSpecIso (.of (globalSections X))).inv ≫ p.left.appTop ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom).hom
  refine ⟨?_, ?_, ?_⟩
  · intro p₁ p₂ h
    apply Over.OverMorphism.ext
    have happ : p₁.left.appTop = p₂.left.appTop := by
      have h1 : (Scheme.ΓSpecIso (.of (globalSections X))).inv ≫ p₁.left.appTop ≫
          (Scheme.ΓSpecIso (.of ℂ)).hom =
          (Scheme.ΓSpecIso (.of (globalSections X))).inv ≫ p₂.left.appTop ≫
          (Scheme.ΓSpecIso (.of ℂ)).hom := CommRingCat.hom_ext h
      exact (cancel_mono (Scheme.ΓSpecIso (.of ℂ)).hom).1
        ((cancel_epi (Scheme.ΓSpecIso (.of (globalSections X))).inv).1 h1)
    have : IsAffine Y.obj.left := inferInstanceAs (IsAffine (Spec (.of (globalSections X))))
    exact ext_of_isAffine happ
  · intro p z
    have hw : p.left ≫ Y.obj.hom = (Over.mk (𝟙 (Spec ↧ℂ))).hom := Over.w p
    have happ := congrArg (fun g : Spec (.of ℂ) ⟶ Spec (.of ℂ) =>
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ g.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom z) hw
    have hY : Y.obj.hom.appTop =
        ((Scheme.ΓSpecIso (.of ℂ)).hom ≫
          ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.obj.hom.appTop)) ≫
          (Scheme.ΓSpecIso (.of (globalSections X))).inv := by
      change (Spec.map ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.obj.hom.appTop)).appTop = _
      rw [Iso.eq_comp_inv]
      exact Scheme.ΓSpecIso_naturality ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.obj.hom.appTop)
    have hcomp : (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (p.left ≫ Y.obj.hom).appTop ≫
        (Scheme.ΓSpecIso (.of ℂ)).hom =
        ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.obj.hom.appTop) ≫
          ((Scheme.ΓSpecIso (.of (globalSections X))).inv ≫ p.left.appTop ≫
            (Scheme.ΓSpecIso (.of ℂ)).hom) := by
      rw [Scheme.Hom.comp_appTop, hY]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have h1 : (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.obj.hom.appTop) ≫
        ((Scheme.ΓSpecIso (.of (globalSections X))).inv ≫ p.left.appTop ≫
          (Scheme.ΓSpecIso (.of ℂ)).hom)).hom z = z := by
      rw [← hcomp, hw]
      simp
    exact h1
  · intro x r
    change ((Scheme.ΓSpecIso (.of ℂ)).hom).hom
      (x.left.appTop.hom (X.obj.left.toSpecΓ.appTop.hom
        ((Scheme.ΓSpecIso (.of (globalSections X))).inv.hom r))) = _
    rw [Scheme.toSpecΓ_appTop]
    change ((Scheme.ΓSpecIso (.of ℂ)).hom).hom (x.left.appTop.hom
      (((Scheme.ΓSpecIso (.of (globalSections X))).inv ≫
        (Scheme.ΓSpecIso (.of (globalSections X))).hom).hom r)) = _
    simp

/-- Topological characterization of `toSpecGlobalSections` on complex points: it is surjective,
its target is finite, and its fibres are path-connected. -/
private theorem betti_toSpecGlobalSections_top
    (X : (SmoothProjectiveScheme ℂ).FullSubcategory) :
    let Y := spec ℂ (globalSections X)
    let f : bettiSpace X ⟶ bettiSpace Y := bettiMap (toSpecGlobalSections X)
    Function.Surjective f ∧ Finite (bettiSpace Y) ∧
      ∀ x y : bettiSpace X, f x = f y → Joined x y := by
  classical
  have : Smooth X.obj.hom := X.property.1
  have : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
  have : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  have : CompactSpace X.obj.left := SmoothProjectiveScheme.compactSpace X
  have : AlgebraicGeometry.IsNoetherian X.obj.left := {}
  have : TopologicalSpace.NoetherianSpace X.obj.left := inferInstance
  have : Finite (_root_.ConnectedComponents X.obj.left) :=
    Stacks.AlgebraicGeometry.ProperGeomConnected.finite_connectedComponents_of_noetherianSpace
  let : Fintype (_root_.ConnectedComponents X.obj.left) := Fintype.ofFinite _
  let : DecidableEq (_root_.ConnectedComponents X.obj.left) := Classical.decEq _
  have hdisc : DiscreteTopology (_root_.ConnectedComponents X.obj.left) :=
    ConnectedComponents.discreteTopology_iff.mpr
      Stacks.AlgebraicGeometry.ProperGeomConnected.isOpen_connectedComponent_of_finite
  let U : _root_.ConnectedComponents X.obj.left → X.obj.left.Opens := fun c =>
    ⟨ConnectedComponents.mk ⁻¹' {c},
      (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  have hU : ∀ c, IsClopen (U c : Set X.obj.left) := fun c => by
    refine ⟨?_, (U c).isOpen⟩
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    change IsClosed (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk z})
    rw [connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  have hcover : (⊤ : X.obj.left.Opens) ≤ ⨆ c, U c := fun z _ =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨ConnectedComponents.mk z, rfl⟩
  have hdisj : ∀ c d, c ≠ d → U c ⊓ U d = ⊥ := fun c d hcd =>
    TopologicalSpace.Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun z hz =>
      hcd (hz.1.symm.trans hz.2))
  let Eraw : Γ(X.obj.left, ⊤) ≃+* (∀ c, Γ(X.obj.left, U c)) :=
    RingEquiv.ofBijective _
      (Stacks.AlgebraicGeometry.ProperGeomConnected.bijective_piRestrict U hcover hdisj)
  let E : Γ(X.obj.left, ⊤) ≃+* (∀ c, Γ((clopen X (U c) (hU c)).obj.left, ⊤)) :=
    Eraw.trans (RingEquiv.piCongrRight fun c => (U c).topIso.symm.commRingCatIsoToRingEquiv)
  have hE_eq : ∀ (r : Γ(X.obj.left, ⊤)) (c), E r c = (U c).ι.appTop.hom r := fun r c =>
    congrArg (fun m : Γ(X.obj.left, ⊤) ⟶ Γ((U c).toScheme, ⊤) => m.hom r)
      (Stacks.Smooth.map_comp_topIso_inv (U c))
  let ιClopen : ∀ c, clopen X (U c) (hU c) ⟶ X := fun c =>
    SmoothProjectiveScheme.homMk (U c).ι rfl
  have hInt : ∀ c, AlgebraicGeometry.IsIntegral (clopen X (U c) (hU c)).obj.left := fun c =>
    betti_clopen_component_isIntegral X (U c) (hU c) (by
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
      have hz : ((U (ConnectedComponents.mk z)) : Set X.obj.left) = connectedComponent z :=
        connectedComponents_preimage_singleton
      exact isConnected_iff_connectedSpace.1 (hz ▸ isConnected_connectedComponent))
  have hbijC : ∀ c, Function.Bijective
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (clopen X (U c) (hU c)).obj.hom.appTop).hom := by
    intro c
    have : AlgebraicGeometry.IsIntegral (clopen X (U c) (hU c)).obj.left := hInt c
    have : AlgebraicGeometry.IsProjective (clopen X (U c) (hU c)).obj.hom :=
      bettiIsProjective (clopen X (U c) (hU c))
    have : IsProper (clopen X (U c) (hU c)).obj.hom := inferInstance
    have : IsIso ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (clopen X (U c) (hU c)).obj.hom.appTop) :=
      Stacks.AlgebraicGeometry.isIso_globalSections_of_isAlgClosed (k := ℂ)
        (f := (clopen X (U c) (hU c)).obj.hom)
    exact ConcreteCategory.bijective_of_isIso _
  let Y := spec ℂ (globalSections X)
  let f : bettiSpace X ⟶ bettiSpace Y := bettiMap (toSpecGlobalSections X)
  let toRing : ComplexPoint Y.obj → (Γ(X.obj.left, ⊤) →+* ℂ) := fun p =>
    ((Scheme.ΓSpecIso (.of (globalSections X))).inv ≫ p.left.appTop ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom).hom
  obtain ⟨htoRing_inj, htoRing_C, htoRing_f⟩ := toSpecGlobalSections_toRing_props X
  have hlift : ∀ (c : _root_.ConnectedComponents X.obj.left) (z : ComplexPoint X.obj),
      ConnectedComponents.mk z.underlying = c →
      ∃ z' : ComplexPoint (clopen X (U c) (hU c)).obj,
        Point.map (ιClopen c).hom z' = z := by
    intro c z hz
    have hrange : Set.range z.left.base ⊆ Set.range (U c).ι.base := by
      intro w hw
      obtain ⟨pt, rfl⟩ := hw
      have hpt : pt = IsLocalRing.closedPoint ℂ := Subsingleton.elim (α := Spec ↧ℂ) _ _
      subst hpt
      rw [Scheme.Opens.range_ι]
      exact hz
    have : IsOpenImmersion (U c).ι :=
      AlgebraicGeometry.Scheme.Opens.instIsOpenImmersionι (U c)
    let liftHom := IsOpenImmersion.lift (U c).ι z.left hrange
    have hfac : liftHom ≫ (U c).ι = z.left :=
      IsOpenImmersion.lift_fac (U c).ι z.left hrange
    refine ⟨Over.homMk liftHom (by
        change liftHom ≫ (U c).ι ≫ X.obj.hom = (Over.mk (𝟙 (Spec ↧ℂ))).hom
        rw [← Category.assoc, hfac, Over.w z]),
      Over.OverMorphism.ext hfac⟩
  have hnonempty : ∀ c, Nonempty (ComplexPoint (clopen X (U c) (hU c)).obj) := fun c => by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    have : Nonempty (clopen X (U (ConnectedComponents.mk z)) (hU _)).obj.left := ⟨⟨z, rfl⟩⟩
    have : CompactSpace (clopen X (U (ConnectedComponents.mk z)) (hU _)).obj.left :=
      SmoothProjectiveScheme.compactSpace (clopen X (U (ConnectedComponents.mk z)) (hU _))
    have : Smooth (clopen X (U (ConnectedComponents.mk z)) (hU _)).obj.hom :=
      (clopen X (U (ConnectedComponents.mk z)) (hU _)).property.1
    have : LocallyOfFiniteType (clopen X (U (ConnectedComponents.mk z)) (hU _)).obj.hom :=
      inferInstance
    obtain ⟨x, hx⟩ := Stacks.PicardFunctor.exists_section_of_isAlgClosed ℂ
      (clopen X (U (ConnectedComponents.mk z)) (hU _)).obj.hom
    exact ⟨Over.homMk x hx⟩
  have hval_comp : ∀ (c : _root_.ConnectedComponents X.obj.left) (z : ComplexPoint X.obj),
      ConnectedComponents.mk z.underlying = c →
      ∀ r : Γ(X.obj.left, ⊤),
        toRing (f z) r = ((hbijC c).2 (E r c)).choose := by
    intro c z hz r
    set a : ℂ := ((hbijC c).2 (E r c)).choose
    have ha : ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (clopen X (U c) (hU c)).obj.hom.appTop).hom a =
        E r c := ((hbijC c).2 (E r c)).choose_spec
    let r' : Γ(X.obj.left, ⊤) := r - ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.obj.hom.appTop).hom a
    have hr'0 : (U c).ι.appTop.hom r' = 0 := by
      dsimp only [r']
      rw [map_sub]
      apply sub_eq_zero.2
      rw [← hE_eq r c, ← ha]
      have hcomp : (clopen X (U c) (hU c)).obj.hom.appTop = X.obj.hom.appTop ≫ (U c).ι.appTop :=
        Scheme.Hom.comp_appTop (U c).ι X.obj.hom
      rw [hcomp]; rfl
    obtain ⟨z', hz'⟩ := hlift c z hz
    rw [← hz']
    have hkill : toRing (f (Point.map (ιClopen c).hom z')) r' = 0 := by
      rw [htoRing_f]
      have hcomp : (z'.left ≫ (U c).ι).appTop = (U c).ι.appTop ≫ z'.left.appTop :=
        Scheme.Hom.comp_appTop z'.left (U c).ι
      change ((Scheme.ΓSpecIso (.of ℂ)).hom).hom ((z'.left ≫ (U c).ι).appTop.hom r') = 0
      rw [hcomp]
      change ((Scheme.ΓSpecIso (.of ℂ)).hom).hom (z'.left.appTop.hom ((U c).ι.appTop.hom r')) = 0
      rw [hr'0]
      exact (congrArg ((Scheme.ΓSpecIso (.of ℂ)).hom).hom (map_zero _)).trans (map_zero _)
    have hsub : toRing (f (Point.map (ιClopen c).hom z')) r - a = 0 := by
      dsimp only [r'] at hkill
      rw [map_sub, htoRing_C] at hkill
      exact hkill
    exact sub_eq_zero.1 hsub
  have hcomp_pt : ∀ (c : _root_.ConnectedComponents X.obj.left)
      (z : ComplexPoint (clopen X (U c) (hU c)).obj),
      ConnectedComponents.mk (Point.map (ιClopen c).hom z).underlying = c := by
    intro c z
    have hmem : (Point.map (ιClopen c).hom z).underlying ∈ (U c : Set X.obj.left) := by
      rw [← Scheme.Opens.range_ι]
      exact ⟨z.underlying, rfl⟩
    exact hmem
  have hsurj : Function.Surjective f := by
    intro y
    have hsum1 : ∑ c : _root_.ConnectedComponents X.obj.left,
        E.symm (Pi.single c (1 : Γ((clopen X (U c) (hU c)).obj.left, ⊤))) = 1 := by
      apply E.injective
      rw [map_sum, map_one]
      ext c
      rw [Finset.sum_apply, Finset.sum_eq_single c
        (fun d _ hdc => by rw [E.apply_symm_apply, Pi.single_eq_of_ne (Ne.symm hdc)])
        (fun h => (h (Finset.mem_univ c)).elim), E.apply_symm_apply, Pi.single_eq_same]
      rfl
    have hex : ∃ c : _root_.ConnectedComponents X.obj.left,
        toRing y (E.symm (Pi.single c (1 : Γ((clopen X (U c) (hU c)).obj.left, ⊤)))) ≠ 0 := by
      by_contra h0
      have h0' : ∀ c, toRing y
          (E.symm (Pi.single c (1 : Γ((clopen X (U c) (hU c)).obj.left, ⊤)))) = 0 :=
        fun c => not_not.1 fun hc => h0 ⟨c, hc⟩
      have h1 : toRing y 1 = 0 := by
        rw [← hsum1, map_sum]
        exact Finset.sum_eq_zero fun c _ => h0' c
      rw [map_one] at h1
      exact one_ne_zero h1
    obtain ⟨c, hc⟩ := hex
    obtain ⟨xc⟩ := hnonempty c
    refine ⟨Point.map (ιClopen c).hom xc, htoRing_inj (RingHom.ext fun r => ?_)⟩
    have hmul : ∀ s : Γ(X.obj.left, ⊤), E s c = 0 → toRing y s = 0 := by
      intro s hs
      have hprod : s * E.symm (Pi.single c (1 : Γ((clopen X (U c) (hU c)).obj.left, ⊤))) = 0 := by
        apply E.injective
        rw [map_mul, E.apply_symm_apply, map_zero]
        ext d
        by_cases hdc : d = c
        · subst hdc; simp [hs]
        · simp [Pi.single_eq_of_ne hdc]
      have hy0 := congrArg (toRing y) hprod
      rw [map_mul, map_zero] at hy0
      exact (mul_eq_zero.1 hy0).resolve_right hc
    rw [hval_comp c _ (hcomp_pt c xc) r]
    set a : ℂ := ((hbijC c).2 (E r c)).choose
    have ha : ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (clopen X (U c) (hU c)).obj.hom.appTop).hom a =
        E r c := ((hbijC c).2 (E r c)).choose_spec
    let r' : Γ(X.obj.left, ⊤) := r - ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.obj.hom.appTop).hom a
    have hr'0 : E r' c = 0 := by
      rw [hE_eq]
      dsimp only [r']
      rw [map_sub]
      apply sub_eq_zero.2
      rw [← hE_eq r c, ← ha]
      have hcomp : (clopen X (U c) (hU c)).obj.hom.appTop = X.obj.hom.appTop ≫ (U c).ι.appTop :=
        Scheme.Hom.comp_appTop (U c).ι X.obj.hom
      rw [hcomp]; rfl
    have hyr' := hmul r' hr'0
    dsimp only [r'] at hyr'
    rw [map_sub, htoRing_C] at hyr'
    exact (sub_eq_zero.1 hyr').symm
  have hYfin : Finite (bettiSpace Y) := by
    let gComp : _root_.ConnectedComponents X.obj.left → bettiSpace Y := fun c =>
      f (Point.map (ιClopen c).hom (Classical.choice (hnonempty c)))
    have hgSurj : Function.Surjective gComp := by
      intro p
      obtain ⟨x, rfl⟩ := hsurj p
      let cx := ConnectedComponents.mk x.underlying
      refine ⟨cx, htoRing_inj (RingHom.ext fun r => ?_)⟩
      exact (hval_comp cx _ (hcomp_pt cx (Classical.choice (hnonempty cx))) r).trans
        (hval_comp cx x rfl r).symm
    exact Finite.of_surjective gComp hgSurj
  have hfib : ∀ x y : bettiSpace X, f x = f y → Joined x y := by
    intro x y hxy
    have hcomp_eq : ConnectedComponents.mk x.underlying = ConnectedComponents.mk y.underlying := by
      by_contra hne
      let c := ConnectedComponents.mk x.underlying
      let ec : Γ(X.obj.left, ⊤) :=
        E.symm (Pi.single c (1 : Γ((clopen X (U c) (hU c)).obj.left, ⊤)))
      have hx1 : toRing (f x) ec = 1 := by
        rw [hval_comp c x rfl ec]
        have h1 : E ec c = 1 := by
          dsimp only [ec]
          rw [E.apply_symm_apply, Pi.single_eq_same]
        apply (hbijC c).1
        rw [map_one]
        exact ((hbijC c).2 (E ec c)).choose_spec.trans h1
      have hy0 : toRing (f y) ec = 0 := by
        rw [hval_comp (ConnectedComponents.mk y.underlying) y rfl ec]
        have h0 : E ec (ConnectedComponents.mk y.underlying) = 0 := by
          dsimp only [ec]
          rw [E.apply_symm_apply, Pi.single_eq_of_ne (Ne.symm hne)]
        apply (hbijC (ConnectedComponents.mk y.underlying)).1
        rw [map_zero]
        exact ((hbijC (ConnectedComponents.mk y.underlying)).2
          (E ec (ConnectedComponents.mk y.underlying))).choose_spec.trans h0
      rw [hxy] at hx1
      exact one_ne_zero (hx1.symm.trans hy0)
    let c := ConnectedComponents.mk x.underlying
    have : AlgebraicGeometry.IsIntegral (clopen X (U c) (hU c)).obj.left := hInt c
    have : Smooth (clopen X (U c) (hU c)).obj.hom := (clopen X (U c) (hU c)).property.1
    have : AlgebraicGeometry.IsProjective (clopen X (U c) (hU c)).obj.hom :=
      bettiIsProjective (clopen X (U c) (hU c))
    have : PathConnectedSpace (ComplexPoint (clopen X (U c) (hU c)).obj) :=
      pathConnectedSpace_complexPoint_of_isIntegral (clopen X (U c) (hU c)).obj
    obtain ⟨x', hx'⟩ := hlift c x rfl
    obtain ⟨y', hy'⟩ := hlift c y hcomp_eq.symm
    have hJ : Joined (Point.map (ιClopen c).hom x') (Point.map (ιClopen c).hom y') :=
      (PathConnectedSpace.joined x' y').map (Point.continuousMap (ιClopen c).hom).continuous
    rwa [hx', hy'] at hJ
  exact ⟨hsurj, hYfin, hfib⟩

/-- **Axiom (A8)**: for every smooth projective `ℂ`-scheme `X`, the canonical morphism
`X ⟶ Spec Γ(X, 𝒪_X)` induces a bijection on `H^0(-, ℚ)`. -/
theorem betti_globalSectionsAxiom : bettiFirstChernClassData.GlobalSectionsAxiom := by
  intro X
  apply bijective_bettiGrade_zero_pullback
  let Y := spec ℂ (globalSections X)
  let f : bettiSpace X ⟶ bettiSpace Y := bettiMap (toSpecGlobalSections X)
  have : AlgebraicGeometry.IsProjective Y.obj.hom := bettiIsProjective Y
  have : T2Space (bettiSpace Y) := IsProjective.complexPoint_t2Space
  obtain ⟨hsurj, hYfin, hfib⟩ := betti_toSpecGlobalSections_top X
  refine ⟨fun u v huv => ?_, fun w => ?_⟩
  · apply TauCeti.singularCohomologyZero_ext
    intro p
    obtain ⟨x, rfl⟩ := hsurj p
    have h1 := congrArg (TauCeti.singularCohomologyZeroEval x) huv
    simpa [TauCeti.singularCohomologyZeroEval_naturality] using h1
  · let g : bettiSpace Y → ℚ := fun p => TauCeti.singularCohomologyZeroEval (hsurj p).choose w
    have hg_eq : ∀ x : bettiSpace X, g (f x) = TauCeti.singularCohomologyZeroEval x w := fun x =>
      TauCeti.singularCohomologyZeroEval_eq_of_joined
        (hfib (hsurj (f x)).choose x (hsurj (f x)).choose_spec) w
    obtain ⟨u, hu⟩ := TauCeti.exists_singularCohomologyZeroEval_eq g (fun p q hpq => by
      have : DiscreteTopology (bettiSpace Y) := Finite.instDiscreteTopology
      have hp : p = q := by
        obtain ⟨γ⟩ := hpq
        have hcl : IsClopen (γ ⁻¹' {p}) :=
          ⟨(isClosed_discrete {p}).preimage γ.continuous,
            (isOpen_discrete {p}).preimage γ.continuous⟩
        have huniv : γ ⁻¹' {p} = Set.univ := hcl.eq_univ ⟨0, γ.source⟩
        have h1 : (1 : unitInterval) ∈ γ ⁻¹' {p} := huniv.symm ▸ Set.mem_univ _
        exact (γ.target.symm.trans h1).symm
      rw [hp])
    refine ⟨u, ?_⟩
    apply TauCeti.singularCohomologyZero_ext
    intro x
    rw [TauCeti.singularCohomologyZeroEval_naturality, hu, hg_eq]

end HodgeAtoms.BettiWeil
