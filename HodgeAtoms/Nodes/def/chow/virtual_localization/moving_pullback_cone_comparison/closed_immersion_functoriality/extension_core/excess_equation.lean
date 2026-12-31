module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fixed_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_dimension
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.ordinary_cover
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.excess_linear
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chosen_frame
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_closure
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_neighborhood
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_sieve
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.two_term_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_points
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_smooth_collision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.of_moduli_dimension
import Mathlib.Algebra.Field.Equiv
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_excessEquation
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (a : RelativeConeEmbeddingChart p.left) [IsAffine a.U] [IsAffine a.P]
    [AlgebraicGeometry.IsIntegral a.P] (y : a.U)
    (s : a.P ⟶ Spec (.of K)) (hs : a.toTarget.vcomp B.toBase = schemeStackMap s)
    (n : ℕ) (hn : SmoothOfRelativeDimension n s) (bad : b + (r₀ : ℤ) < n) :
    ∃ (c : RelativeConeEmbeddingChart p.left) (x : c.U),
      StackPoints.ofScheme c.toSource x = StackPoints.ofScheme a.toSource y ∧
      ∃ (_ : IsAffine c.U) (_ : IsAffine c.P) (_ : AlgebraicGeometry.IsIntegral c.P)
        (t : c.P ⟶ Spec (.of K)) (d : ℕ), d ≤ n ∧ SmoothOfRelativeDimension d t ∧
      letI := c.isClosedImmersion
      ∃ (A : SmoothAtlas B.X.toSchPseudofunctor) (M : c.U.Modules) (_ : M.IsQuasicoherent)
        (δ : c.i.conormal.obj ⟶ M) (hδ : IsChartCotangentDifferential hB.1 A c M δ)
        (L : Type) (_ : Field L) (u : Spec (.of L) ⟶ c.U) (hu : u (IsLocalRing.closedPoint L) = x)
        (φ : Γ(M, ⊤) →ₛₗ[u.appTop.hom] Γ(Spec (.of L), ⊤))
        (F : c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩),
      φ (Scheme.Modules.Hom.app δ ⊤
        (Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
          (c.i.pullbackSections c.i.ker.sheaf ⊤ (c.i.ker.sectionMk F.val
            ((Scheme.IdealSheafData.sections_eq_ideal c.i.ker ⟨⊤, isAffineOpen_top c.P⟩).ge
              F.property))))) ≠ 0 := by
  have := E.boundedBelow
  have := E.boundedAbove
  obtain ⟨eK⟩ := isoDoubleOfTwoTerm E.resolution (by
    intro j hj hk
    rcases (show j < -1 ∨ 0 < j by omega) with h | h
    · exact CochainComplex.isZero_of_isStrictlyGE _ _ _ h
    · exact CochainComplex.isZero_of_isStrictlyLE _ _ _ h)
  let P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution) :=
    RingedSiteGlobalTwoTermPresentation.mk
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
      (E := DerivedCategory.Q.obj E.resolution)
      _ _ (E.resolution.d (-1) 0) E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero
      (DerivedCategory.Q.mapIso eK.symm)
  let good := fun H : Scheme.{0} => AlgebraicGeometry.IsIntegral H ∧
    ∃ t : H ⟶ Spec (.of K), SmoothOfRelativeDimension n t
  have localize {Y : Scheme.{0}} (t : Y ⟶ Spec (.of K)) (ht : SmoothOfRelativeDimension n t)
      (Q : Scheme.{0}) (r : Q ⟶ Y) [Etale r] (z : Q) :
      ∃ (H : Scheme.{0}) (f : H ⟶ Q), IsAffine H ∧ Etale f ∧ z ∈ Set.range f ∧ good H := by
    have := SmoothOfRelativeDimension.smooth n t
    obtain ⟨H,hH,hI,f,_,hf,_,_,hz⟩ := regularSpecialization_smoothNeighborhood (r ≫ t)
      (𝟙 Q) (𝟙 Q) z ⟨_,rfl⟩ ⟨_,rfl⟩
    rw [Category.comp_id] at hz
    have h0 : SmoothOfRelativeDimension 0 (f ≫ r) :=
      (Etale.iff_smoothOfRelativeDimension_zero _).mp (by infer_instance)
    refine ⟨H,f,hH,hf,hz,hI,(f ≫ r) ≫ t,?_⟩
    simpa only [zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + n) ((f ≫ r) ≫ t))
  obtain ⟨S₀,hS₀,hfree⟩ := exists_double_finiteFree P.neg_locallyFree P.zero_locallyFree
    (normalSheafChartEtaleObject a).object
  obtain ⟨a',θ,sq,f,_,⟨y',hy⟩,he,_,hf,_,_,_,s',hs'⟩ :=
    regularSpecialization_chosenSquare hX.1 a y (fun H _ => good H)
      (fun Q r _ z _ => localize s hn Q r z) hS₀
  rw [he] at hy
  have h₁ := ofScheme_eq_of_iso (X := X.X) (a := a'.toSource)
    (b := (schemeStackMap sq.h).vcomp a.toSource)
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) a'.toSource).symm ≪≫ sq.c₁) y'
  rw [ofScheme_schemeStackMap_comp,hy] at h₁
  obtain ⟨c,θ',sq',ha,hp,_,⟨x,hx⟩,he',⟨hi,t,ht⟩,⟨m,w,l,hframe⟩,split⟩ :=
    regularSpecialization_chosenFrame hX.1 hB.1 E.presentation P E.morphism W.M₁
      W.dualIso₁ a' y' (fun H _ => good H) (fun Q r _ z _ => localize s' hs' Q r z) (hfree f hf)
  rw [he'] at hx
  have h₂ := ofScheme_eq_of_iso (X := X.X) (a := c.toSource)
    (b := (schemeStackMap sq'.h).vcomp a'.toSource)
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) c.toSource).symm ≪≫ sq'.c₁) x
  rw [ofScheme_schemeStackMap_comp,hx] at h₂
  refine ⟨c,x,h₂.trans h₁,ha,hp,hi,t,n,le_rfl,ht,?_⟩
  let := c.isClosedImmersion
  obtain ⟨Ω,hΩ,A,B₁,hA,hpA,hB₁,hpB,_,_,_,_,_,_,k,_,_,_,e,_,_,σ,_,_,_,
      ⟨j₀,atlas,δ,g,hδ,heq,_,_,_,hsplit,hdiff⟩,_⟩ :=
    regularSpecialization_chartClosure hX.1 hB.1 E W.M₁ W.M₀ W.δ P W.dualIso₀ W.dualIso₁
      W.dualIsoEq c w l hframe split
  let V : FiniteLocallyFreeSheaf c.U := ⟨Ω.obj,hΩ⟩
  have hlarge (z : c.U) : r₀ < V.rank z := by
    obtain ⟨L,_,_,u,hu⟩ := exists_spec_isAlgClosed c.U z
    obtain ⟨m',hm,hr⟩ := regularSpecialization_frameDimension (p := p.left) hB c atlas V δ hδ u
    rw [topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_specField t ht] at hm
    have : n = m' := by exact_mod_cast hm
    rw [hu] at hr
    omega
  obtain ⟨hfin,hproj⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen V.obj).mp V.property ⊤
    (isAffineOpen_top c.U)
  have hgap (q : PrimeSpectrum Γ(c.U, ⊤)) :
      Module.rankAtStalk Γ(B₁, ⊤) q < Module.rankAtStalk Γ(V.obj, ⊤) q := by
    rw [coneSpecialization_excessRank W.M₀ c.point (W.V₀.rank_eq c.point) j₀,
      V.rankAtStalk_sections (isAffineOpen_top c.U)]
    exact hlarge _
  obtain ⟨L,_,_,u,hu⟩ := exists_spec_isAlgClosed c.U x
  letI : Field Γ(Spec (.of L), ⊤) :=
    (MulEquiv.isField (Field.toIsField L) (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv.toMulEquiv).toField
  let I := c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩
  let := Module.compHom Γ(B₁, ⊤) k.toRingHom
  let := Module.compHom Γ(V.obj, ⊤) k.toRingHom
  obtain ⟨φ,F,hF⟩ := coneSpecialization_excessLinear I k u.appTop.hom hgap g
    (fun z => ⟨σ z, DFunLike.congr_fun hsplit z⟩)
  rw [hdiff, heq, map_neg, neg_ne_zero] at hF
  exact ⟨atlas,Ω.obj,Ω.property,δ,hδ,L,inferInstance,u,hu,φ,F,hF⟩

end HodgeAtoms.Stack
