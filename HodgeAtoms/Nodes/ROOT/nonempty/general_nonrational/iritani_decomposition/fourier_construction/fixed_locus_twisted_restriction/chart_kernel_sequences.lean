module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.raised_along
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.finite_frames
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.flat_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import StacksFrontier.Homology.DoubleMappingCone

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
local notation "R[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- Compare a presentation with finite locally free degree zero term to a
two-term vector bundle presentation on an étale chart. The pullback of the
negative term is the kernel of a surjection between vector bundles. -/
theorem bigJFixed_chart_kernel_sequences {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {B K : DifferentialStackModules X}
    (hb : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R[X]) B)
    {E : DerivedCategory (DifferentialStackModules X)}
    {i : (singleFunctor _ 0).obj K ⟶ (singleFunctor _ 0).obj B}
    {j : (singleFunctor _ 0).obj B ⟶ E} {δ : E ⟶ ((singleFunctor _ 0).obj K)⟦1⟧}
    (tri : Triangle.mk i j δ ∈ distTriang _)
    {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (pres : HasLocalPresentation hX E v) :
    let F := Sheaf.modulePullback R[X] R[schemeStack V]
      (inducedEtaleRingedToposMorphism v hX (schemeStack_isDeligneMumford V))
    ∃ (M A : DifferentialStackModules (schemeStack V)) (a : F.obj K ⟶ M)
      (b : M ⟶ A) (z : a ≫ b = 0), (ShortComplex.mk a b z).ShortExact ∧
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R[schemeStack V]) M ∧
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R[schemeStack V]) A := by
  intro F
  obtain ⟨hV,instV,P,zero,free,⟨e⟩⟩ := pres
  let := instV
  have flat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) v := by
    refine ⟨hv.1,hv.2.1,fun T t => ?_⟩
    obtain ⟨R,π,hπ⟩ := hv.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R,π,inferInstance⟩
  let η := inducedEtaleRingedToposMorphism v hX hV
  have ex := (Sheaf.modulePullback_preserves_flat _ _ η).2
    (representableFlat_induces_ringedToposFlat v hX hV flat)
  let : PreservesFiniteLimits F := ex.1
  let : PreservesFiniteColimits F := ex.2
  let L := dmStackDerivedPullback v hX hV
  obtain ⟨hs,ht⟩ := (dmStackDerivedPullback_isTriangulated_isLE v hX hV).1
  let : L.CommShift ℤ := hs
  let : L.IsTriangulated := ht
  have cmp (N : DifferentialStackModules X) : IsIso (ringedToposSinglePullbackComparison η 0 N) :=
    isIso_singlePullbackComparison_of_exact η N
  let s (N : DifferentialStackModules X) : L.obj ((singleFunctor _ 0).obj N) ≅
      (singleFunctor _ 0).obj (F.obj N) := asIso (ringedToposSinglePullbackComparison η 0 N)
  have h := L.map_distinguished _ tri
  let w := L.map δ ≫ (L.commShiftIso (1 : ℤ)).hom.app _
  have pulled : Triangle.mk ((s K).inv ≫ L.map i ≫ (s B).hom)
      ((s B).inv ≫ L.map j) (w ≫ (s K).hom⟦(1 : ℤ)⟧') ∈ distTriang _ := by
    refine isomorphic_distinguished _ h _ (Triangle.isoMk _ _ (s K).symm (s B).symm
      (Iso.refl _) ?_ ?_ ?_)
    all_goals simp [w, Functor.mapTriangle, ← Functor.map_comp]
  let diff := P.d (-1) 0
  let iso := Stacks.HomologicalComplex.doubleIsoOfIsZero (c := ComplexShape.up ℤ)
    (i₀ := -1) (i₁ := 0) diff (by decide) (by decide) P (Iso.refl _) (Iso.refl _)
    (by simp [diff]) (by
      intro k hk
      change 0 + 1 = k at hk
      exact (zero k (by omega) (by omega)).eq_of_tgt _ _) zero
  let t := show (ComplexShape.up ℤ).Rel (-1) 0 by decide
  let iso' := DerivedCategory.Q.mapIso iso ≪≫ e.symm
  have model : Triangle.mk ((singleFunctor _ 0).map diff)
      (Stacks.CochainComplex.doubleInclQ diff t ≫ iso'.hom)
      (iso'.inv ≫ Stacks.CochainComplex.doubleProjQ diff t) ∈ distTriang _ := by
    refine isomorphic_distinguished _ (Stacks.CochainComplex.doubleTriangleQ_distinguished
      diff t) _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) iso'.symm ?_ ?_ ?_)
    all_goals simp
  obtain ⟨M,⟨u,p,z,seq⟩,a,b,zz,hseq⟩ := bigJFixed_kernel_extension model pulled
  exact ⟨M,_,a,b,zz,hseq,isFiniteLocallyFree_of_shortExact_site.{1,1,1}
    (R := R[schemeStack V]) (ShortComplex.mk u p z) seq (free _ (.inl rfl))
      (isFiniteLocallyFree_dmModulePullbackObj v hX hV B hb),free _ (.inr rfl)⟩

end HodgeAtoms.Stack
