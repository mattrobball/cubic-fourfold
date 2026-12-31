module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relative_arrow
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.finite_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.extension_rank
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsExactness

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
import HodgeAtoms.Nodes.Concepts.relative_obstruction_pullback_resolution_termwise
import StacksFrontier.Homology.DoubleMappingCone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.raised_along
public section
open CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "Mod[" X "]" => DifferentialStackModules X
local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n


/-- Resolve the coincidence complex with its prescribed obstruction arrow.
The new negative rank is the original rank plus the diagonal codimension. -/
theorem bigJFixed_coincidence_theory {Q W D : StackInGroupoids.{0}} {S Y : Scheme.{0}}
    {hW : IsDeligneMumford W} {hQ : IsDeligneMumford Q} {hD : IsAlgebraicStack D}
    {hS : IsAlgebraicStack (schemeStack S)} {p : StackInGroupoids.Hom W D}
    {E : RelativePerfectObstructionTheory p hW hD} {G : DerivedCategory Mod[Q]}
    {t₁ t₂ : StackInGroupoids.Hom W (schemeStack Y)} {y : StackInGroupoids.Hom (schemeStack Y) (schemeStack S)}
    {d : StackInGroupoids.Hom D (schemeStack S)} {g : StackInGroupoids.Hom Q W}
    {u : StackInGroupoids.Hom Q (schemeStack Y)}
    {ε₁ : Cell(Q, schemeStack Y; g.vcomp t₁, u)} {ε₂ : Cell(Q, schemeStack Y; g.vcomp t₂, u)}
    {d₁ : Cell(W, schemeStack S; t₁.vcomp y, p.vcomp d)}
    {d₂ : Cell(W, schemeStack S; t₂.vcomp y, p.vcomp d)}
    {A : RelativeDmCotangentPresentation y} {Ω : Mod[schemeStack Y]}
    {φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS}
    (tri : CoincidenceTriangle hQ hS E G t₁ t₂ y d g u ε₁ ε₂ d₁ d₂ A φ)

    (hΩ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) Ω)
    {a b c : ℕ} (hr : E.HasRanks a b)
    (hc : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison Q).inv).obj (dmModulePullbackObj (SDM Y) hQ u Ω)) c)
    {q : StackInGroupoids.Hom Q D} (P : RelativeDmCotangentPresentation q)
    (ψ : G ⟶ P.cotangentObject hQ hD)
    (hiso : IsIso ((homologyFunctor _ 0).map ψ))
    (hepi : Epi ((homologyFunctor _ (-1)).map ψ)) :
    ∃ (F : RelativePerfectObstructionTheory q hQ hD) (e : DerivedCategory.Q.obj F.resolution ≅ G),
      F.presentation = P ∧ HEq F.morphism (e.hom ≫ ψ) ∧ F.HasRanks (a+c) b := by
  obtain ⟨R,hge,hle,hn,hz,_,cmp,_,ranks⟩ := E.exists_pulledBackResolution_termwise (hX' := hQ) g
  obtain ⟨hr₁,hr₀⟩ := ranks a b hr
  have ha := isFiniteLocallyFree_dmModulePullbackObj u (SDM Y) hQ Ω hΩ
  let diff := R.d (-1) 0
  let iso := Stacks.HomologicalComplex.doubleIsoOfIsZero (c := ComplexShape.up ℤ)
    (i₀ := -1) (i₁ := 0) diff (by decide) (by decide) R (Iso.refl _) (Iso.refl _)
    (by simp [diff]) (by
      intro k hk
      change 0 + 1 = k at hk
      exact (CochainComplex.isZero_of_isStrictlyLE R 0 k (by omega)).eq_of_tgt _ _)
    (by
      intro k hk hl
      rcases show k < -1 ∨ 0 < k by omega with h | h
      · exact CochainComplex.isZero_of_isStrictlyGE R (-1) k h
      · exact CochainComplex.isZero_of_isStrictlyLE R 0 k h)

  let h := show (ComplexShape.up ℤ).Rel (-1) 0 by decide
  let j := Stacks.CochainComplex.doubleInclQ diff h
  let δ := Stacks.CochainComplex.doubleProjQ diff h
  let iso' := DerivedCategory.Q.mapIso iso ≪≫ cmp.symm
  have abs : Triangle.mk ((singleFunctor _ 0).map diff)
      (j ≫ iso'.hom) (iso'.inv ≫ δ) ∈ distTriang _ := by
    refine isomorphic_distinguished _ (Stacks.CochainComplex.doubleTriangleQ_distinguished
      diff h) _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) iso'.symm ?_ ?_ ?_)
    all_goals simp [j,δ]
  obtain ⟨M,i,π,z,m,seq,im,⟨e⟩⟩ := bigJFixed_evaluation_extension diff abs tri.triangle
  have hm := isFiniteLocallyFree_of_shortExact_site.{1,1,1} (R := structureSheafCommRing Q.toSchPseudofunctor) (ShortComplex.mk i π z) seq hn ha
  have rank := etaleModuleHasRank_of_shortExact _
    (Stacks.SheafOfModules.ChangeOfRings.shortExact_map_restrictScalars
      (structureSheafComparison Q).inv seq) hr₁ hc
  let F : RelativePerfectObstructionTheory q hQ hD := {
    presentation := P
    resolution := HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) m h
    boundedBelow := by
      rw [CochainComplex.isStrictlyGE_iff]
      intro k hk
      apply HomologicalComplex.isZero_double_X <;> omega
    boundedAbove := by
      rw [CochainComplex.isStrictlyLE_iff]
      intro k hk
      apply HomologicalComplex.isZero_double_X <;> omega
    finiteLocallyFreeMinusOne := by simpa [HomologicalComplex.double] using hm
    finiteLocallyFreeZero := by simpa [HomologicalComplex.double] using hz
    morphism := e.hom ≫ ψ
    isoH0 := by rw [Functor.map_comp]; infer_instance
    epiHMinus1 := by rw [Functor.map_comp]; infer_instance }

  exact ⟨F,e,rfl,HEq.rfl,by simpa [F, HomologicalComplex.double] using rank,
    by simpa [F, HomologicalComplex.double] using hr₀⟩
end HodgeAtoms.Stack
