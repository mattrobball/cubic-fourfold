module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.term_inclusion
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_sum_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_sum_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_sum_value
public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory HomologicalComplex
open TauCeti.AlgebraicGeometry.Spaces
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- Two conormal frames on the same chart concatenate along a termwise biproduct of presentations inducing the two dual projections. -/
theorem bigJFixed_frame_sum {X S : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsAlgebraicStack S} {P : RelativeDmCotangentPresentation f}
    {A B C D E F : DifferentialStackModules X}
    {d : A ⟶ B} {d' : C ⟶ D} {d₀ : E ⟶ F}
    {ψ : Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶ P.cotangentObject hX hS}
    {χ : Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d' (by decide)) ⟶ P.cotangentObject hX hS}
    {φ : Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d₀ (by decide)) ⟶ P.cotangentObject hX hS}
    {M N : StackFiniteLocallyFreeModule X}
    {e : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale M) ≅ A.dual}
    {g : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ C.dual}
    {u : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_biprod M N)) ≅ E.dual}
    (p : BigJFixedTermInclusion d d₀ ψ φ (stackFiniteLocallyFree_biprod_fst M N) e u)
    (q : BigJFixedTermInclusion d' d₀ χ φ (stackFiniteLocallyFree_biprod_snd M N) g u)
    (hn : IsIso (biprod.desc p.neg q.neg)) (hz : IsIso (biprod.desc p.zero q.zero))
    (W : RelativeConeEmbeddingChart f) {l r : ℕ}
    {w : letI := W.isClosedImmersion; Fin l → Γ(W.i.conormal.obj, ⊤)}
    {v : letI := W.isClosedImmersion; Fin r → Γ(W.i.conormal.obj, ⊤)}
    {s : Fin l → M.carrier.val.obj (op W.point)} {t : Fin r → N.carrier.val.obj (op W.point)}
    (ha : IsConormalFrame hX hS P d ψ M e W w s)
    (hb : IsConormalFrame hX hS P d' χ N g W v t) :
    ∃ s' : Fin (l+r) → (stackFiniteLocallyFree_biprod M N).carrier.val.obj (op W.point),
      IsConormalFrame hX hS P d₀ φ _ u W (Fin.append w v) s' ∧
      (∀ k, (stackFiniteLocallyFree_biprod_fst M N).val.app (op W.point) (s' k) =
        Fin.append s (fun _ : Fin r => 0) k) ∧
      (∀ k, (stackFiniteLocallyFree_biprod_snd M N).val.app (op W.point) (s' k) =
        Fin.append (fun _ : Fin l => 0) t k) := by
  let R := structureSheafCommRing X.toSchPseudofunctor
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP : IsDeligneMumford (schemeStack W.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W.toSource hX hU
  let L := dmStackDerivedPullback W.toSource hX hU
  have : (Sheaf.modulePullback R RU η).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  have : L.Additive := dmStackDerivedPullback_additive W.toSource hX hU
  have := W.isClosedImmersion
  obtain ⟨y, ⟨H, modelH, I, cl, a, pt, hI, ha', hp, hw⟩, hd⟩ := IsConormalFrame.parts hX hS P d ψ M e W w s ha
  obtain ⟨z, ⟨H', modelH', I', cl', b', pt', hI', hb', hp', hv'⟩, hd'⟩ :=
    IsConormalFrame.parts hX hS P d' χ N g W v t hb
  obtain ⟨s', hs, hl, hr⟩ := bigJFixed_frame_dual_sum p q hn hz W y z hd hd'
  obtain rfl := conormalChart_sectionPair_unique hX W pt pt' hp hp'
  obtain ⟨m, hm, hrep⟩ := conormalChart_model_comparison hX hS P d' χ W H H' modelH modelH' I I'
    cl cl' hI hI'
  obtain ⟨c, hi, hj, hc⟩ := exists_joint_representative p q hn hz (Sheaf.modulePullback R RU η) L
    (Sheaf.ringedToposPullbackCochainComparison R RU η) _ a (b' ≫ m) ha' (hrep b' hb')
  refine ⟨s', isConormalFrame_of_parts hX hS P d₀ φ _ u W (Fin.append w v) s'
    ⟨_, ⟨H, modelH, I, cl, c, pt, hI, hc, hp, ?_⟩, hs⟩, hl, hr⟩
  intro k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [Fin.append_left, Fin.append_left]
    exact (etaleSectionPullbackPub_value_comp W.toSource hX hU p.neg c a hi _ _ pt (y i)).trans (hw i)
  · rw [Fin.append_right, Fin.append_right]
    exact (etaleSectionPullbackPub_value_comp W.toSource hX hU q.neg c (b' ≫ m) hj _ _ pt (z j)).trans
      (conormalChart_value_model hX W H' H modelH' modelH m hm b' _ (v j) (hv' j))

end HodgeAtoms
