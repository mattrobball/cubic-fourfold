module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_pullback_resolution_termwise
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.Concepts.relative_obstruction_descent_low_degree
public import HodgeAtoms.Nodes.Concepts.dm_stack_derived_pullback_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_arrow
public section
namespace HodgeAtoms
open CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Construct the product obstruction theory with its termwise resolution
and both summand equations from the low-degree cotangent comparison. -/
theorem bigJFixed_product_theory
    {X Y W A B D : StackInGroupoids.{0}}
    {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y} (hW : IsDeligneMumford W)
    {hA : IsAlgebraicStack A} {hB : IsAlgebraicStack B} (hD : IsAlgebraicStack D)
    {p : StackInGroupoids.Hom X A} {q : StackInGroupoids.Hom Y B}
    {k : StackInGroupoids.Hom W D}
    (E : RelativePerfectObstructionTheory p hX hA)
    (F : RelativePerfectObstructionTheory q hY hB)
    {a b r s : ℕ} (hE : E.HasRanks a b) (hF : F.HasRanks r s)
    (x : StackInGroupoids.Hom W X) (y : StackInGroupoids.Hom W Y)
    (u : StackInGroupoids.Hom D A) (v : StackInGroupoids.Hom D B)
    (e : (x ≫ p : W.toSchPseudofunctor ⟶ A.toSchPseudofunctor) ≅ k ≫ u)
    (f : (y ≫ q : W.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ k ≫ v)
    (P : RelativeDmCotangentPresentation k) :
    let α := (RelativeDmCotangentDescent hX hW hA hD p k x u e E.presentation P).val
    let β := (RelativeDmCotangentDescent hY hW hB hD q k y v f F.presentation P).val
    let U := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing W.toSchPseudofunctor) (inducedEtaleRingedToposMorphism x hX hW)
    let V := Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing W.toSchPseudofunctor) (inducedEtaleRingedToposMorphism y hY hW)
    letI : U.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing W.toSchPseudofunctor) (inducedEtaleRingedToposMorphism x hX hW)).choose
    letI : V.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing W.toSchPseudofunctor) (inducedEtaleRingedToposMorphism y hY hW)).choose
    IsIso ((homologyFunctor (DifferentialStackModules W) 0).map (biprod.desc α β)) →
    Epi ((homologyFunctor (DifferentialStackModules W) (-1)).map (biprod.desc α β)) →
    ∃ (G : RelativePerfectObstructionTheory k hW hD)
      (L R : CochainComplex (DifferentialStackModules W) ℤ)
      (l : (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ≅ L)
      (t : (V.mapHomologicalComplex (ComplexShape.up ℤ)).obj F.resolution ≅ R)
      (ψ : Q.obj (L ⊞ R) ⟶ P.cotangentObject hW hD),
      G.HasRanks (a+r) (b+s) ∧ G.presentation = P ∧ G.resolution = (L ⊞ R) ∧
      HEq G.morphism ψ ∧
      (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing W.toSchPseudofunctor) (inducedEtaleRingedToposMorphism x hX hW)).app E.resolution ≫
        Q.map l.hom ≫ Q.map (biprod.inl : L ⟶ (L ⊞ R)) ≫ ψ = (dmStackDerivedPullback x hX hW).map E.morphism ≫ α ∧
      (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing W.toSchPseudofunctor) (inducedEtaleRingedToposMorphism y hY hW)).app F.resolution ≫
        Q.map t.hom ≫ Q.map (biprod.inr : R ⟶ (L ⊞ R)) ≫ ψ = (dmStackDerivedPullback y hY hW).map F.morphism ≫ β := by
  intro α β U V hi he
  obtain ⟨L,hl,hl',_,_,l,i,il,rl⟩ := E.exists_pulledBackResolution_termwise (hX' := hW) x
  obtain ⟨R,hr,hr',_,_,t,j,jt,rr⟩ := F.exists_pulledBackResolution_termwise (hX' := hW) y
  obtain ⟨ge,le,rank⟩ := bigJFixed_product_resolution W L R hl hl' hr hr'
  obtain ⟨fl₁,r₁⟩ := rank (-1) a r (rl a b hE).1 (rr r s hF).1
  obtain ⟨fl₀,r₀⟩ := rank 0 b s (rl a b hE).2 (rr r s hF).2
  obtain ⟨ip,ep⟩ := dmStackDerivedPullback_homology_iso_epi x hX hW E.morphism
    (by
      have : E.resolution.IsStrictlyLE 0 := E.boundedAbove
      have : E.resolution.IsLE 0 := inferInstance
      infer_instance)
    (relativeDmCotangent_isLE E.presentation hX hA) E.isoH0 E.epiHMinus1
  obtain ⟨iq,eq⟩ := dmStackDerivedPullback_homology_iso_epi y hY hW F.morphism
    (by
      have : F.resolution.IsStrictlyLE 0 := F.boundedAbove
      have : F.resolution.IsLE 0 := inferInstance
      infer_instance)
    (relativeDmCotangent_isLE F.presentation hY hB) F.isoH0 F.epiHMinus1
  obtain ⟨ψ,left,right,iso,epi⟩ := bigJFixed_product_arrow Q (homologyFunctor (DifferentialStackModules W) 0)
    (homologyFunctor (DifferentialStackModules W) (-1)) i j ((dmStackDerivedPullback x hX hW).map E.morphism)
    ((dmStackDerivedPullback y hY hW).map F.morphism) α β ip iq ep eq hi he
  refine ⟨⟨P,L ⊞ R,ge,le,fl₁,fl₀,ψ,iso,epi⟩,L,R,l,t,ψ,⟨r₁,r₀⟩,rfl,rfl,HEq.rfl,?_,?_⟩
  · rw [← Category.assoc, il]
    exact left
  · rw [← Category.assoc, jt]
    exact right

end HodgeAtoms
