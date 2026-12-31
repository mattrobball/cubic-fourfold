module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
import HodgeAtoms.Nodes.Concepts.etale_module_pullback_has_rank
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.extension_rank
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.module_pullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsExactness

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Let the resolution of an obstruction theory `E''` of `W` have in degree `0` the pullback of the
term of `E`, and in degree `-1` an extension of a module of rank `c` by the pullback of the term of
`E`. Then the ranks of `E''` are those of `E`, with `c` added in degree `-1`. -/
theorem hasRanks_of_pullback_extension {S : Scheme.{0}} {W M B : StackOver S}
    {p : StackOver.Hom M B} {q : StackOver.Hom W B}
    {hM : IsDeligneMumford M.X} {hW : IsDeligneMumford W.X} {hB : IsAlgebraicStack B.X}
    (w : StackOver.Hom W M) {r₁ r₀ c : ℕ}
    (E : RelativePerfectObstructionTheory p.left hM hB) (hE : E.HasRanks r₁ r₀)
    (E'' : RelativePerfectObstructionTheory q.left hW hB)
    [hadd : (Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM hW)).Additive]
    (P : DifferentialStackModules W.X)
    (hP : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).obj P) c)
    (f : ((Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism w.left hM hW)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        E.resolution ⟶ E''.resolution)
    (g : E''.resolution.X (-1) ⟶ P) (zero : f.f (-1) ≫ g = 0) (h0 : IsIso (f.f 0))
    (hses : (ShortComplex.mk (f.f (-1)) g zero).ShortExact) :
    E''.HasRanks (r₁ + c) r₀ := by
  constructor
  · exact etaleModuleHasRank_of_shortExact _
      (Stacks.SheafOfModules.ChangeOfRings.shortExact_map_restrictScalars _ hses)
      (etaleModuleHasRank_modulePullback hM hW w.left _ r₁ hE.1) hP
  · exact etaleModuleHasRank_of_iso
      ((SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).mapIso (asIso (f.f 0)))
      (etaleModuleHasRank_modulePullback hM hW w.left _ r₀ hE.2)

/-- The terms of the pullback of a complex of finite locally free modules are finite locally
free. -/
theorem isFiniteLocallyFree_modulePullback_term {S : Scheme.{0}} {W M : StackOver S}
    (hM : IsDeligneMumford M.X) (hW : IsDeligneMumford W.X) (w : StackOver.Hom W M)
    [(Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM hW)).Additive]
    (K : CochainComplex (DifferentialStackModules M.X) ℤ) (n : ℤ)
    (h : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor)) (K.X n)) :
    SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor))
      ((((Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
        (structureSheafCommRing W.X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism w.left hM hW)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K).X n) := by
  have h' := dmModulePullback_preserves_isFiniteLocallyFree w.left hM hW (K.X n) h
  rw [dmModulePullback_def] at h'
  exact h'

end HodgeAtoms
