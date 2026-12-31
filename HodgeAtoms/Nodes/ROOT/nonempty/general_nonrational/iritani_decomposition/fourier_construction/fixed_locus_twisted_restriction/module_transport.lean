module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightSummandsObjData
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.EquivariantVectorBundlePresentation
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.equivariant_cokernel
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.degree_zero_square.api

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.splitTorus_derivedWeightDecomposition
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transport_lin.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.linearize_subquotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.degree_zero_weights.api
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false


set_option cleanup.letToHave false
/-- Transport a family of endomorphisms known to be the weight projectors
along an isomorphism with prescribed action square. -/
theorem bigJFixed_module_transport {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let Z := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hP := groupSchemeActionProduct_isDeligneMumford T Z hY
    let hT := groupSchemeActionTriple_isDeligneMumford T Z hY
    let act := trivialDmStackGroupAction T Y
    let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X Z).X Z.X :=
      groupSchemeActionProjectionPseudofunctor T.X Z
    ∀ {M N : DifferentialStackModules Z.X}
      (q : SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) M)
      (l : DmStackModuleLinearization S T.X hY act hP hT M)
      (f : TauCeti.SplitTorus.characterGroup (Fin r) → (M ⟶ M))
      (_ : ∀ χ, f χ = moduleWeightProjector r Y hY M q l χ)
      (e : M ≅ N)
      (β : (dmModulePullback p hY hP).obj N ≅ (dmModulePullback act.smul hY hP).obj N),
      (dmModulePullback p hY hP).map e.hom ≫ β.hom =
        l.lin.hom ≫ (dmModulePullback act.smul hY hP).map e.hom →
      ∃ (n : DmStackModuleLinearization S T.X hY act hP hT N)
        (qn : SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) N),
        n.lin = β ∧ ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
          Nonempty (Limits.image (f χ) ≅
            Limits.image (moduleWeightProjector r Y hY N qn n χ)) := by
  intro T Z hP hT act p M N q l f hp e β he
  let P := dmModulePullback p hY hP
  let A := dmModulePullback act.smul hY hP
  obtain ⟨n, hn⟩ := bigJFixed_transport_lin (G := T.X) Z hY act hP hT l e β he
  let qn := isQuasicoherent_of_iso hY q e
  have he' : P.map e.hom ≫ n.lin.hom = l.lin.hom ≫ A.map e.hom :=
    (congrArg (fun z : P.obj N ≅ A.obj N => P.map e.hom ≫ z.hom) hn).trans he
  refine ⟨n, qn, hn, fun χ => bigJFixed_weight_image_iso e _ _ ?_⟩
  have h := (splitTorus_moduleWeightProjectors r Y hY).2.2.1 q qn l n e.hom
    ((isEquivariantModuleHom_iff r Y hY l n e.hom).mpr he') χ
  exact h.trans (congrArg (fun z => z ≫ e.hom) (hp χ).symm)

end HodgeAtoms
