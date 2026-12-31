module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_image
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.minimal_ambient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_differential_pull
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tangent_condition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.affine_hom
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import StacksFrontier.AlgebraicGeometry.Groupoids.GroupSchemeProperties.InvariantAffineOpen
import StacksFrontier.AlgebraicGeometry.Smooth.TildeTransport
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_basicEpi {U : Scheme.{0}} [IsAffine U] {A C : U.Modules}
    (ha : A.IsQuasicoherent) (hc : C.IsQuasicoherent) (f : A ⟶ C) (r : Γ(U, ⊤))
    (hs : ∀ y : Γ(C, ⊤), ∃ x : Γ(A, ⊤), f.app ⊤ x = r • y)
    {V : Scheme.{0}} (g : V ⟶ U) [IsAffine V] [Etale g] (hg : Set.range g ⊆ U.basicOpen r) :
    let RU := structureSheafCommRing (schemeStack U).toSchPseudofunctor
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
    Epi ((Sheaf.modulePullback RU (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (schemeStackMap g) hU hV)).map ((normalChartEtaleModule U).map f)) := by
  intro RU hU hV
  have hr : IsUnit (g.appTop r) := by
    apply Stacks.AlgebraicGeometry.isUnit_of_basicOpen_eq_top
    rw [← Scheme.preimage_basicOpen_top]
    exact top_unique fun z _ => hg ⟨z,rfl⟩
  have hpf : Epi ((Scheme.Modules.pullback g).map f) := by
    constructor
    intro M a b hab
    let adj := Scheme.Modules.pullbackPushforwardAdjunction g
    let N := (Scheme.Modules.pushforward g).obj M
    let a' := adj.homEquiv C M a
    let b' := adj.homEquiv C M b
    have he : f ≫ a' = f ≫ b' := by
      rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, hab]
    obtain ⟨e,he'⟩ := coneSpecialization_affineHom C N
    apply (adj.homEquiv C M).injective
    apply e.injective
    ext y
    change e a' y = e b' y
    rw [he',he']
    have hx : r • a'.app ⊤ y = r • b'.app ⊤ y := by
      obtain ⟨x,hx⟩ := hs y
      rw [← he' a', ← he' b', ← map_smul, ← map_smul, ← hx,he',he']
      exact congrArg (fun k : A ⟶ N => k.app ⊤ x) he
    rw [Stacks.Modules.smul_pushforward_top g M, Stacks.Modules.smul_pushforward_top g M] at hx
    exact (IsUnit.smul_left_cancel (β := ↥Γ(M, ⊤)) hr).mp hx
  let ε := SchemeEtaleZariski.etaleZariskiRingedToposMorphism V
  have := SchemeEtaleZariski.nativeZariskiModuleLift_preservesFiniteColimits V
  let : (Sheaf.modulePullback.{1} _ _ ε).IsLeftAdjoint :=
    (Sheaf.modulePullbackDirectImageAdjunction _ _ ε).isLeftAdjoint
  let F := normalChartEtaleModule V
  have hep : Epi (F.map ((Scheme.Modules.pullback g).map f)) := by
    unfold F normalChartEtaleModule
    rw [Functor.comp_map]
    infer_instance
  let i := normalChartEtaleModulePullbackComparison g
  have hn := i.hom.naturality f
  simp only [Functor.comp_map] at hn
  exact epi_of_epi_fac hn.symm

end HodgeAtoms.Stack
