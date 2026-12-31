module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiLocallySurjective
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiImageSubsheaf
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

public section

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

attribute [local instance] Child1

set_option linter.style.haveILetI false in
/-- For a morphism of ringed topoi whose direct image of sheaves of types is an equivalence, the
module direct image functor preserves short exact sequences. -/
@[blueprint "HodgeAtoms.Stack.affineObstruction_geometric_exact"]
theorem affineObstruction_geometric_exact
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify K (Type w)]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) [φ.geometric.R.IsEquivalence]
    (E : ShortComplex (SheafOfModules.{w} (ringCatSheaf S)))
    (hE : E.ShortExact) :
    (E.map (moduleDirectImage φ)).ShortExact := by
  let adj := modulePullbackDirectImageAdjunction R S φ
  haveI : (moduleDirectImage φ).IsRightAdjoint := adj.isRightAdjoint
  haveI : Limits.PreservesLimitsOfSize.{0, 0} (moduleDirectImage φ) :=
    adj.rightAdjoint_preservesLimits
  haveI : Balanced (SheafOfModules.{w} (ringCatSheaf S)) :=
    Stacks.SheafOfModules.ImageSubsheaf.balanced_of_abelian
  haveI : Mono E.f := hE.mono_f
  haveI : Epi E.g := hE.epi_g
  haveI : (moduleDirectImage φ).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_isRightAdjoint _
  have hExact : (E.map (moduleDirectImage φ)).Exact :=
    ShortComplex.Exact.map_of_mono_of_preservesKernel hE.exact (moduleDirectImage φ)
      hE.mono_f (inferInstance : Limits.PreservesLimit (Limits.parallelPair E.g 0)
        (moduleDirectImage φ))
  refine ShortComplex.ShortExact.mk' hExact ?_ ?_
  · simpa only [ShortComplex.map_f] using
      (inferInstance : Mono ((moduleDirectImage φ).map E.f))
  · have hgoal : Epi ((moduleDirectImage φ).map E.g) := by
      let toR := SheafOfModules.toSheaf (ringCatSheaf R)
      let toS := SheafOfModules.toSheaf (ringCatSheaf S)
      have hlocAbS : Presheaf.IsLocallySurjective K
          ((PresheafOfModules.toPresheaf (ringCatSheaf S).obj).map E.g.val) :=
        (Stacks.SheafOfModules.EpiMono.epi_iff_isLocallySurjective E.g).mp hE.epi_g
      have hlocTypeS : Presheaf.IsLocallySurjective K
          (Functor.whiskerRight ((PresheafOfModules.toPresheaf (ringCatSheaf S).obj).map E.g.val)
            (forget AddCommGrpCat.{w})) :=
        (Presheaf.isLocallySurjective_iff_whisker_forget K _).mp hlocAbS
      have hlocS : Sheaf.IsLocallySurjective
          ((toS ⋙ sheafCompose K (forget AddCommGrpCat.{w})).map E.g) := by
        change Presheaf.IsLocallySurjective K
          ((toS ⋙ sheafCompose K (forget AddCommGrpCat.{w})).map E.g).hom
        exact hlocTypeS
      have hEpiS : Epi ((toS ⋙ sheafCompose K (forget AddCommGrpCat.{w})).map E.g) :=
        (Sheaf.isLocallySurjective_iff_epi _).mp hlocS
      have hEpiR : Epi (φ.geometric.R.map
          ((toS ⋙ sheafCompose K (forget AddCommGrpCat.{w})).map E.g)) := by
        letI : Epi ((toS ⋙ sheafCompose K (forget AddCommGrpCat.{w})).map E.g) := hEpiS
        infer_instance
      have hmap : (toR ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map
            ((moduleDirectImage φ).map E.g) =
          φ.geometric.R.map
            ((toS ⋙ sheafCompose K (forget AddCommGrpCat.{w})).map E.g) := by
        ext V x
        rfl
      have hEpiUR : Epi ((toR ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map
          ((moduleDirectImage φ).map E.g)) := by
        rw [hmap]
        exact hEpiR
      have hEpiToR : Epi (toR.map ((moduleDirectImage φ).map E.g)) := by
        letI : (sheafCompose J (forget AddCommGrpCat.{w})).ReflectsEpimorphisms :=
          Functor.reflectsEpimorphisms_of_faithful _
        exact (sheafCompose J (forget AddCommGrpCat.{w})).epi_of_epi_map hEpiUR
      haveI : toR.ReflectsEpimorphisms := Functor.reflectsEpimorphisms_of_faithful toR
      exact toR.epi_of_epi_map hEpiToR
    simpa only [ShortComplex.map_g] using hgoal

end HodgeAtoms.Stack
