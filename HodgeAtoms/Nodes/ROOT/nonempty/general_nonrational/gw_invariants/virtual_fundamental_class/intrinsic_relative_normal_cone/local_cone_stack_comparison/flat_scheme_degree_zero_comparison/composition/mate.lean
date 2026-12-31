module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import Mathlib.CategoryTheory.Adjunction.CompositionIso

public section

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- The mate of a composite of two maps of module pullbacks, transported along a
two-isomorphism of ringed-topos morphisms, is the composite of the two mates. -/
theorem modulePullback_homEquiv_comp
    {C₁ : Type w} [Category.{w} C₁] {J₁ : GrothendieckTopology C₁}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {C₂ : Type w} [Category.{w} C₂] {J₂ : GrothendieckTopology C₂}
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₂ AddCommGrpCat.{w}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {C₃ : Type w} [Category.{w} C₃] {J₃ : GrothendieckTopology C₃}
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₃ AddCommGrpCat.{w}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R₁ : Sheaf J₁ CommRingCat.{w}} {R₂ : Sheaf J₂ CommRingCat.{w}}
    {R₃ : Sheaf J₃ CommRingCat.{w}}
    (f : RingedToposMorphism R₁ R₂) (g : RingedToposMorphism R₂ R₃)
    (h : RingedToposMorphism R₁ R₃)
    (t : RingedToposMorphism.Iso h (RingedToposMorphism.comp f g))
    {M : SheafOfModules.{w} (ringCatSheaf R₁)} {N : SheafOfModules.{w} (ringCatSheaf R₂)}
    {P : SheafOfModules.{w} (ringCatSheaf R₃)}
    (φ : (modulePullback R₁ R₂ f).obj M ⟶ N) (ψ : (modulePullback R₂ R₃ g).obj N ⟶ P)
    (χ : (modulePullback R₁ R₃ h).obj M ⟶ P)
    (hχ : χ = (modulePullbackTwoIso t).hom.app M ≫ (modulePullbackCompIso f g).hom.app M ≫
      (modulePullback R₂ R₃ g).map φ ≫ ψ) :
    (modulePullbackDirectImageAdjunction R₁ R₃ h).homEquiv M P χ =
      (modulePullbackDirectImageAdjunction R₁ R₂ f).homEquiv M N φ ≫
        (moduleDirectImage f).map
          ((modulePullbackDirectImageAdjunction R₂ R₃ g).homEquiv N P ψ) ≫
        (moduleDirectImageCompIso f g).hom.app P ≫ (moduleDirectImageTwoIso t).hom.app P := by
  let adjf := modulePullbackDirectImageAdjunction R₁ R₂ f
  let adjg := modulePullbackDirectImageAdjunction R₂ R₃ g
  let adjh := modulePullbackDirectImageAdjunction R₁ R₃ h
  let adjfg := modulePullbackDirectImageAdjunction R₁ R₃ (RingedToposMorphism.comp f g)
  let mf := adjf.homEquiv M N φ
  let mg := adjg.homEquiv N P ψ
  have hmateComp : (modulePullbackCompIso f g).hom.app
        ((moduleDirectImage f).obj ((moduleDirectImage g).obj P)) ≫
        (adjf.comp adjg).counit.app P =
      (modulePullback _ _ (RingedToposMorphism.comp f g)).map
          ((moduleDirectImageCompIso f g).hom.app P) ≫ adjfg.counit.app P := by
    have hconj : conjugateEquiv (adjf.comp adjg) adjfg (modulePullbackCompIso f g).hom =
        (moduleDirectImageCompIso f g).hom := by
      simp [adjf, adjg, adjfg, modulePullbackCompIso, Adjunction.conjugateEquiv_leftAdjointCompIso_inv]
    have h := conjugateEquiv_counit (adjf.comp adjg) adjfg (modulePullbackCompIso f g).hom P
    rw [hconj] at h
    exact h.symm
  have hmateTwo : (modulePullback _ _ h).map ((moduleDirectImageTwoIso t).hom.app P) ≫
        adjh.counit.app P =
      (modulePullbackTwoIso t).hom.app
          ((moduleDirectImage (RingedToposMorphism.comp f g)).obj P) ≫ adjfg.counit.app P := by
    have h' := conjugateEquiv_counit_symm adjfg adjh (moduleDirectImageTwoIso t).hom P
    rw [h']
    congr 1
    simp [adjfg, adjh, modulePullbackTwoIso]
  apply (adjh.homEquiv _ _).symm.injective
  refine (adjh.homEquiv _ _).symm_apply_apply χ |>.trans ?_
  rw [hχ, Adjunction.homEquiv_counit]
  simp only [Functor.map_comp, Category.assoc]
  rw [hmateTwo]
  rw [← Category.assoc ((modulePullback _ _ h).map ((moduleDirectImageCompIso f g).hom.app P)),
    (modulePullbackTwoIso t).hom.naturality ((moduleDirectImageCompIso f g).hom.app P),
    Category.assoc, ← hmateComp]
  have hf : (modulePullback R₁ R₂ f).map (mf ≫ (moduleDirectImage f).map mg) ≫
      adjf.counit.app ((moduleDirectImage g).obj P) = φ ≫ mg :=
    (adjf.homEquiv_counit _ _ _).symm.trans
      ((Adjunction.homEquiv_naturality_right_symm adjf mf mg).trans
        (congrArg (fun k => k ≫ mg) ((adjf.homEquiv M N).symm_apply_apply φ)))
  have hg : (modulePullback R₂ R₃ g).map mg ≫ adjg.counit.app P = ψ :=
    (adjg.homEquiv_counit _ _ _).symm.trans ((adjg.homEquiv N P).symm_apply_apply ψ)
  symm
  change (modulePullback _ _ h).map mf ≫
    (modulePullback _ _ h).map ((moduleDirectImage f).map mg) ≫ _ = _
  simp only [Functor.comp_obj]
  rw [← Functor.map_comp_assoc, (modulePullbackTwoIso t).hom.naturality_assoc,
    (modulePullbackCompIso f g).hom.naturality_assoc]
  congr 2
  simp only [Adjunction.comp_counit_app, Functor.comp_map]
  rw [← Functor.map_comp_assoc, hf, Functor.map_comp_assoc, hg]

end HodgeAtoms.Stack
