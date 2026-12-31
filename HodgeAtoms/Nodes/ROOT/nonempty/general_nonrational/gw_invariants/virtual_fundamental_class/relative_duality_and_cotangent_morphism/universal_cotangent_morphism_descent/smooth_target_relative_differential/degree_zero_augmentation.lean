module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator

@[expose] public noncomputable section

open CategoryTheory Opposite HomologicalComplex HodgeAtoms
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace HodgeAtoms.Stack

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

local notation "Ω" => Sigma.fst (sheafDifferentialPair φ)
local notation "K₀" => cotangentCochainComplexOfSheafMap φ

set_option maxHeartbeats 1500000 in
@[blueprint "cotangent_degree_zero_augmentation"]
theorem cotangentDegreeZeroAugmentation_existsUnique :
    ∃ e : K₀ ⟶ (CochainComplex.singleFunctor _ 0).obj Ω,
      (∀ (V : C) (x : B.obj.obj (op V)),
        let e₀ := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
            (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
              (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv ≫ e.f 0 ≫
          (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom
        e₀.val.app (op V) (cotangentSheafGenerator φ 0 V (MvPolynomial.X x)) =
          (sheafDifferentialPair φ).2.d x) ∧
      IsIso ((DerivedCategory.homologyFunctor _ 0).map (DerivedCategory.Q.map e)) ∧
      ∀ f : K₀ ⟶ (CochainComplex.singleFunctor _ 0).obj Ω,
        (∀ (V : C) (x : B.obj.obj (op V)),
          let f₀ := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
              (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
                (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv ≫ f.f 0 ≫
            (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom
          f₀.val.app (op V) (cotangentSheafGenerator φ 0 V (MvPolynomial.X x)) =
            (sheafDifferentialPair φ).2.d x) → f = e := by
  obtain ⟨e, he⟩ := cotangentDegreeZeroAugmentation_map_exists φ
  refine ⟨e, he, cotangentDegreeZeroAugmentation_homology_iso φ e he, ?_⟩
  intro f hf
  exact cotangentDegreeZeroAugmentation_unique φ e f (fun V x => (he V x).trans (hf V x).symm)

end HodgeAtoms.Stack
