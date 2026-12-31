module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentStructureKernelSquareZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

set_option backward.isDefEq.respectTransparency false in
/-- The chosen conormal truncation of a locally surjective square-zero quotient
satisfies the normalization property `isCotangentConormalTruncation`: every
section of the source kernel is represented by its conormal cycle in the
polynomial resolution, and the truncation isomorphism sends it to the adjunction
unit image of that section. -/
theorem cotangentSquareZeroQuotientTruncation_isCotangentConormalTruncation
    (surj : Sheaf.IsLocallySurjective φ)
    (sq : cotangentStructureKernelSquareZero φ) :
    isCotangentConormalTruncation φ
      (cotangentSquareZeroQuotientTruncation φ surj sq) := by
  rw [isCotangentConormalTruncation_iff]
  dsimp only
  intro V s
  let H := (cotangentSquareZeroKernel_existsUnique φ surj sq).exists
  let E := cotangentConormalTruncation_existsUnique φ
    (cotangentKernelInQuotientRing.{w} φ) H.choose surj
    H.choose_spec.2.1 H.choose_spec.2.2.1 H.choose_spec.2.2.2
  have hd := E.exists.choose_spec
  let ψ := (sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} τ).inv.app (ringCatSheaf B)
  let K := cotangentKernelInSourceRing.{w} φ
  let η := (SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C) ψ).unit.app K
  obtain ⟨z, hz1, hz2⟩ := hd V (η.val.app (op V) s)
  refine ⟨z, ?_, ?_⟩
  · have hm := H.choose_spec.1 V s
    rw [hm] at hz1
    exact hz1
  · have hcancel :
        (cotangentSquareZeroQuotientTruncation φ surj sq).hom ≫
            (((DerivedCategory.singleFunctors (SheafOfModules.{w} (ringCatSheaf B))).shiftIso
              1 (-1) 0 (by simp)).app (cotangentKernelInQuotientRing φ)).hom =
          E.exists.choose.hom := by
      dsimp only [E, cotangentSquareZeroQuotientTruncation, cotangentConormalTruncationIso]
      simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Category.assoc,
        Iso.inv_hom_id_app, Category.comp_id]
    simp only [hcancel] at hz2 ⊢
    exact hz2

end HodgeAtoms.Stack
