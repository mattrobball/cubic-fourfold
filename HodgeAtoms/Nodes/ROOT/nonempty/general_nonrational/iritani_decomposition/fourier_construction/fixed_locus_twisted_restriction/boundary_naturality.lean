module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import StacksFrontier.CategoryTheory.Functor.Derived.LeftDerivedCounitCommShift

public section
open CategoryTheory CategoryTheory.Sheaf DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w
variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
variable (φ : RingedToposMorphism R S)
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
local notation "cochain" => ComplexShape.up ℤ

/-- The derived pullback carries the shift structure obtained from its
derived counit. With that choice the comparison on cochains commutes
with all shifts. -/
theorem bigJFixed_boundary_shift :
    letI : (modulePullback R S φ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    ∃ c : (ringedToposTotalLeftPullback R S φ).CommShift ℤ,
      letI := c
      NatTrans.CommShift (ringedToposPullbackCochainComparison R S φ) ℤ := by
  let Lφ := ringedToposTotalLeftPullback R S φ
  let ModR := SheafOfModules.{w} (ringCatSheaf R)
  let ModS := SheafOfModules.{w} (ringCatSheaf S)
  let F := modulePullback R S φ
  let : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let FH := F.mapHomotopyCategory cochain
  let q := HomotopyCategory.quotient ModR cochain
  let QhR := DerivedCategory.Qh (C := ModR)
  let QhS := DerivedCategory.Qh (C := ModS)
  let : (FH ⋙ QhS).HasLeftDerivedFunctor (HomotopyCategory.quasiIso ModR cochain) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose_spec.2
  let ε : QhR ⋙ Lφ ⟶ FH ⋙ QhS :=
    (FH ⋙ QhS).totalLeftDerivedCounit QhR (HomotopyCategory.quasiIso ModR cochain)
  let W := HomotopyCategory.quasiIso ModR cochain
  let : Lφ.IsLeftDerivedFunctor ε W :=
    inferInstanceAs (((FH ⋙ QhS).totalLeftDerived QhR W).IsLeftDerivedFunctor ε W)
  let := Stacks.StacksDraft.PseudoCoherence.leftDerivedCommShift Lφ ε W ℤ
  have := Stacks.CategoryTheory.Functor.IsLeftDerivedFunctor.natTrans_commShift Lφ ε W ℤ
  refine ⟨inferInstanceAs (Lφ.CommShift ℤ), ?_⟩
  let τ : Q ⋙ Lφ ⟶ F.mapHomologicalComplex cochain ⋙ Q :=
    Functor.whiskerRight (DerivedCategory.quotientCompQhIso ModR).inv Lφ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft q ε ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (F.mapHomotopyCategoryFactors cochain).hom QhS ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (DerivedCategory.quotientCompQhIso ModS).hom
  change NatTrans.CommShift τ ℤ
  unfold τ
  infer_instance

/-- Derived pullback respects the boundary along any comparison from
the pulled-back cochains to another short exact sequence. -/
theorem bigJFixed_boundary_naturality :
    letI : (modulePullback R S φ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    let F := modulePullback R S φ
    let T := ringedToposTotalLeftPullback R S φ
    let N := ringedToposPullbackCochainComparison R S φ
    ∃ c : T.CommShift ℤ, letI := c
    ∀ {X : ShortComplex (CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)}
      {Y : ShortComplex (CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)}
      (hx : X.ShortExact) (hy : Y.ShortExact)
      (m : X.map (F.mapHomologicalComplex cochain) ⟶ Y),
      T.map (triangleOfSES hx).mor₃ ≫ (T.commShiftIso (1 : ℤ)).hom.app (Q.obj X.X₁) ≫
        (N.app X.X₁ ≫ Q.map m.τ₁)⟦(1 : ℤ)⟧' =
      N.app X.X₃ ≫ Q.map m.τ₃ ≫ (triangleOfSES hy).mor₃ := by
  let : (modulePullback R S φ).Additive := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  intro F T N
  obtain ⟨c,hc⟩ := bigJFixed_boundary_shift R S φ
  let : T.CommShift ℤ := c
  have : NatTrans.CommShift N ℤ := hc
  exact ⟨c, fun hx hy m => bigJFixed_boundary_cone F T N hx hy m⟩

end HodgeAtoms.Stack
