module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.RingTheory.Smooth.GeometricallyReduced

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/-- A scheme smooth over a reduced base scheme is reduced. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth"]
theorem isReduced_of_smooth {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] [IsReduced S] :
    IsReduced X := by
  let 𝒰 : X.OpenCover := S.affineCover.pullback₁ f
  have hbase : ∀ i, IsReduced (S.affineCover.X i) := fun i =>
    (IsReduced.iff_of_openCover S S.affineCover).mp ‹IsReduced S› i
  have h𝒰 : ∀ i, IsReduced (𝒰.X i) := by
    intro i
    let 𝒱 : (𝒰.X i).OpenCover := Scheme.affineCover _
    have h𝒱 : ∀ j, IsReduced (𝒱.X j) := fun j => by
      let _ : IsAffine (S.affineCover.X i) := Scheme.isAffine_affineCover S i
      let _ : IsAffine (𝒱.X j) := Scheme.isAffine_affineCover (𝒰.X i) j
      let _ : IsReduced (S.affineCover.X i) := hbase i
      let g : 𝒱.X j ⟶ S.affineCover.X i :=
        𝒱.f j ≫ Limits.pullback.snd f (S.affineCover.f i)
      have hsmooth : Smooth (Limits.pullback.snd f (S.affineCover.f i)) :=
        MorphismProperty.of_isPullback (.of_hasPullback _ _) ‹Smooth f›
      have hringSmooth : (g.appTop).hom.Smooth :=
        HasRingHomProperty.appTop @Smooth _
          (HasRingHomProperty.comp_of_isOpenImmersion @Smooth (𝒱.f j)
            (Limits.pullback.snd f (S.affineCover.f i)) hsmooth)
      let _ : Algebra Γ(S.affineCover.X i, ⊤) Γ(𝒱.X j, ⊤) :=
        (g.appTop).hom.toAlgebra
      let _ : Algebra.Smooth Γ(S.affineCover.X i, ⊤) Γ(𝒱.X j, ⊤) :=
        hringSmooth.toAlgebra
      have hbaseSpec : IsReduced (Spec Γ(S.affineCover.X i, ⊤)) :=
        isReduced_of_isOpenImmersion (S.affineCover.X i).isoSpec.inv
      let _ : _root_.IsReduced Γ(S.affineCover.X i, ⊤) :=
        (affine_isReduced_iff _).mp hbaseSpec
      let _ : _root_.IsReduced Γ(𝒱.X j, ⊤) :=
        TauCeti.isReduced_of_smooth Γ(S.affineCover.X i, ⊤) Γ(𝒱.X j, ⊤)
      exact isReduced_of_isAffine_isReduced (𝒱.X j)
    exact @IsReduced.of_openCover (𝒰.X i) 𝒱 h𝒱
  exact @IsReduced.of_openCover X 𝒰 h𝒰
