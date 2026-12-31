module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_associated_stage_variety
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_affine
import TauCeti.AlgebraicGeometry.Descent.Proper
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The mixed quotient is separated of finite type and smooth over the first base. -/
theorem roofProductGeometry {r t : ℕ} {v d v' d' : ℤ}
    (a : EdidinGrahamStablePair (K := ℂ) r v d) (b : EdidinGrahamStablePair (K := ℂ) t v' d') :
    let U := a.pair.torsorObject.E
    let V := b.pair.torsorObject.E
    letI := a.pair.torsorObject.act
    ∀ (actV : (G(r)).X ⊗ V ⟶ V) (Y : Over a.pair.quotient.left)
      (cover : U ⊗ V ⟶ (Over.map a.pair.quotient.hom).obj Y),
      IsAlgebraicAssociatedBundle γ[(G(r)).X,U] actV a.pair.torsorObject.π Y cover →
      let W := (Over.map a.pair.quotient.hom).obj Y
      SmoothOfRelativeDimension b.pair.dimension Y.hom ∧
        IsSeparated W.hom ∧ LocallyOfFiniteType W.hom ∧ QuasiCompact W.hom := by
  intro U V actV Y cover hY W
  let := a.pair.torsorObject.act
  let := b.pair.torsorObject.act
  let := b.pair.action
  let π := a.pair.torsorObject.π
  let ρ := b.pair.torsorObject.π
  have : IsFppfGTorsor (G := (G(r)).X) π := a.pair.torsorObject.isTorsor
  have : IsFppfGTorsor (G := (G(t)).X) ρ := b.pair.torsorObject.isTorsor
  have : IsAffineHom π.left := fppfTorsor_isAffineHom (G := (G(r)).X) π
  have : IsAffineHom ρ.left := fppfTorsor_isAffineHom (G := (G(t)).X) ρ
  have := a.pair.separated
  have := a.pair.finiteType
  have := a.pair.quasiCompact
  have := b.pair.separated
  have := b.pair.quasiCompact
  have hs : IsSeparated V.hom := by rw [show V.hom = _ from ρ.w.symm]; infer_instance
  have hc : QuasiCompact V.hom := by rw [show V.hom = _ from ρ.w.symm]; infer_instance
  have hv : SmoothOfRelativeDimension b.pair.dimension V.hom := by
    have := b.pair.isOpen
    let f := AffineSpace (ULift (Fin b.pair.dimension)) S ↘ S
    have : SmoothOfRelativeDimension b.pair.dimension f := AffineSpace.smoothOfRelativeDimension_fin _
    rw [show V.hom = _ from b.pair.openTorsor.eps.w.symm]
    have hcomp := smoothOfRelativeDimension_comp 0 b.pair.dimension
      b.pair.openTorsor.eps.left f
    rw [Nat.zero_add] at hcomp
    exact hcomp
  have hy := associatedBundle_smooth_dimension hY b.pair.dimension
  have : Smooth Y.hom := SmoothOfRelativeDimension.smooth (n := b.pair.dimension) (f := Y.hom)
  have : LocallyOfFiniteType Y.hom := inferInstance
  have pb : IsPullback cover.left (fst U V).left Y.hom π.left :=
    ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hY).1.map (Over.forget S)
  have hp : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) π.left :=
    ⟨⟨IsFppfGTorsor.isSurjective (G := (G(r)).X), IsFppfGTorsor.isFlat (G := (G(r)).X)⟩,
      inferInstance⟩
  have : IsSeparated Y.hom := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @IsSeparated) pb.flip hp (inferInstanceAs (IsSeparated (Limits.pullback.fst U.hom V.hom)))
  have : Surjective π.left := hp.1.1
  have : Surjective cover.left := MorphismProperty.of_isPullback (P := @Surjective) pb.flip hp.1.1
  have : QuasiCompact (cover.left ≫ Y.hom) := by
    rw [pb.w]
    have : QuasiCompact (fst U V).left := inferInstanceAs (QuasiCompact (Limits.pullback.fst U.hom V.hom))
    infer_instance
  have := QuasiCompact.of_comp_surjective cover.left Y.hom
  change _ ∧ IsSeparated (Y.hom ≫ a.pair.quotient.hom) ∧
    LocallyOfFiniteType (Y.hom ≫ a.pair.quotient.hom) ∧ QuasiCompact (Y.hom ≫ a.pair.quotient.hom)
  exact ⟨hy, inferInstance, inferInstance, inferInstance⟩

end HodgeAtoms.Stack
