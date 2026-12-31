module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import StacksFrontier.CategoryTheory.Abelian.ExactOnHom

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curried_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.coefficient_law

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false


local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)



/-- At one test the curried kernel formula intertwines coefficient maps. -/
theorem dmTraceKernel_natural_at
    {M X D Y : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hT : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom X M) (t : StackInGroupoids.Hom D X)
    (f : StackInGroupoids.Hom D Y) (TY : DifferentialStackModules Y)
    (E : Der[M]) (A : Der[D])
    (k : A ⟶ (dmStackDerivedPullback t hT hD).obj ((dmStackDerivedPullback g hM hT).obj E)) :
      let W := dmModulePullbackObj hY hD f TY
      let V := (DerivedCategory.singleFunctor (DifferentialStackModules D) 0).obj W
      let L := dmStackDerivedPullback t hT hD
      let Lg := dmStackDerivedPullback g hM hT
      let G := modulePullback (Ret[X]) (Ret[D]) (inducedEtaleRingedToposMorphism t hT hD)
      let ExtG : ℤ → DifferentialStackModules X → Type 1 :=
        fun i J => dmExtGroup hM hT g E J i
      let CohG : ℤ → DifferentialStackModules X → Type 1 :=
        fun i J => dmCohomGroup hY hT hD f t TY J i
      let ExtMap : ∀ (i : ℤ) {J J' : DifferentialStackModules X},
          (J ⟶ J') → ExtG i J → ExtG i J' :=
        fun i _ _ m z => z ≫ (DerivedCategory.singleFunctor (DifferentialStackModules X) (-i)).map m
      let CohMap : ∀ (i : ℤ) {J J' : DifferentialStackModules X},
          (J ⟶ J') → CohG i J → CohG i J' :=
        fun i _ _ m z => z ≫ (DerivedCategory.singleFunctor (DifferentialStackModules D) (-i)).map
          (𝟙 (dmModulePullbackObj hY hD f TY) ⊗ₘ G.map m)
      ∀ (pair : ExactPairing V A) (i : ℤ)
        (c : (DerivedCategory.singleFunctor (DifferentialStackModules X) (-i) ⋙ L) ⋙ tensorLeft V ≅
          G ⋙ tensorLeft W ⋙ DerivedCategory.singleFunctor (DifferentialStackModules D) (-i))
        (ε : ∀ J : DifferentialStackModules X, J.IsQuasicoherent → ExtG i J → CohG i J),
      (∀ (J : DifferentialStackModules X) (hJ : J.IsQuasicoherent),
        let B := (DerivedCategory.singleFunctor (DifferentialStackModules X) (-i)).obj J
        letI : ExactPairing V A := pair
        ∀ x : Lg.obj E ⟶ B, ε J hJ x =
          (show CohG i J from tensorLeftHomEquiv (𝟙_ Der[D]) V A (L.obj B)
            ((ρ_ A).hom ≫ k ≫ L.map x) ≫ c.hom.app J)) →
      ∀ (J J' : DifferentialStackModules X) (hJ : J.IsQuasicoherent) (hJ' : J'.IsQuasicoherent)
        (α : J ⟶ J') (x : ExtG i J),
      ε J' hJ' (ExtMap i α x) = CohMap i α (ε J hJ x) := by
  intro W V L Lg G ExtG CohG ExtMap CohMap pair i c ε ha J J' hJ hJ' α x
  refine (ha J' hJ' (ExtMap i α x)).trans ?_
  refine Eq.trans ?_ (congrArg (CohMap i α) (ha J hJ x).symm)
  let S := DerivedCategory.singleFunctor (DifferentialStackModules X) (-i)
  let S' := DerivedCategory.singleFunctor (DifferentialStackModules D) (-i)
  letI : ExactPairing V A := pair
  have h := dmTraceKernel_coefficientLaw L S (G ⋙ tensorLeft W ⋙ S')
    (V := V) k c α x
  dsimp only [CohMap]
  rw [id_tensorHom]
  exact h

end HodgeAtoms.Stack
