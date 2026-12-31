module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_pulled
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_node
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relative_normalization

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q

section
variable {Y : Scheme.{0}} {C M B L V : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom M B} {π : StackInGroupoids.Hom C B}
    {πL : StackInGroupoids.Hom L B} {πR : StackInGroupoids.Hom V B}
    (N : OneNodeFamily π πL πR) (hM : IsDeligneMumford M)
    (hU : IsDeligneMumford (twoFibreProductStack q π))
    (F : StackInGroupoids.Hom (twoFibreProductStack q π) (schemeStack Y))
    (hL : IsDeligneMumford (twoFibreProductStack q πL))
    (hV : IsDeligneMumford (twoFibreProductStack q πR))
    {FL : StackInGroupoids.Hom (twoFibreProductStack q πL) (schemeStack Y)}
    {FR : StackInGroupoids.Hom (twoFibreProductStack q πR) (schemeStack Y)}
    {t : StackInGroupoids.Hom M (schemeStack Y)}
    (εL : Cell(twoFibreProductStack q πL, schemeStack Y;
      (pulledCurvePiece q N.l N.overL).vcomp F, FL))
    (εR : Cell(twoFibreProductStack q πR, schemeStack Y;
      (pulledCurvePiece q N.r N.overR).vcomp F, FR))
    (ηL : Cell(M, schemeStack Y; (pulledCurveSection q N.s N.sectionL).vcomp FL, t))
    (ηR : Cell(M, schemeStack Y; (pulledCurveSection q N.t N.sectionR).vcomp FR, t))

include hU hM hL hV εL εR ηL ηR in
set_option cleanup.letToHave false in
/-- The signed ambient normalization triangle and the differential at its
second arm use the very same restriction and evaluation maps. -/
theorem bigJFixed_binary_normalization
    {S : Scheme.{0}} (y : Y ⟶ S) [Smooth y] (hS : IsAlgebraicStack (schemeStack S))
    (hB : IsAlgebraicStack B) (d : StackInGroupoids.Hom B (schemeStack S))
    (hπ : IsProperNodalFamily (U := twoFibreProductStack q π) (M := M) fst(q,π))
    (P : RelativeDmCotangentPresentation q) {G : D[M]} (ψ : G ⟶ P.cotangentObject hM hB)
    (hψ : IsFamilyObstructionArrow y q π hM hB (π.vcomp d) F P ψ)
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    (Ω : DifferentialStackModules (schemeStack Y))
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y]) Ω)
    (φ : (DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y)) 0).obj Ω ≅
      A.cotangentObject (SDM Y) hS) :
    let π₀ : StackInGroupoids.Hom (twoFibreProductStack q π) M := fst(q,π)
    let π₁ : StackInGroupoids.Hom (twoFibreProductStack q πL) M := fst(q,πL)
    let π₂ : StackInGroupoids.Hom (twoFibreProductStack q πR) M := fst(q,πR)
    let K := (DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y)) 0).obj Ω
    let Z := complexDual K
    let U := (R*(π₀,hM,hU)).obj ((dmStackDerivedPullback F (SDM Y) hU).obj Z)
    let a := biprod.lift
      (mapRestriction hM hU hL (SDM Y) π₀ F
        (pulledCurvePiece q N.l N.overL) (pulledCurvePiece_over q N.l N.overL) εL Z)
      (mapRestriction hM hU hV (SDM Y) π₀ F
        (pulledCurvePiece q N.r N.overR) (pulledCurvePiece_over q N.r N.overR) εR Z)
    let z₁ := mapValue hM hL (SDM Y) π₁ FL (pulledCurveSection q N.s N.sectionL)
      (pulledCurveSection_over q N.s N.sectionL) ηL Z
    let z₂ := mapValue hM hV (SDM Y) π₂ FR (pulledCurveSection q N.t N.sectionR)
      (pulledCurveSection_over q N.t N.sectionR) ηR Z
    ∃ (Θ : G ≅ complexDual U) (δ : (dmStackDerivedPullback t (SDM Y) hM).obj Z ⟶ U⟦(1 : ℤ)⟧),
      Triangle.mk a (biprod.desc z₁ (-z₂)) δ ∈ distTriang _ ∧
      ∀ c : Cell(M, schemeStack S; t.vcomp (schemeStackMap y),
        q.vcomp (d.vcomp (𝟙 (schemeStack S).toSchPseudofunctor))),
        pullbackToDual hM (SDM Y) t K ≫ complexDualMap (a ≫ biprod.snd ≫ z₂) ≫ (Θ.inv ≫ ψ) =
          (dmStackDerivedPullback t (SDM Y) hM).map φ.hom ≫
            (RelativeDmCotangentDescent (SDM Y) hM hS hB (schemeStackMap y) q t
              (d.vcomp (𝟙 (schemeStack S).toSchPseudofunctor)) c A P).val := by
  intro π₀ π₁ π₂ K Z U a z₁ z₂
  obtain ⟨δ,hd⟩ := bigJFixed_relative_normalization N hM hU F hL hV εL εR ηL ηR Ω hΩ
  obtain ⟨Θ,hΘ⟩ := bigJFixed_binary_ambient y hS hU hV hπ d F P ψ hψ A φ
    N.t N.sectionR N.r N.overR εR ηR
  refine ⟨Θ,δ,hd,?_⟩
  intro c
  unfold a
  rw [biprod.lift_snd_assoc]
  exact hΘ c

end
end HodgeAtoms.Stack
