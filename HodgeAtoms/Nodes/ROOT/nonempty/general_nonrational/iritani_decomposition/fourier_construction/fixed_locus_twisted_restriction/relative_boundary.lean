module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.map_boundary

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_pulled
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose

public section

set_option autoImplicit false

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
/-- The relative normalization triangle retains a single connecting morphism
equivariant for all actions preserving the pieces and the node. -/
theorem bigJFixed_relative_boundary
    (Ω : DifferentialStackModules (schemeStack Y))
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y]) Ω) :
      let Z := complexDual ((DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y)) 0).obj Ω)
      let P := R*(fst(q,π),hM,hU)
      ∃ δ : (dmStackDerivedPullback t (SDM Y) hM).obj Z ⟶
        ((R*(fst(q,π),hM,hU)).obj
        ((dmStackDerivedPullback F (SDM Y) hU).obj Z))⟦(1 : ℤ)⟧, Triangle.mk
        (biprod.lift
          (mapRestriction hM hU hL (SDM Y) fst(q,π) F
            (pulledCurvePiece q N.l N.overL) (pulledCurvePiece_over q N.l N.overL) εL Z)
          (mapRestriction hM hU hV (SDM Y) fst(q,π) F
            (pulledCurvePiece q N.r N.overR) (pulledCurvePiece_over q N.r N.overR) εR Z))
        (biprod.desc
          (mapValue hM hL (SDM Y) fst(q,πL) FL (pulledCurveSection q N.s N.sectionL)
            (pulledCurveSection_over q N.s N.sectionL) ηL Z)
          (-(mapValue hM hV (SDM Y) fst(q,πR) FR (pulledCurveSection q N.t N.sectionR)
            (pulledCurveSection_over q N.t N.sectionR) ηR Z))) δ ∈ distTriang _ ∧
      ∀ (k : StackInGroupoids.Hom (twoFibreProductStack q π) (twoFibreProductStack q π)) (c : Cell((twoFibreProductStack q π),M; fst(q,π),k.vcomp fst(q,π)))
        (n : Cell(M,(twoFibreProductStack q π); (pulledCurveSection q N.s N.sectionL).vcomp (pulledCurvePiece q N.l N.overL),((pulledCurveSection q N.s N.sectionL).vcomp (pulledCurvePiece q N.l N.overL)).vcomp k)),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) n fst(q,π) ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) ((pulledCurveSection q N.s N.sectionL).vcomp (pulledCurvePiece q N.l N.overL)) k fst(q,π) =
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) ((pulledCurveSection q N.s N.sectionL).vcomp (pulledCurvePiece q N.l N.overL)) c →
      ∀ (kL : StackInGroupoids.Hom (twoFibreProductStack q πL) (twoFibreProductStack q πL)) (kR : StackInGroupoids.Hom (twoFibreProductStack q πR) (twoFibreProductStack q πR))
        (_ : Cell((twoFibreProductStack q πL),(twoFibreProductStack q π); (pulledCurvePiece q N.l N.overL).vcomp k,kL.vcomp (pulledCurvePiece q N.l N.overL))) (_ : Cell((twoFibreProductStack q πR),(twoFibreProductStack q π); (pulledCurvePiece q N.r N.overR).vcomp k,kR.vcomp (pulledCurvePiece q N.r N.overR)))
        {G : StackInGroupoids.Hom (twoFibreProductStack q π) (schemeStack Y)} (ε : Cell((twoFibreProductStack q π),schemeStack Y; k.vcomp F,G))
        (χ : (dmStackDerivedPullback G (SDM Y) hU).obj Z ⟶ (dmStackDerivedPullback F (SDM Y) hU).obj Z)
        (b : (dmStackDerivedPullback t (SDM Y) hM).obj Z ⟶ (dmStackDerivedPullback t (SDM Y) hM).obj Z),
      bigJFixed_section_coefficient hU hM (SDM Y) F k ε ((pulledCurveSection q N.s N.sectionL).vcomp (pulledCurvePiece q N.l N.overL)) n
        (Bicategory.associator (B := SchPseudofunctor.{0}) (pulledCurveSection q N.s N.sectionL) (pulledCurvePiece q N.l N.overL) F ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (pulledCurveSection q N.s N.sectionL) εL ≪≫ ηL) Z χ b →
        δ ≫ (mapRestriction hM hU hU (SDM Y) fst(q,π) F k c ε Z ≫ P.map χ)⟦(1 : ℤ)⟧' =
          b ≫ δ := by
  intro Z P
  obtain ⟨⟨ν, hν⟩, hl, hr, hz, hfun⟩ := N.pulled q hM hU hL hV
  have hZ := complexDual_isBundleComplex
    (A := (DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y)) 0).obj Ω)
      ⟨Ω, hΩ, ⟨Iso.refl _⟩⟩
  exact bigJFixed_map_boundary hU hM hL hV
    fst(q,π) fst(q,πL) fst(q,πR)
    (pulledCurvePiece q N.l N.overL) (pulledCurvePiece q N.r N.overR)
    (pulledCurveSection q N.s N.sectionL) (pulledCurveSection q N.t N.sectionR)
    (pulledCurvePiece_over q N.l N.overL) (pulledCurvePiece_over q N.r N.overR)
    (pulledCurveSection_over q N.s N.sectionL) (pulledCurveSection_over q N.t N.sectionR)
    ν hν hl hr hz hfun F εL εR ηL ηR hZ

end
end HodgeAtoms.Stack
