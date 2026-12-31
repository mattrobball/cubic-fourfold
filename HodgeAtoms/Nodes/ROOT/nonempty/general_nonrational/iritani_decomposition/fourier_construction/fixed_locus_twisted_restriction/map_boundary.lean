module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pushed_boundary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.biprod_boundary
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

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
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

/-- A single boundary for restriction to the pieces and signed node
evaluation works simultaneously for every action respecting the fixed node. -/
theorem bigJFixed_map_boundary {U M L R : StackInGroupoids.{0}} {Y : Scheme.{0}}
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M) (hL : IsDeligneMumford L)
    (hR : IsDeligneMumford R) (π : StackInGroupoids.Hom U M) (πL : StackInGroupoids.Hom L M)
    (πR : StackInGroupoids.Hom R M) (l : StackInGroupoids.Hom L U) (r : StackInGroupoids.Hom R U)
    (s : StackInGroupoids.Hom M L) (t : StackInGroupoids.Hom M R)
    (cL : Cell(L, M; πL, l.vcomp π)) (cR : Cell(R, M; πR, r.vcomp π))
    (cs : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, s.vcomp πL))
    (ct : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, t.vcomp πR))
    (ν : Cell(M, U; t.vcomp r, s.vcomp l))
    (_ : ct ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) t cR ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) t r π).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ν π =
      cs ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s cL ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s l π).symm)
    (_ : HodgeAtoms.Stack.IsClosedImmersion l) (_ : HodgeAtoms.Stack.IsClosedImmersion r)
    (_ : HodgeAtoms.Stack.IsClosedImmersion (s.vcomp l)) (_ : FunctionsGlue hU hL hR hM l r (s.vcomp l))
    (F : StackInGroupoids.Hom U (schemeStack Y)) {FL : StackInGroupoids.Hom L (schemeStack Y)}
    {FR : StackInGroupoids.Hom R (schemeStack Y)} {u : StackInGroupoids.Hom M (schemeStack Y)}
    (εL : Cell(L, schemeStack Y; l.vcomp F, FL)) (εR : Cell(R, schemeStack Y; r.vcomp F, FR))
    (eL : Cell(M, schemeStack Y; s.vcomp FL, u)) (eR : Cell(M, schemeStack Y; t.vcomp FR, u))
    {Z : D[schemeStack Y]} (_ : IsBundleComplex Z) :
    ∃ δ, Triangle.mk
      (biprod.lift (mapRestriction hM hU hL (SDM Y) π F l cL εL Z)
        (mapRestriction hM hU hR (SDM Y) π F r cR εR Z))
      (biprod.desc (mapValue hM hL (SDM Y) πL FL s cs eL Z)
        (-(mapValue hM hR (SDM Y) πR FR t ct eR Z))) δ ∈ distTriang _ ∧
      ∀ (k : StackInGroupoids.Hom U U) (c : Cell(U,M; π,k.vcomp π))
        (n : Cell(M,U; s.vcomp l,(s.vcomp l).vcomp k)),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) n π ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) (s.vcomp l) k π =
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (s.vcomp l) c →
      ∀ (kL : StackInGroupoids.Hom L L) (kR : StackInGroupoids.Hom R R)
        (_ : Cell(L,U; l.vcomp k,kL.vcomp l)) (_ : Cell(R,U; r.vcomp k,kR.vcomp r))
        {G : StackInGroupoids.Hom U (schemeStack Y)} (ε : Cell(U,schemeStack Y; k.vcomp F,G))
        (χ : (dmStackDerivedPullback G (SDM Y) hU).obj Z ⟶ (dmStackDerivedPullback F (SDM Y) hU).obj Z)
        (b : (dmStackDerivedPullback u (SDM Y) hM).obj Z ⟶ (dmStackDerivedPullback u (SDM Y) hM).obj Z),
      bigJFixed_section_coefficient hU hM (SDM Y) F k ε (s.vcomp l) n
        (Bicategory.associator (B := SchPseudofunctor.{0}) s l F ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s εL ≪≫ eL) Z χ b →
        δ ≫ (mapRestriction hM hU hU (SDM Y) π F k c ε Z ≫ (R*(π,hM,hU)).map χ)⟦(1 : ℤ)⟧' =
          b ≫ δ := by
  rename_i hcompat hl hr hz hg hZ
  let κ := cs ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s cL ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) s l π).symm
  let θ : Cell(M, schemeStack Y; (s.vcomp l).vcomp F, u) :=
    Bicategory.associator (B := SchPseudofunctor.{0}) s l F ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s εL ≪≫ eL
  obtain ⟨kL, ζL, uL, rL, vL⟩ := exists_piece_comparison hM hU hL (SDM Y) π F l cL εL s cs eL
    (s.vcomp l) (Iso.refl _) κ
    (by apply Iso.ext; simp; exact Category.comp_id κ.hom) θ
    (by
      apply Iso.ext
      apply Pseudofunctor.StrongTrans.homCategory.ext
      intro i
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext q
      exact HodgeAtoms.schemeStack_hom_subsingleton i _ _) Z
  obtain ⟨kR, ζR, uR, rR, vR⟩ := exists_piece_comparison hM hU hR (SDM Y) π F r cR εR t ct eR
    (s.vcomp l) ν.symm κ
    (by
      change _ = κ at hcompat
      rw [← hcompat]
      apply Iso.ext
      simp
      erw [Category.comp_id]) θ (by
        apply Iso.ext
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro i
        apply Cat.Hom₂.ext
        apply NatTrans.ext
        funext q
        exact HodgeAtoms.schemeStack_hom_subsingleton i _ _) Z
  obtain ⟨δ, hδ⟩ := exists_unit_triangle hU hL hR hM (SDM Y) F l r (s.vcomp l) hl hr hz hg εL εR θ
    hZ ζL ζR uL uR
  obtain ⟨hAdd, hDer, hTri⟩ := unboundedTotalDirectImage_isTriangulated
    (inducedEtaleRingedToposMorphism π hM hU)
  let := hAdd
  let := hDer
  let := unboundedTotalDirectImageCommShift (inducedEtaleRingedToposMorphism π hM hU)
  let P := R*(π,hM,hU)
  let W := (dmStackDerivedPullback u (SDM Y) hM).obj Z
  have ht : P.IsTriangulated := ⟨fun T hT => hTri.map_distinguished T hT⟩
  have hp : P.Additive := inferInstance
  have := sectionValue_isIso hM hU π (s.vcomp l) κ W
  let j := asIso (sectionValue hM hU π (s.vcomp l) κ W)
  refine ⟨j.inv ≫ P.map δ ≫ (P.commShiftIso 1).hom.app _, ?_, ?_⟩
  · refine bigJFixed_biprod_boundary P (P.map_distinguished _ hδ) kL kR j rL rR vL ?_
    erw [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]
    exact congrArg Neg.neg vR
  · intro k c n hc a d nl nr G ε χ b hb
    exact bigJFixed_pushed_boundary hU hL hR hM (SDM Y) F l r (s.vcomp l) hl hr hz hg
      εL εR θ hZ ζL ζR uL uR hδ π κ k c n hc a d nl nr ε χ b hb j rfl

end HodgeAtoms.Stack
