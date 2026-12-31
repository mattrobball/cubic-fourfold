module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_restrict.api

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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

/-- **The obstruction complex as a dual, and its arrow at a section.** Let `φ : E ⟶ L_{M/B}` be the
obstruction arrow of a family of maps `F : U ⟶ Y` on a proper family of nodal curves `π : U ⟶ M`.
Then `E` is dual to the derived direct image of `F^* T_Y`, in such a way that for every section `s` of
the curves `U` that is pulled back from a section `r` of `C ⟶ B`, the dual of the value at `s`, followed
by `φ`, is the differential of the value `t` of `F` at `s`. -/
theorem IsMapObstructionArrow.exists_dual {Y S : Scheme.{0}} {y : Y ⟶ S} [Smooth y]
    {M U B C : StackInGroupoids.{0}} {p : StackInGroupoids.Hom M B}
    {q : StackInGroupoids.Hom C B} {π : StackInGroupoids.Hom U M} {ρ : StackInGroupoids.Hom U C}
    {e : Cell(U, B; π.vcomp p, ρ.vcomp q)} {hM : IsDeligneMumford M} {hB : IsAlgebraicStack B}
    {h : StackInGroupoids.Hom C (schemeStack S)} {F : StackInGroupoids.Hom U (schemeStack Y)}
    {P : RelativeDmCotangentPresentation p} {E : D[M]} {φ : E ⟶ P.cotangentObject hM hB}
    (_ : IsMapObstructionArrow y p q π ρ e hM hB h F P φ) (hU : IsDeligneMumford U)
    (_ : IsProperNodalFamily π) (hS : IsAlgebraicStack (schemeStack S))
    (d : StackInGroupoids.Hom B (schemeStack S)) (_ : Nonempty (Cell(C, schemeStack S; q.vcomp d, h)))
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    {Ω : DifferentialStackModules (schemeStack Y)}
    (φY : (DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y)) 0).obj Ω ≅
      A.cotangentObject (SDM Y) hS) :
    let K := (DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y)) 0).obj Ω
    ∃ Θ : E ≅ complexDual ((R*(π,hM,hU)).obj
        ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K))),
      ∀ (s : StackInGroupoids.Hom M U)
        (c : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, s.vcomp π))
        (r : StackInGroupoids.Hom B C)
        (b : Cell(B, B; Pseudofunctor.StrongTrans.id B.toSchPseudofunctor, r.vcomp q))
        (a : Cell(M, C; s.vcomp ρ, p.vcomp r))
        (ha : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c p ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) s π p ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s e ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0}) s ρ q).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a q ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) p r q =
          Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p).symm ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p b)
        {t : StackInGroupoids.Hom M (schemeStack Y)} (ε : Cell(M, schemeStack Y; s.vcomp F, t))
        (dt : Cell(M, schemeStack S; t.vcomp (schemeStackMap y), p.vcomp d)),
        pullbackToDual hM (SDM Y) t K ≫
            complexDualMap (mapValue hM hU (SDM Y) π F s c ε (complexDual K)) ≫ Θ.inv ≫ φ =
          (dmStackDerivedPullback t (SDM Y) hM).map φY.hom ≫
            (RelativeDmCotangentDescent (SDM Y) hM hS hB (schemeStackMap y) p t d dt A P).val := by
  rename_i harr hπ hcell
  obtain ⟨hd⟩ := hcell
  intro K
  obtain ⟨⟨κ⟩,hΩ⟩ := exists_dual_singleIso y (SDM Y) hS A φY
  have hK : IsBundleComplex K := ⟨_,hΩ,⟨κ⟩⟩
  have hχ := mapDualPullbackIso hU hM hπ F (complexDual_isBundleComplex hK)
  obtain ⟨hC,eF,Q,hbc,Θ,hΘ⟩ := mapDualCurveArrow harr hU hπ hS A hK φY
  refine ⟨Θ,?_⟩
  intro s c r' b a₀ ha₀ t ε dt
  have hs₀ := mapDualSectionComparison (e := e) (hM := hM) (hB := hB)
    hU hC hS d hd eF A P Q s c r' b a₀ ha₀ ε dt
  have hr := mapDualRestrict hM hU π F s c ε K (Θ.inv ≫ φ)
  let w := (dmDerivedPullbackCompIso F s (SDM Y) hU hM).symm ≪≫ dmEtaleDerivedTwoMorphism (SDM Y) hM ε
  exact mapDualRecoveredValue (dmStackDerivedPullback F (SDM Y) hU)
    (dmStackDerivedPullback s hU hM) (dmStackDerivedPullback t (SDM Y) hM) w φY.hom
    _ _ _ _ _ hΘ hr hs₀

end HodgeAtoms.Stack
