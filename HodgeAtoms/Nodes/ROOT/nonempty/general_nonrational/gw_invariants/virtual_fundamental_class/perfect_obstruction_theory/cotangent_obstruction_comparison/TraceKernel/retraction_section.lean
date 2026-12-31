module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_ring_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.base_ring_map_pulled_sections
public import Mathlib.CategoryTheory.Subterminal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SubterminalSheaves
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_pulled_back_sections_comp

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option backward.isDefEq.respectTransparency false in
/-- For a scheme target, pulling back the ring section of a retraction on
a subterminal open chart evaluates the lifted map on that chart. -/
theorem traceKernel_retraction_section
    {Y T T' : Scheme.{u}} {D : StackInGroupoids.{u}} (hD : IsDeligneMumford D)
    (δ : Rep Y ⟶ D.toSchPseudofunctor) (a : D.toSchPseudofunctor ⟶ Rep Y)
    (w : δ ≫ a ≅ 𝟙 (Rep Y))
    (i : T ⟶ T') (t : Rep T ⟶ Rep Y) (s : Rep T' ⟶ D.toSchPseudofunctor)
    (θ : t ≫ δ ≅ schemeStackMap i ≫ s)
    (M : Rep T' ⟶ Rep Y) (m : s ≫ a ≅ M) (ρ : t ≅ schemeStackMap i ≫ M) :
    let g := inducedEtaleRingedToposMorphism t (SchemeDM Y) (SchemeDM T)
    let I := inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T)
    let A := inducedEtaleRingedToposMorphism M (SchemeDM Y) (SchemeDM T')
    let sq := (ringedToposIsoSymm (etaleRingedToposCompositionIso δ t hD (SchemeDM Y) (SchemeDM T))).trans
      ((etaleRingedToposTwoCellIso hD (SchemeDM T) θ).trans
        (etaleRingedToposCompositionIso s (schemeStackMap i) hD (SchemeDM T') (SchemeDM T)))
    let base := RingedToposMorphism.squareBaseRingMap
      (inducedEtaleRingedToposMorphism δ hD (SchemeDM Y)) I
      (inducedEtaleRingedToposMorphism s hD (SchemeDM T')) g sq
    let l := dmEtaleStructureSection (SchemeDM Y) hD δ a w
    ∀ {V U U'} (p : (g.geometric.L.obj
        ((presheafToSheaf _ (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
      (p' : (A.geometric.L.obj
        ((presheafToSheaf _ (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U'))
      (j : (I.geometric.L.obj
        ((presheafToSheaf _ (Type (u+1))).obj (yoneda.obj U'))).obj.obj (op U))
      (_ : IsSubterminal V) (b : (structureSheafCommRing (Rep Y)).obj.obj (op V)),
      cotangentPulledBackRingSections g.geometric base.1 p (l.hom.app (op V) b) =
        cotangentPulledBackRingSections I.geometric (𝟙 _) j
          (cotangentPulledBackRingSections A.geometric A.structureMap p' b) := by
  intro g I A sq base l V U U' p p' j hV b
  obtain ⟨r, h⟩ := exists_liftRingMap_of_cell (SchemeDM Y) i t M ρ
  have hm := h hD δ a w s θ
    (asIso ((m.hom.as.app ⟨op T'⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 T')))))
    (Subsingleton.elim _ _)
  let e := (etaleRingedToposTwoCellIso (SchemeDM Y) (SchemeDM T) ρ).trans
    (etaleRingedToposCompositionIso M (schemeStackMap i) (SchemeDM Y) (SchemeDM T') (SchemeDM T))
  have H := compositeRingMap_pulledBackRingSections A I g e
    ((ringedInverseImage g.geometric).map l ≫ base.1) hm p p' j
  rw [cotangentPulledBackRingSections_precomp] at H
  refine H ?_ b
  have hy : IsSubterminal (yoneda.obj V) := by
    intro Z a b
    ext X x
    exact hV (a.app X x) (b.app X x)
  let := A.geometric.preservesFiniteLimits
  let := I.geometric.preservesFiniteLimits
  let F := presheafToSheaf (etaleTopology (Rep Y)) (Type (u+1)) ⋙ A.geometric.L ⋙ I.geometric.L
  exact (Stacks.CategoryTheory.IsSubterminal.map_of_preservesFiniteLimits F hy) _ _

end HodgeAtoms.Stack
