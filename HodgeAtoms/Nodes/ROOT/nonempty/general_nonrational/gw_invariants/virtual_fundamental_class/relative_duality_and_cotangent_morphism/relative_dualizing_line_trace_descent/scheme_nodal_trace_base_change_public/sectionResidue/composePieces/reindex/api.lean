module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback derivedPushforwardCompIso derivedAdjunction)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n

/-- The formula of `directImageReindex`. -/
theorem directImageReindex_eq {X : Scheme.{u}} {B B' : Type u} [CommRing B] [CommRing B']
    (w : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B))
    (j : Spec (CommRingCat.of B) ⟶ X) (j' : Spec (CommRingCat.of B') ⟶ X)
    (hw : w ≫ j = j') :
    directImageReindex w j j' hw =
      R[j].map ((derivedAdjunction w).homEquiv _ _
        (isSchemeAffinePullSingle w (-1) (affineUnitFrame w))) ≫
        (derivedPushforwardCompIso j' w j hw).inv.app _ :=
  (rfl)

/-- The structure-sheaf frame of the composite `w ≫ k` is the composite of the frame of `k`
pulled back along `w` and the affine unit frame of `w`. -/
theorem structureSheafFrame_comp {Z : Scheme.{u}} {B B' : Type u} [CommRing B] [CommRing B']
    (w : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B))
    (k : Spec (CommRingCat.of B) ⟶ Z) :
    ((Scheme.Modules.pullbackComp w k).app
        (SheafOfModules.unit Z.ringCatSheaf)).symm ≪≫
        (pullback w).mapIso (structureSheafFrame k) ≪≫ affineUnitFrame w =
      structureSheafFrame (w ≫ k) := by
  simp only [structureSheafFrame, affineUnitFrame]
  set A := ((Scheme.Modules.pullbackComp w k).app
    (SheafOfModules.unit Z.ringCatSheaf)).symm
  set P := Scheme.Modules.pullbackObjUnitIso k
  set Q := Scheme.Modules.pullbackObjUnitIso w
  set P' := Scheme.Modules.pullbackObjUnitIso (w ≫ k)
  set e := tildeSelf.symm ≪≫ (tilde.functor (CommRingCat.of B)).mapIso
    (ULift.moduleEquiv.toModuleIso :
      ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).symm
  set e' := tildeSelf.symm ≪≫ (tilde.functor (CommRingCat.of B')).mapIso
    (ULift.moduleEquiv.toModuleIso :
      ModuleCat.of B' (ULift.{u} B') ≅ ModuleCat.of B' B').symm
  have hA : A ≪≫ (pullback w).mapIso P ≪≫ Q = P' := by
    apply Iso.ext
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    exact AlgebraicGeometry.Scheme.Modules.pullbackObjUnitIso_comp w k
  have hgroup : ∀ {X Y : Scheme.{u}} (F : X.Modules ⥤ Y.Modules) {A₀ B₀ : X.Modules}
      {C₀ : Y.Modules} (e₀ : A₀ ≅ B₀) (g : F.obj A₀ ≅ C₀),
      F.mapIso e₀ ≪≫ F.mapIso e₀.symm ≪≫ g = g := by
    intro X Y F A₀ B₀ C₀ e₀ g
    rw [Functor.mapIso_symm F e₀]
    exact Iso.self_symm_id_assoc (F.mapIso e₀) g
  rw [Functor.mapIso_trans]
  change A ≪≫ ((pullback w).mapIso P ≪≫ (pullback w).mapIso e) ≪≫
      (pullback w).mapIso e.symm ≪≫ Q ≪≫ e' = P' ≪≫ e'
  simp only [Iso.trans_assoc]
  rw [hgroup (pullback w) e (Q ≪≫ e')]
  calc
    A ≪≫ (pullback w).mapIso P ≪≫ Q ≪≫ e'
        = (A ≪≫ (pullback w).mapIso P ≪≫ Q) ≪≫ e' := by
          apply Iso.ext
          simp only [Iso.trans_hom, Category.assoc]
    _ = P' ≪≫ e' := by rw [hA]

end HodgeAtoms
