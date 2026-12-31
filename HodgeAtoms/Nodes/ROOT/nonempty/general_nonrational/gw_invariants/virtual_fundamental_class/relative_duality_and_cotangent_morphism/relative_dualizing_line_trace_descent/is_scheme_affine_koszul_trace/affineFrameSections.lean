module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineSections
import StacksFrontier.AlgebraicGeometry.SectionsColimit.PullbackComp

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback pushforward)
open Stacks.AlgebraicGeometry.SectionsColimit

namespace HodgeAtoms

universe u

/-- Sections of a composite of maps of sheaves. -/
theorem specSections_comp {A : CommRingCat.{u}} {M N Q : (Spec A).Modules} (p : M ⟶ N)
    (q : N ⟶ Q) (x : moduleSpecΓFunctor.obj M) :
    (moduleSpecΓFunctor.map (p ≫ q)).hom x =
      (moduleSpecΓFunctor.map q).hom ((moduleSpecΓFunctor.map p).hom x) := by
  rw [Functor.map_comp]
  rfl

/-- Sections of a composite of two maps of sheaves, followed step by step. -/
theorem specSections_comp_two {A : CommRingCat.{u}} {M N Q : (Spec A).Modules} (p : M ⟶ N)
    (q : N ⟶ Q) (x : moduleSpecΓFunctor.obj M) {y : moduleSpecΓFunctor.obj N}
    {z : moduleSpecΓFunctor.obj Q} (h : (moduleSpecΓFunctor.map p).hom x = y)
    (h' : (moduleSpecΓFunctor.map q).hom y = z) : (moduleSpecΓFunctor.map (p ≫ q)).hom x = z := by
  subst h h'
  exact specSections_comp p q x

/-- Sections of a composite of three maps of sheaves, followed step by step. -/
theorem specSections_comp_three {A : CommRingCat.{u}} {M N Q S : (Spec A).Modules} (p : M ⟶ N)
    (q : N ⟶ Q) (r : Q ⟶ S) (x : moduleSpecΓFunctor.obj M) {y : moduleSpecΓFunctor.obj N}
    {z : moduleSpecΓFunctor.obj Q} {t : moduleSpecΓFunctor.obj S}
    (h : (moduleSpecΓFunctor.map p).hom x = y) (h' : (moduleSpecΓFunctor.map q).hom y = z)
    (h'' : (moduleSpecΓFunctor.map r).hom z = t) :
    (moduleSpecΓFunctor.map (p ≫ q ≫ r)).hom x = t :=
  specSections_comp_two _ _ _ h (specSections_comp_two _ _ _ h' h'')

/-- An isomorphism of sheaves followed by its inverse fixes every section. -/
theorem specSections_hom_inv {A : CommRingCat.{u}} {M N : (Spec A).Modules} (e : M ≅ N)
    (x : moduleSpecΓFunctor.obj M) :
    (moduleSpecΓFunctor.map e.inv).hom ((moduleSpecΓFunctor.map e.hom).hom x) = x := by
  rw [← specSections_comp, e.hom_inv_id, CategoryTheory.Functor.map_id]
  rfl

/-- The frame `affineUnitFrame` sends the pulled back section of a function to its image. -/
theorem affineUnitFrame_section {B B' : Type u} [CommRing B] [CommRing B'] (ψ : B →+* B')
    (b : ULift.{u} B) :
    (moduleSpecΓFunctor.map (affineUnitFrame (Spec.map (CommRingCat.ofHom ψ))).hom).hom
      ((moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (CommRingCat.ofHom ψ))).unit.app _)).hom
          (((tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app (ModuleCat.of B (ULift.{u} B))).hom b)) =
      ((tilde.toTildeΓNatIso (R := CommRingCat.of B')).hom.app (ModuleCat.of B' (ULift.{u} B'))).hom (ULift.up (ψ b.down)) := by
  let v : ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B := ULift.moduleEquiv.toModuleIso
  let v' : ModuleCat.of B' (ULift.{u} B') ≅ ModuleCat.of B' B' := ULift.moduleEquiv.toModuleIso
  let g := Spec.map (CommRingCat.ofHom ψ)
  have hF : (affineUnitFrame g).hom = (pullback g).map ((tilde.functor (CommRingCat.of B)).map v.hom ≫
      (tildeSelf (R := CommRingCat.of B)).hom) ≫ (Scheme.Modules.pullbackObjUnitIso g).hom ≫
        (tildeSelf (R := CommRingCat.of B')).inv ≫ (tilde.functor (CommRingCat.of B')).map v'.inv := by
    rw [affineUnitFrame_eq]
    rfl
  have h2 := moduleSpecΓ_map_tilde_map_apply (A := CommRingCat.of B) v.hom b
  have h3 := pullbackObjUnitIso_section (CommRingCat.ofHom ψ) b.down
  have h4 := moduleSpecΓ_map_tilde_map_apply (A := CommRingCat.of B') v'.inv (ψ b.down)
  refine (congr(ModuleCat.Hom.hom (moduleSpecΓFunctor.map $hF) _)).trans ?_
  refine specSections_comp_three _ _ _ _
    ((moduleSpecΓ_map_pullback_map_unit_apply g _ _).trans
      (congrArg (moduleSpecΓFunctor.map _).hom (specSections_comp_two _ _ _ h2 rfl))) h3 ?_
  exact specSections_comp_two _ _ _ (specSections_hom_inv tildeSelf _) h4

end HodgeAtoms
