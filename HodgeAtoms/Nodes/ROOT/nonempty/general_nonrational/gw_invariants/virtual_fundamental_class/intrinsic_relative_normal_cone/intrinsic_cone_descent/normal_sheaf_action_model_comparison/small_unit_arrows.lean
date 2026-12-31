module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_section_base
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "R(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj
set_option quotPrecheck false in
local notation "CG(" a ")" => Pseudofunctor.CoGrothendieck.map a
set_option quotPrecheck false in
local notation "pr(" P ")" => Pseudofunctor.CoGrothendieck.forget P

variable {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (b : StackInGroupoids.Hom X (schemeStack Base))
    {F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((pr(F)).op ⋙ R(Base))}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
    (h : m.functor ⋙ CG(totalStackProj P) = CG(π) ⋙ E)

set_option quotPrecheck false in
local notation "nM" => (m.functor ⋙ totalStackComparison P)
variable {π b L E m h} {D : NormalScalarDiagram π b L E m h}

set_option quotPrecheck false in
local notation "A(" T ", " s ")" =>
  (scalarSectionOnTest π b T s ⋙ (D.α.app ⟨op T⟩).toFunctor)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse linear unit lifts on each object to a vertical arrow whose projected composite with the action cell is the identity. -/
theorem normalSmallUnitArrows (K : NormalScalarSections D)
    (hE : E.FullyFaithful) :
    ∃ u : ∀ z : N.toSchPseudofunctor.CoGrothendieck, z ⟶
      (⟨z.base, (A(z.base, 1)).obj z.fiber⟩ : N.toSchPseudofunctor.CoGrothendieck),
      (∀ z, (u z).base = 𝟙 z.base) ∧
      (∀ z, CG(π).map (u z) ≫ (ι X.toSchPseudofunctor z.base).map
          (scalarOverAt π b D.α D.over z.base 1 z.fiber) = 𝟙 _) ∧
      ∀ z, let y := (nM).obj z
           let scaled (r : R(Base).obj (op y.base.base)) : P.CoGrothendieck :=
             ⟨y.base, (L.scalar y.base r).obj y.fiber⟩
           (nM).map (u z) ≫ (K.c z 1).hom ≫
             eqToHom (congrArg scaled (map_one (D.s z))) ≫
               (ι P y.base).map ((L.scalarOne y.base).hom.app y.fiber) = 𝟙 y := by
  let _ := totalStackComparison_isEquivalence P

  let one (z : N.toSchPseudofunctor.CoGrothendieck) : N.toSchPseudofunctor.CoGrothendieck := ⟨z.base, (A(z.base, 1)).obj z.fiber⟩
  let scaled (z : N.toSchPseudofunctor.CoGrothendieck) (r : R(Base).obj (op ((nM).obj z).base.base)) : P.CoGrothendieck :=
    ⟨((nM).obj z).base, (L.scalar ((nM).obj z).base r).obj ((nM).obj z).fiber⟩
  let e (z : N.toSchPseudofunctor.CoGrothendieck) : (nM).obj (one z) ≅ (nM).obj z :=
    K.c z 1 ≪≫ eqToIso (congrArg (scaled z) (map_one (D.s z))) ≪≫
      (ι P ((nM).obj z).base).mapIso ((L.scalarOne ((nM).obj z).base).app ((nM).obj z).fiber)
  let u (z : N.toSchPseudofunctor.CoGrothendieck) : z ⟶ one z := (nM).preimage (e z).inv
  have hu (z : N.toSchPseudofunctor.CoGrothendieck) : (nM).map (u z) ≫ (e z).hom = 𝟙 _ := by
    dsimp only [u]
    rw [Functor.map_preimage, Iso.inv_hom_id]
  have hp (z : N.toSchPseudofunctor.CoGrothendieck) : CG(π).map (u z) ≫ (ι X.toSchPseudofunctor z.base).map
      (scalarOverAt π b D.α D.over z.base 1 z.fiber) = 𝟙 _ := by
    have hb : pr(P).map (e z).hom = pr(P).map (K.c z 1).hom := by
      simp only [e, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, eqToIso.hom,
        Functor.map_comp, eqToHom_map]
      change _ ≫ eqToHom rfl ≫ 𝟙 _ = _
      rw [eqToHom_refl, Category.id_comp, Category.comp_id]
    have hn := (eqToIso D.hn).hom.naturality (u z)
    change pr(P).map ((nM).map (u z)) ≫ (eqToIso D.hn).hom.app (one z) =
      (eqToIso D.hn).hom.app z ≫ E.map (CG(π).map (u z)) at hn
    apply hE.map_injective
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    apply (cancel_epi ((eqToIso D.hn).hom.app z)).mp
    rw [← Category.assoc, ← hn, Category.assoc, ← normalSmallSectionBase K z 1, ← hb,
      ← Category.assoc, ← Functor.map_comp, hu, CategoryTheory.Functor.map_id]
    exact (Category.id_comp ((eqToIso D.hn).hom.app z)).trans (Category.comp_id _).symm
  refine ⟨u, ?_, hp, hu⟩
  intro z
  have hv := congrArg (fun f => (pr(X.toSchPseudofunctor)).map f) (hp z)
  change (u z).base ≫ 𝟙 z.base = 𝟙 z.base at hv
  exact (Category.comp_id _).symm.trans hv

end HodgeAtoms.Stack
