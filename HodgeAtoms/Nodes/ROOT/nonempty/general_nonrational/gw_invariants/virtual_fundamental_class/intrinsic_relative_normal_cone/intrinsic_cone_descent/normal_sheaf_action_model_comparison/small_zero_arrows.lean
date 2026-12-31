module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_section_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_zero
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_zero_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_section_base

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


set_option quotPrecheck false in
local notation "M(" z ", " r ")" =>
  (⟨(z).base, (A((z).base, r)).obj (z).fiber⟩ : N.toSchPseudofunctor.CoGrothendieck)
set_option quotPrecheck false in
local notation "V(" z ", " r ")" =>
  (⟨((nM).obj z).base, (L.scalar ((nM).obj z).base r).obj ((nM).obj z).fiber⟩ :
    P.CoGrothendieck)
set_option quotPrecheck false in
local notation "arrow(" f ", " r ", " x ", " y ")" =>
  (show M(x, (f).base.appTop r) ⟶ M(y, r) from
    ⟨(f).base, (A((x).base, (f).base.appTop r)).map (f).fiber ≫
      scalarActionPullbackAt π b D.α (f).base r
        (scalarSectionRestrictionIso X N π b (f).base r) (y).fiber⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The linear zero lifts to vertical arrows over the specified zero cell. -/
theorem normalSmallZeroArrows (K : NormalScalarSections D)
    (hE : E.FullyFaithful) :
    ∃ o : ∀ z : N.toSchPseudofunctor.CoGrothendieck, M(z, 0) ⟶ CG(π ≫ D.z).obj z,
      (∀ z, (o z).base = 𝟙 z.base) ∧
      (∀ z, CG(π).map (o z) ≫ (ι X.toSchPseudofunctor z.base).map
        ((D.zOver.hom.as.app ⟨op z.base⟩).toNatTrans.app ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)) =
        (ι X.toSchPseudofunctor z.base).map (scalarOverAt π b D.α D.over z.base 0 z.fiber)) ∧
      ∀ z, (K.c z 0).hom ≫ eqToHom (congrArg (fun a => V(z, a)) (map_zero (D.s z))) ≫
          (ι P ((nM).obj z).base).map
            ((L.scalarZero ((nM).obj z).base).hom.app ((nM).obj z).fiber) =
        (nM).map (o z) ≫ (K.z0 z).hom := by
  let _ := totalStackComparison_isEquivalence P
  let e (z : N.toSchPseudofunctor.CoGrothendieck) :=
    K.c z 0 ≪≫ eqToIso (congrArg (fun a => V(z, a)) (map_zero (D.s z))) ≪≫
      (ι P ((nM).obj z).base).mapIso ((L.scalarZero ((nM).obj z).base).app ((nM).obj z).fiber)
  let o (z : N.toSchPseudofunctor.CoGrothendieck) : M(z, 0) ⟶ CG(π ≫ D.z).obj z :=
    (nM).preimage ((e z).hom ≫ (K.z0 z).inv)
  have ho (z : N.toSchPseudofunctor.CoGrothendieck) :
      (e z).hom = (nM).map (o z) ≫ (K.z0 z).hom := by
    dsimp only [o]
    rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hp (z : N.toSchPseudofunctor.CoGrothendieck) : CG(π).map (o z) ≫ (ι X.toSchPseudofunctor z.base).map
        ((D.zOver.hom.as.app ⟨op z.base⟩).toNatTrans.app ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)) =
        (ι X.toSchPseudofunctor z.base).map (scalarOverAt π b D.α D.over z.base 0 z.fiber) := by
    have hb : pr(P).map (e z).hom = pr(P).map (K.c z 0).hom := by
      simp only [e, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, eqToIso.hom,
        Functor.map_comp, eqToHom_map]
      change _ ≫ eqToHom rfl ≫ 𝟙 _ = _
      rw [eqToHom_refl, Category.id_comp, Category.comp_id]
    have hn := (eqToIso D.hn).hom.naturality (o z)
    change pr(P).map ((nM).map (o z)) ≫ (eqToIso D.hn).hom.app (CG(D.z).obj (CG(π).obj z)) =
      (eqToIso D.hn).hom.app M(z, 0) ≫ E.map (CG(π).map (o z)) at hn
    apply hE.map_injective
    rw [Functor.map_comp]
    apply (cancel_epi ((eqToIso D.hn).hom.app M(z, 0))).mp
    rw [← Category.assoc, ← hn, Category.assoc, ← normalSmallZeroBase K z,
      ← normalSmallSectionBase K z 0, ← hb, ← Category.assoc, ← Functor.map_comp, ← ho]
  refine ⟨o, ?_, hp, ho⟩
  intro z
  have hv := congrArg (fun f => (pr(X.toSchPseudofunctor)).map f) (hp z)
  change (o z).base ≫ 𝟙 z.base = 𝟙 z.base at hv
  exact (Category.comp_id _).symm.trans hv

end HodgeAtoms.Stack
