module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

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

open Pseudofunctor.CoGrothendieck (map)

set_option quotPrecheck false in
local notation "nM" => (m.functor ⋙ totalStackComparison P)
variable {π b L E m h} {D : NormalScalarDiagram π b L E m h}

set_option quotPrecheck false in
local notation "A(" T ", " s ")" =>
  (scalarSectionOnTest π b T s ⋙ (D.α.app ⟨op T⟩).toFunctor)

set_option backward.isDefEq.respectTransparency false in
/-- The zero and restriction comparison equations for the assembled action. -/
theorem normalSmallActionLaws (K : NormalScalarSections D)
    (u : ∀ T : Scheme.{0}, 𝟭 (N.toSchPseudofunctor.obj ⟨op T⟩) ≅ A(T, 1))
    (o : ∀ T : Scheme.{0}, A(T, 0) ≅
      (π.app ⟨op T⟩).toFunctor ⋙ (D.z.app ⟨op T⟩).toFunctor)
    (ho : (∀ z : N.toSchPseudofunctor.CoGrothendieck,
    let y := (nM).obj z
    letI := L.monoidal y.base
    let IN := Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor z.base
    let IP := Pseudofunctor.CoGrothendieck.ι P y.base
    let scaled (a : (pr(F).op ⋙ R(Base)).obj (op y.base)) : P.CoGrothendieck :=
      ⟨y.base, (L.scalar y.base a).obj y.fiber⟩
    ∃ h0 : D.s z 0 = 0,
      (K.c z 0).hom ≫ eqToHom (congrArg scaled h0) ≫
          IP.map ((L.scalarZero y.base).hom.app y.fiber) =
        (nM).map (IN.map ((o z.base).hom.app z.fiber)) ≫
          (K.z0 z).hom))
    (a : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)), A(T, s * t) ≅ A(T, t) ⋙ A(T, s))
    (H : coherentComparisons X N π b D.z D.zOver D.α D.over u o a
      (fun f s => scalarSectionRestrictionIso X N π b f s)) :
  let act : PointedContractingA1Action X N π b :=
    { zeroSection := D.z
      zeroSection_over := D.zOver
      action := D.α
      action_over := D.over
      unitIso := u
      zeroIso := o
      assocIso := a
      restrictSection := fun f s => scalarSectionRestrictionIso X N π b f s
      coherence := H }
  normalGlobalScalarCoherence act L nM (fun z r => D.s z r) (fun z s => K.c z s) (fun z => K.z0 z) := by
  intro act
  · refine (normalGlobalScalarCoherence_iff act L nM (fun z r => D.s z r) (fun z s => K.c z s) (fun z => K.z0 z)).mpr ⟨ho, ?_⟩
    intro x y f s
    refine ⟨D.res f s, ?_⟩
    refine Eq.trans ?_ (K.natural f s)
    exact congrArg (fun g => (nM).map g ≫ (K.c y s).hom)
      (normalActionScaledArrow_apply act f s)

end HodgeAtoms.Stack
