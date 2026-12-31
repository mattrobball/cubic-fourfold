module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.cone_setup
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.cone_setup

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient


local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

lemma linearForms_map_zero {X : Scheme.{u}} (M : X.Modules) {T T' : Over X} (u : T' ⟶ T) :
    let m (s : (PB T).obj M ⟶ (PB T).obj (UnitModule X)) :
        (PB T').obj M ⟶ (PB T').obj (UnitModule X) :=
      (LinearForms M (UnitModule X)).map u.op s
    m 0 = 0 := by
  intro m
  have h0 : m 0 = m 0 + m 0 := by
    have h := linearForms_map_add M u
      (0 : (PB T).obj M ⟶ (PB T).obj (UnitModule X))
      (0 : (PB T).obj M ⟶ (PB T).obj (UnitModule X))
    simpa only [add_zero] using h
  have h1 := congrArg (· + (-(m 0))) h0.symm
  simpa only [add_assoc, add_neg_cancel, add_zero] using h1

namespace ConeQuotientSetup

lemma eA_hom_app_aOfVec {X : Scheme.{0}} (S : ConeQuotientSetup X) (T : Over X) (v : T ⟶ S.E) :
    S.eA.hom.app (op T) (S.aOfVec T v) = S.tangent.hom.app (op T) v := by
  rw [aOfVec]
  exact Iso.inv_hom_id_app_apply S.eA (op T) _

lemma eB_hom_app_jB {X : Scheme.{0}} (S : ConeQuotientSetup X) (T : Over X) (c : T ⟶ S.H) :
    S.eB.hom.app (op T) (S.jB T c) = S.eval.app (op T) c := by
  rw [jB]
  exact Iso.inv_hom_id_app_apply S.eB (op T) _

lemma A_map_aOfVec {X : Scheme.{0}} (S : ConeQuotientSetup X) {T T' : Over X}
    (p : T' ⟶ T) (v : T ⟶ S.E) :
    S.A.obj.map p.op (S.aOfVec T v) = S.aOfVec T' (p ≫ v) := by
  dsimp only [aOfVec]
  change (S.A.obj ⋙ forget AddCommGrpCat).map p.op
    (S.eA.inv.app (op T) (S.tangent.hom.app (op T) v)) =
    S.eA.inv.app (op T') (S.tangent.hom.app (op T') (p ≫ v))
  rw [← NatTrans.naturality_apply S.eA.inv p.op]
  rw [← NatTrans.naturality_apply S.tangent.hom p.op]
  rfl

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient

end
