module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.induced_quotient_scalar_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.induced_quotient_scalar_action.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.induced_quotient_scalar_action.clauses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionClauses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.single_side_slice_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.fibOverMap

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge
attribute [local instance] instSheafify
attribute [local instance] instLocallyBijective

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

/-- Restriction of included fibre objects, as a natural isomorphism. -/
private def pullFibre {T T' : Over X} (f : T' ⟶ T) :
    S.fibFunctor T ⋙ (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor ≅
      (S.Q.map f.op.toLoc).toFunctor ⋙ S.fibFunctor T' :=
  NatIso.ofComponents (fun x => eqToIso (S.pull_obj_fibOver f x)) (fun {x y} u => by
    change (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.map ((S.fibFunctor T).map u) ≫
        eqToHom (S.pull_obj_fibOver f y) =
      eqToHom (S.pull_obj_fibOver f x) ≫
        (S.fibFunctor T').map ((S.Q.map f.op.toLoc).toFunctor.map u)
    rw [S.pull_map_fibOver f u]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])

/-- The component at `x` of the composite that contracts the scalar zero pushforward to a
constant functor, when the scaling functor commutes with the inclusion on the nose. -/
private lemma contract_hom_app {C D : Type*} [Category C] [Category D] {s : C ⥤ C}
    {G : C ⥤ D} {P : D ⥤ D} (h : s ⋙ G = G ⋙ P) {z : C}
    (e : s ≅ (Functor.const C).obj z) (x : C) (h' : P.obj (G.obj x) = G.obj (s.obj x)) :
    ((eqToIso h).symm ≪≫ Functor.isoWhiskerRight e G ≪≫ Functor.constComp C z G).hom.app x =
      eqToHom h' ≫ G.map (e.hom.app x) := by
  simp

/-- The composite comparing restriction followed by pushforward with pushforward followed by
restriction, when the inclusions commute with restriction on the nose. -/
private lemma restrict_whisker_hom_app {C D C' D' : Type*} [Category C] [Category D]
    [Category C'] [Category D'] {i : C ⥤ D} {j : C' ⥤ D'} {u : C ⥤ C'} {p : D ⥤ D'}
    (n : i ⋙ p ≅ u ⋙ j) {s : C ⥤ C} {P : D ⥤ D} (h : s ⋙ i = i ⋙ P) {s' : C' ⥤ C'}
    {P' : D' ⥤ D'} (h' : s' ⋙ j = j ⋙ P') (R : u ⋙ s' ≅ s ⋙ u) (x : C)
    (on : ∀ y : C, p.obj (i.obj y) = j.obj (u.obj y)) (hn : ∀ y, n.hom.app y = eqToHom (on y))
    (a : P'.obj (p.obj (i.obj x)) = j.obj (s'.obj (u.obj x)))
    (b : j.obj (u.obj (s.obj x)) = p.obj (P.obj (i.obj x))) :
    (Functor.isoWhiskerRight n P' ≪≫ Functor.isoWhiskerLeft u (eqToIso h').symm ≪≫
        Functor.isoWhiskerRight R j ≪≫ Functor.isoWhiskerLeft s n.symm ≪≫
        Functor.isoWhiskerRight (eqToIso h) p).hom.app x =
      eqToHom a ≫ j.map (R.hom.app x) ≫ eqToHom b := by
  have hni : ∀ y, n.inv.app y = eqToHom (on y).symm := fun y => by
    rw [← cancel_epi (n.hom.app y), Iso.hom_inv_id_app, hn, eqToHom_trans, eqToHom_refl]
  simp [hn, eqToHom_map]
  erw [hni, eqToHom_trans]

private lemma restrict_eqToHom {C D E E' : Type*} [Category C] [Category D] [Category E]
    [Category E'] {G : E ⥤ E'} {F : C ⥤ E} {F₂ : D ⥤ E'} {u : C ⥤ D} {Q : C ⥤ C}
    {Q₂ : D ⥤ D} {N : E ⥤ E} {M : E' ⥤ E'}
    {p : ∀ x : C, M.obj (G.obj (F.obj x)) ⟶ G.obj (N.obj (F.obj x))}
    {K : F ⋙ N ≅ Q ⋙ F} {K₂ : F₂ ⋙ M ≅ Q₂ ⋙ F₂} {R : u ⋙ Q₂ ≅ Q ⋙ u} (π : F ⋙ G ≅ u ⋙ F₂)
    (e : ∀ x : C, G.obj (F.obj x) = F₂.obj (u.obj x)) (hπ : ∀ y, π.hom.app y = eqToHom (e y))
    (h : ∀ x : C, p x ≫ G.map (K.hom.app x) ≫ eqToHom (e (Q.obj x)) =
      M.map (eqToHom (e x)) ≫ K₂.hom.app (u.obj x) ≫ F₂.map (R.hom.app x)) (x : C) :
    p x ≫ G.map (K.hom.app x) ≫ π.hom.app (Q.obj x) =
      M.map (π.hom.app x) ≫ K₂.hom.app (u.obj x) ≫ F₂.map (R.hom.app x) := by
  rw [hπ, hπ]
  exact h x

private lemma isInduced_scales :
    IsInducedQuotientScalarActionScales S.eA S.eB S.scaleA S.scaleB :=
  IsInducedQuotientScalarActionScales_of _ _ _ _ fun T r =>
    ⟨fun L x => linearFormsSliceScale_eval S.eA S.addA T r L x,
      fun L x => linearFormsSliceScale_eval S.eB S.addB T r L x⟩

private lemma isInduced_unit : IsInducedQuotientScalarActionUnit S.incl S.quotientAction S.fibFunctor
      S.scaleA S.scaleB S.scaleComm S.scaleQ S.scaleQ_comp_incl S.quotientCompare :=
  IsInducedQuotientScalarActionUnit_of _ _ _ _ _ _ _ _ _ fun T => ⟨S.scalePush_one_eq T, S.scaleQUnitIso T,
    S.scaleQUnitIso_whisker T, S.quotientAction_unitIso_app T⟩

private lemma isInduced_mul : IsInducedQuotientScalarActionMul S.incl S.quotientAction S.fibFunctor
      S.scaleA S.scaleB S.scaleComm S.scaleQ S.scaleQ_comp_incl S.quotientCompare :=
  IsInducedQuotientScalarActionMul_of _ _ _ _ _ _ _ _ _ fun T r t => ⟨S.scalePush_mul_eq T r t, S.scaleQMulIso T r t,
    S.scaleQMulIso_whisker T r t, S.quotientAction_assocIso_app T r t⟩

private lemma isInduced_zero : IsInducedQuotientScalarActionZero S.incl S.Q₀_isGroupoid S.Q₀_isStack S.quotientAction
      S.scaleA S.scaleB S.scaleComm S.scaleQ S.scaleQ_comp_incl S.quotientCompare := by
  refine IsInducedQuotientScalarActionZero_of _ _ _ _ _ _ _ _ _ _ ?_
  refine fun T => ?_
  refine ⟨S.zeroQuotObj T, S.zeroQuotObjTriv T, S.scaleQZeroIso T,
    S.quotientAction_zeroSectionIso T, ?_, ?_⟩
  · refine fun x W y => ?_
    intro ambientZero
    have key : ambientZero.hom.app x =
        eqToHom rfl ≫ (S.incl.app ⟨op T⟩).toFunctor.map ((S.scaleQZeroIso T).hom.app x) :=
      contract_hom_app (S.scaleQ_comp_incl T 0) (S.scaleQZeroIso T) x rfl
    rw [key, eqToHom_refl, Category.id_comp]
    exact S.scaleQZeroIso_hom_gen T x W y
  · exact fun x => S.quotientAction_zeroIso_app T x


private lemma isInduced_restrict : IsInducedQuotientScalarActionRestrict S.incl S.quotientAction S.fibFunctor
      S.scaleA S.scaleB S.scaleComm S.scaleQ S.scaleQ_comp_incl S.quotientCompare := by
  refine IsInducedQuotientScalarActionRestrict_of _ _ _ _ _ _ _ _ _ ?_
  refine fun {T T'} f r => ?_
  refine ⟨S.pullFibre f, S.scaleQRestrictIso f r, ?_, ?_, ?_⟩
  · exact fun x => ⟨S.pull_obj_fibOver f x, rfl⟩
  · refine fun x W y => ?_
    intro ambientRestriction
    have key : ambientRestriction.hom.app x =
        eqToHom rfl ≫ (S.incl.app ⟨op T'⟩).toFunctor.map ((S.scaleQRestrictIso f r).hom.app x) ≫
          eqToHom rfl :=
      restrict_whisker_hom_app (Cat.Hom.toNatIso (S.incl.naturality f.op.toLoc)).symm
        (S.scaleQ_comp_incl T r) (S.scaleQ_comp_incl T' (f.left.appTop r))
        (S.scaleQRestrictIso f r) x (fun _ => rfl) (fun _ => rfl) rfl rfl
    rw [key, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact S.scaleQRestrictIso_hom_gen f r x W y
  · exact restrict_eqToHom (G := (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor)
      (F := S.fibFunctor T) (F₂ := S.fibFunctor T') (u := (S.Q.map f.op.toLoc).toFunctor)
      (Q := S.scaleQ T r) (Q₂ := S.scaleQ T' (f.left.appTop r))
      (K := S.quotientCompare T r) (K₂ := S.quotientCompare T' (f.left.appTop r))
      (R := S.scaleQRestrictIso f r) (S.pullFibre f) (S.pull_obj_fibOver f) (fun _ => rfl)
      (S.quotientAction_restrict_app f r)

/-- The quotient action is induced by scalar pushforward. -/
lemma quotientAction_isInduced :
    @IsInducedQuotientScalarAction X S.Q S.Q_locallySmall S.A S.B S.δ S.incl
      S.V S.I S.eA S.eB (fppfOver_sheafify_and_locallyBijective X).1
      (fppfOver_sheafify_and_locallyBijective X).2 S.Q₀_isGroupoid S.Q₀_isStack
      S.quotientAction := by
  refine IsInducedQuotientScalarAction_of S.incl S.eA S.eB S.Q₀_isGroupoid S.Q₀_isStack S.quotientAction S.scaleA
    S.scaleB S.scaleComm S.isInduced_scales S.scaleQ S.scaleQ_comp_incl S.quotientCompare ?_ ?_ ?_ ?_
  · with_reducible exact S.isInduced_unit
  · with_reducible exact S.isInduced_mul
  · with_reducible exact S.isInduced_zero
  · with_reducible exact S.isInduced_restrict

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
