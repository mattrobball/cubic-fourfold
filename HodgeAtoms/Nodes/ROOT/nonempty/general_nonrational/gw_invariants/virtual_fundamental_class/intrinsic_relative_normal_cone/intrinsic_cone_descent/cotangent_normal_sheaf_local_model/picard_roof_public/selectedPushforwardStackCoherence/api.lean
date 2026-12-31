module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientRoofPrecomp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence

public noncomputable section
open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [SmallCategory C] (J : GrothendieckTopology C) (V : C)
    [∀ W : Over V, HasWeakSheafify ((J.over V).over W) (Type 1)]
    [∀ W : Over V, ((J.over V).over W).WEqualsLocallyBijective (Type 1)]

set_option quotPrecheck false in
local notation "Arr" => Arrow (Sheaf (J.over V) AddCommGrpCat.{1})
local notation "Q(" a ")" => abelianQuotientStack (J.over V) (Arrow.left a) (Arrow.right a) (Arrow.hom a)
set_option quotPrecheck false in
local notation "push(" f ")" => (additiveQuotientPushforward (J.over V) f).toStrongTrans
set_option quotPrecheck false in
local notation "D" => (cochainDoubleFunctor (Sheaf (J.over V) AddCommGrpCat.{1}) 0 ⋙ DerivedCategory.Q)

/-- The selected transformation of a square is the underlying additive pushforward. -/
theorem selectedPushforwardStackCoherence_arrow {a b : Arr} (s : a ⟶ b) :
    selectedPushforwardStackCoherence J V a.hom b.hom s.left s.right s.w.symm = push(s) :=
  (additiveQuotientPushforward_spec (J.over V) s).1.symm

/-- A square between the sources of two roofs, commuting with the derived
fractions, identifies the induced quotient stack maps. -/
theorem quotientRoofAfterPush
    [HasWeakSheafify (J.over V) AddCommGrpCat.{1}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasDerivedCategory.{2} (Sheaf (J.over V) AddCommGrpCat.{1})]
    {a b x y z : Arr} (l : x ⟶ a) (r : x ⟶ b) (s : y ⟶ a) (l' : z ⟶ y) (r' : z ⟶ b)
    (hl : IsIso ((D).map l)) (hl' : IsIso ((D).map l'))
    (c : Q(a) ⟶ Q(b)) (c' : Q(y) ⟶ Q(b))
    (hc : Nonempty (push(l) ≫ c ≅ push(r))) (hc' : Nonempty (push(l') ≫ c' ≅ push(r')))
    (h : (D).map s ≫ inv ((D).map l) ≫ (D).map r = inv ((D).map l') ≫ (D).map r') :
    Nonempty (selectedPushforwardStackCoherence J V y.hom a.hom s.left s.right s.w.symm ≫ c ≅ c') := by
  rw [selectedPushforwardStackCoherence_arrow]
  obtain ⟨t, p, q, hp, hq, e⟩ := quotientRoofPrecomp (J.over V) l r s hl c hc
  have H : inv ((D).map p) ≫ (D).map q = inv ((D).map l') ≫ (D).map r' := by
    rw [← hq, IsIso.inv_hom_id_assoc, h]
  exact quotientRoofComparisonIso (J.over V) p q l' r' hp hl' H
    (additiveQuotientPushforward_spec _ p) (additiveQuotientPushforward_spec _ q)
    (additiveQuotientPushforward_spec _ l') (additiveQuotientPushforward_spec _ r') _ _ e hc'

end HodgeAtoms.Stack.CotangentLocal
