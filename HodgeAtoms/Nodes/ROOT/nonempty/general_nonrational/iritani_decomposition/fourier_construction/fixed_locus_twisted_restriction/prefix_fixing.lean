module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_faithful
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.point_cell
public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (StackInGroupoids.toSchPseudofunctor A).obj ⟨op S⟩
local notation "pt(" e "," S "," x ")" => ((e).hom.as.app ⟨op S⟩).toNatTrans.app x

/-- Equality of the two target values on the identified domain is
equivalent to a stable-map isomorphism with the specified domain cell. -/
theorem bigJFixed_prefix_fixing {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n : ℕ}
    {T : PrestableTheory Y n β} (m : T.CurveModel) {Q : StackInGroupoids.{0}}
    (a b : St Q ⟶ St M(Y,n,β).X) {d : St Q ⟶ St T.B}
    (u : a ≫ T.p ≅ d) (v : b ≫ T.p ≅ d) :
    (∀ (S : Scheme.{0}) (x : ob(Q,S)),
      m.domainValue ((ap(a,S)).obj x) (pt(u,S,x)) = m.domainValue ((ap(b,S)).obj x) (pt(v,S,x))) ↔
    ∃ e : a ≅ b, whiskerRightIso e T.p ≪≫ v = u := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := faithfulPointCellLift a b T.p (u ≪≫ v.symm)
      (fun V => PrestableTheory.p_faithful m V.as.unop) (by
        rintro ⟨S⟩ x
        obtain ⟨f,hf⟩ := (m.domainValue_lift _ _).mp (h S.unop x)
        refine ⟨f,?_⟩
        change _ = pt(u,S.unop,x) ≫ cellAt v.inv ⟨S⟩ x
        have hv : pt(v,S.unop,x) ≫ cellAt v.inv ⟨S⟩ x = 𝟙 _ :=
          congrArg (fun k => cellAt k ⟨S⟩ x) v.hom_inv_id
        erw [← hf, Category.assoc, hv, Category.comp_id])
    exact ⟨e,by rw [he]; simp⟩
  · rintro ⟨e,he⟩ S x
    apply (m.domainValue_lift _ _).mpr
    exact ⟨pt(e,S,x),congrArg (fun k => pt(k,S,x)) he⟩
end HodgeAtoms.Stack
