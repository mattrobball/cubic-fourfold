module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_act
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_section
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (St A).obj ⟨op S⟩
local notation "pt(" e "," S "," x ")" => ((e).hom.as.app ⟨op S⟩).toNatTrans.app x
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "U(" T ")" => twoFibreProductStack (PrestableTheory.p T) (PrestableTheory.q T)

open CategoryTheory.Bicategory MonoidalCategory
local notation "pr[" G "," Z "]" => groupSchemeActionProjectionPseudofunctor G Z
local notation "GP(" G "," Z ")" => (groupSchemeActionProduct G Z).X
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "YS(" Y ")" => (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y), schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver (Spec (.of ℂ)))

/-- A relation between universal evaluations on corresponding points
of two curves also holds between their values on any section. -/
theorem bigJFixed_prefix_pair {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n : ℕ}
    {T : PrestableTheory Y n β} (m : T.CurveModel) (S : Scheme.{0})
    (x x' : ob(M(Y,n,β).X,S)) (u : (ap(T.p,S)).obj x' ⟶ (ap(T.p,S)).obj x)
    (R : (yoneda.obj S ⟶ yoneda.obj Y.scheme) → (yoneda.obj S ⟶ yoneda.obj Y.scheme) → Prop)
    {d : ob(T.B,S)} (b : (ap(T.p,S)).obj x ⟶ d) (r : SplitEpi (m.family d).space.hom)
    (h : ∀ (v : ob(T.C,S)) (i : (ap(T.p,S)).obj x ≅ (ap(T.q,S)).obj v),
      ∃ j : (ap(T.p,S)).obj x' ≅ (ap(T.q,S)).obj v, j.hom = u ≫ i.hom ∧
        R (yoneda.map ((ap(T.theory.F,S)).obj ⟨x,v,i⟩).down.as)
          (yoneda.map ((ap(T.theory.F,S)).obj ⟨x',v,j⟩).down.as)) :
    R (r.section_.hom ≫ m.domainValue x b) (r.section_.hom ≫ m.domainValue x' (u ≫ b)) := by
  have := T.B.isGroupoid S
  obtain ⟨v,f,hf⟩ := bigJFixed_prefix_section m.toCurveStackModel S d r
  let i := asIso b ≪≫ f.symm
  obtain ⟨j,hj,hR⟩ := h v i
  have be : i.hom ≫ f.hom = b := by
    change (b ≫ f.inv) ≫ f.hom = b
    rw [Category.assoc, Iso.inv_hom_id,Category.comp_id]
  have he := bigJFixed_prefix_at m S ⟨x,v,i⟩ b f.hom r hf be
  have he' := bigJFixed_prefix_at m S ⟨x',v,j⟩ (u ≫ b) f.hom r hf
    (show j.hom ≫ f.hom = u ≫ b by erw [hj, Category.assoc, be])
  erw [he,he']
  exact hR
end HodgeAtoms.Stack
