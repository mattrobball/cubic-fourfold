module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reindex_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.model_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_stack_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.maps
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "pf(" X ")" => StackInGroupoids.toSchPseudofunctor X
set_option quotPrecheck false
local notation "atPt(" e "," T "," x ")" => ((e).as.app ⟨op T⟩).toNatTrans.app x

/-- Relabelling identifies the two prestable bases and universal curves.
The square carries the chosen point to the original point of the same total space. -/
theorem bigJFixed_nocut_bases {n : ℕ} {B C B₂ C₂ : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    {q₂ : StackInGroupoids.Hom C₂ B₂} {s₂ : StackInGroupoids.Hom B₂ (schemeStack (Spec (.of ℂ)))}
    (m₂ : CurveStackModel n q₂ s₂) (m : CurveStackModel n q s) (σ : Equiv.Perm (Fin n)) :
    ∃ (a : pf(B₂) ⟶ pf(B)) (t : pf(C₂) ⟶ pf(C))
      (ab : a ≫ m.b ≅ m₂.b ≫ markedCurveStackReindex n σ)
      (e : t ≫ (show pf(C) ⟶ pf(B) from q) ≅ (show pf(C₂) ⟶ pf(B₂) from q₂) ≫ a),
      StackInGroupoids.Hom.IsFiberwiseEquiv (X := B₂) (Y := B) a ∧
      StackInGroupoids.Hom.IsFiberwiseEquiv (X := C₂) (Y := C) t ∧
      Nonempty (a ≫ (show pf(B) ⟶ pf(schemeStack (Spec (.of ℂ))) from s) ≅ s₂) ∧
      ∀ (T : Scheme.{0}) (v : C₂.toSchPseudofunctor.obj ⟨op T⟩),
      let y := fib[t,⟨op T⟩].obj v
      let z := fib[q₂,⟨op T⟩].obj v
      (fib[m.c,⟨op T⟩].obj y).val.section_.hom ≫
        (familyHom atPt(m.comm.inv,T,y)).left.hom ≫
        (m.familyMap atPt(e.hom,T,v)).hom ≫
        (familyHom atPt(ab.hom,T,z)).left.hom ≫
        eqToHom (congrArg (fun O => O.left.obj)
          (familyOf_markedCurveStackReindex_space σ (fib[m₂.b,⟨op T⟩].obj z))) =
      (fib[m₂.c,⟨op T⟩].obj v).val.section_.hom ≫
        (familyHom atPt(m₂.comm.inv,T,v)).left.hom := by
  let h := schemeStack (Spec (.of ℂ))
  let r : pf(B) ⟶ pf(h) := s
  let r₂ : pf(B₂) ⟶ pf(h) := s₂
  let p : pf(C) ⟶ pf(B) := q
  let p₂ : pf(C₂) ⟶ pf(B₂) := q₂
  let R := markedCurveStackReindex.{0} n σ
  let U := curvePseudofunctorReindex.{0} n σ
  let π := projection.{0} n
  obtain ⟨a, ⟨ab⟩, ⟨ar⟩⟩ := exists_hom_of_product_over_scheme m.b r m.base_equiv (m₂.b ≫ R) r₂
  obtain ⟨t, ⟨tc⟩, ⟨tr⟩⟩ := exists_hom_of_product_over_scheme m.c (p ≫ r) m.curve_equiv
    (m₂.c ≫ U) (p₂ ≫ r₂)
  let c : p ≫ m.b ≅ m.c ≫ π := m.comm
  let d : p₂ ≫ m₂.b ≅ m₂.c ≫ π := m₂.comm
  let i := curveReindex_projection_iso.{0} n σ
  let w := Bicategory.whiskerLeftIso t c ≪≫ (α_ t m.c π).symm ≪≫
    Bicategory.whiskerRightIso tc π ≪≫ α_ m₂.c U π ≪≫ Bicategory.whiskerLeftIso m₂.c i ≪≫
    (α_ m₂.c π R).symm ≪≫ Bicategory.whiskerRightIso d.symm R ≪≫ α_ p₂ m₂.b R
  obtain ⟨e, he⟩ := exists_iso_of_product_over_scheme m.b r m.base_equiv (t ≫ p) (p₂ ≫ a)
    (α_ t p m.b ≪≫ w ≪≫ Bicategory.whiskerLeftIso p₂ ab.symm ≪≫ (α_ p₂ a m.b).symm)
    ⟨α_ t p r ≪≫ tr ≪≫ Bicategory.whiskerLeftIso p₂ ar.symm ≪≫ (α_ p₂ a r).symm⟩
  refine ⟨a,t,ab,e,?_,?_,⟨ar⟩,?_⟩
  · apply (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr
    intro T
    have hb₀ := m₂.base_equiv ⟨op T⟩
    have := markedCurveStackReindex_app_isEquivalence.{0} n σ T
    let H := fib[R,⟨op T⟩].asEquivalence.prod (𝟭 (pf(h).obj ⟨op T⟩)).asEquivalence
    have hi : (fib[R,⟨op T⟩].prod (𝟭 (pf(h).obj ⟨op T⟩))).IsEquivalence :=
      (inferInstance : H.functor.IsEquivalence)
    exact isEquivalence_app_of_product (m₂.b ≫ R) r₂ m.b r ⟨op T⟩
      (show (fib[m₂.b,⟨op T⟩].prod' fib[r₂,⟨op T⟩] ⋙
        fib[R,⟨op T⟩].prod (𝟭 _)).IsEquivalence from inferInstance) (m.base_equiv _) a ab ar
  · apply (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr
    intro T
    have hc₀ := m₂.curve_equiv ⟨op T⟩
    have := curvePseudofunctorReindex_app_isEquivalence.{0} n σ ⟨op T⟩
    let H := fib[U,⟨op T⟩].asEquivalence.prod (𝟭 (pf(h).obj ⟨op T⟩)).asEquivalence
    have hi : (fib[U,⟨op T⟩].prod (𝟭 (pf(h).obj ⟨op T⟩))).IsEquivalence :=
      (inferInstance : H.functor.IsEquivalence)
    exact isEquivalence_app_of_product (m₂.c ≫ U) (p₂ ≫ r₂) m.c (p ≫ r) ⟨op T⟩
      (show (fib[m₂.c,⟨op T⟩].prod' fib[p₂ ≫ r₂,⟨op T⟩] ⋙
        fib[U,⟨op T⟩].prod (𝟭 _)).IsEquivalence from inferInstance) (m.curve_equiv _) t tc tr
  intro T v y z
  let x := fib[m₂.c,⟨op T⟩].obj v
  have hb : atPt(ab.inv,T,z) ≫ atPt(ab.hom,T,z) = 𝟙 _ :=
    congrArg (fun k => atPt(k,T,z)) ab.inv_hom_id
  have hc : atPt(c.inv,T,y) ≫ atPt(c.hom,T,y) = 𝟙 _ :=
    congrArg (fun k => atPt(k,T,y)) c.inv_hom_id
  have hh : atPt(c.inv,T,y) ≫ fib[m.b,⟨op T⟩].map atPt(e.hom,T,v) ≫ atPt(ab.hom,T,z) =
      fib[π,⟨op T⟩].map atPt(tc.hom,T,v) ≫ atPt(i.hom,T,x) ≫ fib[R,⟨op T⟩].map atPt(d.inv,T,v) := by
    erw [he ⟨op T⟩ v]
    change _ ≫ (𝟙 _ ≫ (atPt(c.hom,T,y) ≫ 𝟙 _ ≫ fib[π,⟨op T⟩].map atPt(tc.hom,T,v) ≫
      𝟙 _ ≫ atPt(i.hom,T,x) ≫ 𝟙 _ ≫ fib[R,⟨op T⟩].map atPt(d.inv,T,v) ≫ 𝟙 _) ≫
      atPt(ab.inv,T,z) ≫ 𝟙 _) ≫ _ = _
    simp only [Category.id_comp, Category.assoc]
    rw [← Category.assoc, hc, Category.id_comp]
    erw [Category.comp_id, Category.comp_id, hb, Category.comp_id]
    rfl
  have hs := bigJFixed_reindex_section σ (T := T) (fib[m.c,⟨op T⟩].obj y) x
    atPt(tc.hom,T,v) atPt(d.inv,T,v)
  erw [← hh, familyHom_comp_left_hom_aux, familyHom_comp_left_hom_aux] at hs
  erw [Category.assoc, Category.assoc] at hs
  exact hs

end HodgeAtoms.Stack
