module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_point_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.section_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.family_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.section_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.arrows

/-!
# One chart point from a presentation of the points of the curves
-/

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

variable {X U : StackInGroupoids.{0}} {n : ℕ}

variable (π : StackInGroupoids.Hom U X) (σ : StackInGroupoids.Hom X U) (i : Fin n)
  (g : X.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
  (F : SectionFamily (Pseudofunctor.CoGrothendieck.map π)
    (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
    (Pseudofunctor.CoGrothendieck.map g ⋙ familyTotal n)
    (Functor.whiskerLeft (Pseudofunctor.CoGrothendieck.map g) (familyTotalBase n)))
  (κ : Pseudofunctor.CoGrothendieck.map σ ⋙ Pseudofunctor.CoGrothendieck.map π ⟶ 𝟭 _)
  (hκ : ∀ z, F.sec ((Pseudofunctor.CoGrothendieck.map σ).obj z) ≫
      (familyTotal n).map ((Pseudofunctor.CoGrothendieck.map g).map (κ.app z)) =
    (familyTotalMarking n i).app ((Pseudofunctor.CoGrothendieck.map g).obj z))

include F in
/-- The object classifying the points of the curve over a chart. -/
theorem exists_chart_point {z : X.toSchPseudofunctor.CoGrothendieck} {T : Scheme.{0}}
    (e : (familyTotal n).obj ((Pseudofunctor.CoGrothendieck.map g).obj z) ≅ yoneda.obj T) :
    ∃ (u : U.toSchPseudofunctor.obj ⟨op T⟩)
      (c : (Pseudofunctor.CoGrothendieck.map π).obj ⟨T, u⟩ ⟶ z),
      F.sec ⟨T, u⟩ ≫ (familyTotal n).map ((Pseudofunctor.CoGrothendieck.map g).map c) = e.inv := by
  obtain ⟨v, a, c, hc⟩ := F.exist z e.inv
  let k : (⟨T, (U.toSchPseudofunctor.map a.hom.op.toLoc).toFunctor.obj v.fiber⟩ :
      U.toSchPseudofunctor.CoGrothendieck) ⟶ v := ⟨a.hom, 𝟙 _⟩
  refine ⟨_, (Pseudofunctor.CoGrothendieck.map π).map k ≫ c, ?_⟩
  have hn := F.nat k
  refine Eq.trans ?_ hc
  rw [Functor.map_comp, Functor.map_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans (Category.assoc _ _ _))

include F in
/-- Every arrow to a test point factors in exactly one way through its chart point. -/
theorem existsUnique_chart_arrow {z : X.toSchPseudofunctor.CoGrothendieck} {T : Scheme.{0}}
    (e : (familyTotal n).obj ((Pseudofunctor.CoGrothendieck.map g).obj z) ≅ yoneda.obj T)
    (u : U.toSchPseudofunctor.obj ⟨op T⟩)
    (c : (Pseudofunctor.CoGrothendieck.map π).obj ⟨T, u⟩ ⟶ z)
    (hc : F.sec ⟨T, u⟩ ≫ (familyTotal n).map ((Pseudofunctor.CoGrothendieck.map g).map c) = e.inv)
    (w : U.toSchPseudofunctor.CoGrothendieck)
    (d : (Pseudofunctor.CoGrothendieck.map π).obj w ⟶ z) :
    ∃! a : w ⟶ ⟨T, u⟩, (Pseudofunctor.CoGrothendieck.map π).map a ≫ c = d :=
  F.existsUnique_arrow c e hc
    (fun c d f h => existsUnique_coGrothendieck_arrow X c d f h)
    (fun c _ q q' h h' => familyTotal_hom_ext ((Pseudofunctor.CoGrothendieck.map g).map c)
      q q' h h') w d

include F in
/-- The square of a chart point is 2-Cartesian. -/
theorem isTwoCartesian_chart {z : X.toSchPseudofunctor.CoGrothendieck} {T : Scheme.{0}}
    (e : (familyTotal n).obj ((Pseudofunctor.CoGrothendieck.map g).obj z) ≅ yoneda.obj T)
    (u : U.toSchPseudofunctor.obj ⟨op T⟩)
    (c : (Pseudofunctor.CoGrothendieck.map π).obj ⟨T, u⟩ ⟶ z)
    (hc : F.sec ⟨T, u⟩ ≫ (familyTotal n).map ((Pseudofunctor.CoGrothendieck.map g).map c) = e.inv)
    (p : T ⟶ z.base)
    (hp : e.hom ≫ yoneda.map p =
      (familyTotalBase n).app ((Pseudofunctor.CoGrothendieck.map g).obj z)) :
    IsTwoCartesian (projectiveBundlePoint (⟨T, u⟩ : U.toSchPseudofunctor.CoGrothendieck))
      (schemeStackMap p) π (projectiveBundlePoint z) :=
  isTwoCartesian_of_unique_arrow π c (existsUnique_chart_arrow π g F e u c hc) p
    (yoneda.map_injective ((F.map_point_base c e hc).trans ((Iso.inv_comp_eq e).2 hp.symm)))

include F hκ in
/-- The marked point of a chart. -/
theorem exists_chart_mark {z : X.toSchPseudofunctor.CoGrothendieck} {T : Scheme.{0}}
    (e : (familyTotal n).obj ((Pseudofunctor.CoGrothendieck.map g).obj z) ≅ yoneda.obj T)
    (u : U.toSchPseudofunctor.obj ⟨op T⟩)
    (c : (Pseudofunctor.CoGrothendieck.map π).obj ⟨T, u⟩ ⟶ z)
    (hc : F.sec ⟨T, u⟩ ≫ (familyTotal n).map ((Pseudofunctor.CoGrothendieck.map g).map c) =
      e.inv) :
    ∃ μ : (Pseudofunctor.CoGrothendieck.map σ).obj z ⟶ ⟨T, u⟩,
      (Pseudofunctor.CoGrothendieck.map π).map μ ≫ c = κ.app z ∧
      yoneda.map μ.base =
        (familyTotalMarking n i).app ((Pseudofunctor.CoGrothendieck.map g).obj z) ≫ e.hom := by
  obtain ⟨μ, hμ, -⟩ := existsUnique_chart_arrow π g F e u c hc
    ((Pseudofunctor.CoGrothendieck.map σ).obj z) (κ.app z)
  refine ⟨μ, hμ, (F.map_base_eq c e hc μ).trans ?_⟩
  rw [hμ]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.hom) (hκ z))

include F in
/-- Maps of charts lift to arrows of chart points compatible with the marked points. -/
theorem exists_chart_arrow {z z' : X.toSchPseudofunctor.CoGrothendieck} {T T' : Scheme.{0}}
    (e : (familyTotal n).obj ((Pseudofunctor.CoGrothendieck.map g).obj z) ≅ yoneda.obj T)
    (u : U.toSchPseudofunctor.obj ⟨op T⟩)
    (c : (Pseudofunctor.CoGrothendieck.map π).obj ⟨T, u⟩ ⟶ z)
    (hc : F.sec ⟨T, u⟩ ≫ (familyTotal n).map ((Pseudofunctor.CoGrothendieck.map g).map c) = e.inv)
    (μ : (Pseudofunctor.CoGrothendieck.map σ).obj z ⟶ ⟨T, u⟩)
    (hμ : (Pseudofunctor.CoGrothendieck.map π).map μ ≫ c = κ.app z)
    (e' : (familyTotal n).obj ((Pseudofunctor.CoGrothendieck.map g).obj z') ≅ yoneda.obj T')
    (u' : U.toSchPseudofunctor.obj ⟨op T'⟩)
    (c' : (Pseudofunctor.CoGrothendieck.map π).obj ⟨T', u'⟩ ⟶ z')
    (hc' : F.sec ⟨T', u'⟩ ≫ (familyTotal n).map ((Pseudofunctor.CoGrothendieck.map g).map c') =
      e'.inv)
    (μ' : (Pseudofunctor.CoGrothendieck.map σ).obj z' ⟶ ⟨T', u'⟩)
    (hμ' : (Pseudofunctor.CoGrothendieck.map π).map μ' ≫ c' = κ.app z')
    (t : z ⟶ z') (φ : T ⟶ T')
    (hφ : e.hom ≫ yoneda.map φ =
      (familyTotal n).map ((Pseudofunctor.CoGrothendieck.map g).map t) ≫ e'.hom) :
    ∃ a : (⟨T, u⟩ : U.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨T', u'⟩,
      a.base = φ ∧ μ ≫ a = (Pseudofunctor.CoGrothendieck.map σ).map t ≫ μ' := by
  obtain ⟨a, haa, -⟩ := existsUnique_chart_arrow π g F e' u' c' hc' ⟨T, u⟩ (c ≫ t)
  refine ⟨a, yoneda.map_injective ((F.map_base_eq c' e' hc' a).trans ?_),
    (existsUnique_chart_arrow π g F e' u' c' hc' _ (κ.app z ≫ t)).unique ?_ ?_⟩
  · rw [haa, Functor.map_comp, Category.assoc]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc).trans ?_)
    exact (Iso.inv_comp_eq e).2 hφ.symm
  · rw [Functor.map_comp, Category.assoc, haa, ← Category.assoc, hμ]
  · rw [Functor.map_comp, Category.assoc, hμ']
    exact κ.naturality t

end HodgeAtoms.Stack
