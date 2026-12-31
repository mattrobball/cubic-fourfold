module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_carries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension

public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic



import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_piece_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_branch_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family

public section
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The universal prestable curve of the theory `T`, over the complex numbers. -/
local notation "curves(" T ")" => (StackOver.mk (PrestableTheory.C T)
  (Pseudofunctor.StrongTrans.vcomp (PrestableTheory.q T) (StableMapRelativePOTData.b (PrestableTheory.theory T))) :
    StackOver (Spec (.of ℂ)))
/-- The curve over the stable maps, over the complex numbers. -/
local notation "curve(" U "," X ")" => (StackOver.mk (StableMapMarkedCotangentPresentation.U U)
  (Pseudofunctor.StrongTrans.vcomp (StableMapMarkedCotangentPresentation.π U) (StackOver.toBase X)) :
    StackOver (Spec (.of ℂ)))
/-- The node of the curves glued over `D`, as a map to the universal prestable curve. -/
local notation "node(" N "," γ "," T ")" => Pseudofunctor.StrongTrans.vcomp
  (Pseudofunctor.StrongTrans.vcomp (OneNodeFamily.s N) (OneNodeFamily.l N))
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (Over.Hom.left γ) (PrestableTheory.q T))

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β} {D : StackOver (Spec (.of ℂ))}
  {γ : StackOver.Hom D T.base} {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}

open MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f (LocallyDiscrete.mk (op T)))
local notation "cg(" S "," x ")" => CoGrothendieck.mk S x

theorem oneNodeCurve_restrict (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    {S : Scheme.{0}} (x y : D.X.toSchPseudofunctor.obj ⟨op S⟩)
    (b : fib[γ.left.vcomp μ.b,S].obj x ⟶ fib[γ.left.vcomp μ.b,S].obj y)
    (z : CoGrothendieck D.X.toSchPseudofunctor) (p : z ⟶ cg(S,x)) (q : z ⟶ cg(S,y))
    (sur : Surjective p.base) (eq : p.base = q.base)
    (comm : (CoGrothendieck.map (γ.left.vcomp μ.b)).map p ≫
      (CoGrothendieck.ι (markedCurveStack k) S).map b =
      (CoGrothendieck.map (γ.left.vcomp μ.b)).map q) :
    ∃ (l : fib[a₁.left.vcomp μ₁.b,S].obj x ⟶ fib[a₁.left.vcomp μ₁.b,S].obj y)
      (r : fib[a₂.left.vcomp μ₂.b,S].obj x ⟶ fib[a₂.left.vcomp μ₂.b,S].obj y),
      (H.glue cg(S,x)).left.left.hom ≫ (familyHom b).left.hom =
        (familyHom l).left.hom ≫ (H.glue cg(S,y)).left.left.hom ∧
      (H.glue cg(S,x)).right.left.hom ≫ (familyHom b).left.hom =
        (familyHom r).left.hom ≫ (H.glue cg(S,y)).right.left.hom := by
  obtain ⟨φ, hb, hφ, _⟩ := exists_total_iso_of_familyHom b
  let F := γ.left.vcomp μ.b
  let L := a₁.left.vcomp μ₁.b
  let R := a₂.left.vcomp μ₂.b
  have hc : HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map F).map p) ≫ φ.hom =
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map F).map q) := by
    rw [hb, ← HodgeAtoms.markedCurveTotalMap_ι, ← HodgeAtoms.markedCurveTotalMap_comp]
    exact congrArg HodgeAtoms.markedCurveTotalMap comm
  have key {U V U' V' Z Z' : SchemePresheaf.{0}} {i : z.base ⟶ S}
      {u : Z ⟶ U} {v : Z ⟶ V} {π : U ⟶ yoneda.obj S} {ρ : Z ⟶ yoneda.obj z.base}
      {l : U ⟶ U'} {r : V ⟶ V'} {a : Z ⟶ Z'} {p' : Z' ⟶ U'} {q' : Z' ⟶ V'} {f : U' ⟶ V'}
      (car : IsPullback u ρ π (yoneda.map i)) (hl : a ≫ p' = u ≫ l)
      (hr : a ≫ q' = v ≫ r) (hf : p' ≫ f = q') (W : Scheme.{0}) (t : W ⟶ z.base)
      (m : yoneda.obj W ⟶ U) (hm : m ≫ π = yoneda.map t ≫ yoneda.map i) :
      ∃ m' : yoneda.obj W ⟶ V, m ≫ l ≫ f = m' ≫ r := by
    let d := car.lift m (yoneda.map t) hm
    have hd : d ≫ u = m := car.lift_fst _ _ _
    refine ⟨d ≫ v, ?_⟩
    rw [← hd, Category.assoc, ← Category.assoc u, ← hl, Category.assoc, hf, hr, Category.assoc]
  have cl : IsPullback (HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map L).map q))
      _ _ (yoneda.map q.base) := (HodgeAtoms.markedCurveTotalMap_cartesian _).1
  have cr : IsPullback (HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map R).map q))
      _ _ (yoneda.map q.base) := (HodgeAtoms.markedCurveTotalMap_cartesian _).1
  have hci : HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map F).map q) ≫ φ.inv =
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map F).map p) := by
    rw [← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hφi : φ.inv ≫ (familyOf (fib[F,S].obj x)).space.hom.hom =
      (familyOf (fib[F,S].obj y)).space.hom.hom := by
    rw [← hφ, Iso.inv_hom_id_assoc]
  have sy : Surjective q.base := eq ▸ sur
  refine (H.glue cg(S,x)).pieceArrows (H.glue cg(S,y)) b φ hb
    (H.glue cg(S,x)).intersection (H.glue cg(S,y)).intersection
    ((H.glue cg(S,x)).branchMaps (H.glue cg(S,y)) φ hφ q.base sy ?_)
    ((H.glue cg(S,y)).branchMaps (H.glue cg(S,x)) φ.symm hφi p.base sur ?_)
  · exact ⟨key cl (H.left_comm q) (H.left_comm p) hci,
      key cr (H.right_comm q) (H.right_comm p) hci⟩
  · exact ⟨key (HodgeAtoms.markedCurveTotalMap_cartesian ((CoGrothendieck.map L).map p)).1
      (H.left_comm p) (H.left_comm q) hc,
      key (HodgeAtoms.markedCurveTotalMap_cartesian ((CoGrothendieck.map R).map p)).1
      (H.right_comm p) (H.right_comm q) hc⟩

end HodgeAtoms.Stack
