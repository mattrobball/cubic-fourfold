module
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.line_component
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act.api
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.stability_iff_finite_automorphisms

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms

/-- At an algebraically closed field the stable map itself has a finite
automorphism group, by transport from the identity pullback. -/
theorem bigJFixed_finite_aut {S Y : Scheme.{0}} {sY : Y ⟶ S} {K : Type} [Field K] [IsAlgClosed K]
    {k : Spec (.of K) ⟶ S} {n : ℕ} (ξ : MarkedMapObject sY k n)
    (hs : ξ.of.obj.IsStableMap) : Finite (Aut ξ) := by
  let a : Over.mk (𝟙 (Spec (.of K)) ≫ k) ⟶ Over.mk k :=
    Over.homMk (𝟙 (Spec (.of K))) (Category.id_comp k)
  have : Finite (Aut ((markedMapPull sY n a).obj ξ)) :=
    ((stable_iff_finite_aut sY n).2 _ k ξ).mp hs K (𝟙 _)
  let e : (markedMapPull sY n a).obj ξ ≅ ξ := (markedMapPullId sY n (Over.mk k)).app ξ
  refine Finite.of_injective (fun g : Aut ξ => Aut.of (e ≪≫ g.asIso ≪≫ e.symm)) ?_
  intro b c h
  have eq : e.hom ≫ b.asIso.hom ≫ e.inv = e.hom ≫ c.asIso.hom ≫ e.inv :=
    congrArg (fun u => u.asIso.hom) h
  have cancel {D : Type _} [Category.{_} D] {X Y : D} (i : X ≅ Y) (r s : Y ⟶ Y)
      (h : i.hom ≫ r ≫ i.inv = i.hom ≫ s ≫ i.inv) : r = s :=
    (cancel_mono i.inv).mp ((cancel_epi i.hom).mp h)
  exact Aut.ext (Iso.ext (cancel e b.asIso.hom c.asIso.hom eq))

/-- Any pointed lift of a torsion target action to a geometric stable
map is periodic, independently of coherence of the chosen lifts. -/
theorem bigJFixed_torsion_lift {S Y : Scheme.{0}} {sY : Y ⟶ S} {K : Type} [Field K] [IsAlgClosed K]
    {k : Spec (.of K) ⟶ S} {n : ℕ} (ξ : MarkedMapObject sY k n)
    (hs : ξ.of.obj.IsStableMap) {G : (Over S)ᵒᵖ ⥤ GrpCat.{0}}
    (A : TargetPresheafAction sY G) (g : G.obj (op (Over.mk k))) (hg : IsOfFinOrder g)
    (φ : ξ.of.obj.curve ≅ ξ.of.obj.curve)
    (lift : φ.hom.hom ≫ ξ.of.obj.map = ξ.of.obj.map ≫ (A.act (Over.mk k) g).hom) :
    ∃ m : ℕ, m ≠ 0 ∧ End.of φ.hom.hom ^ m = 1 := by
  let C := ξ.of.obj.curve
  let e : Aut C := Aut.of φ
  have power (l : ℕ) : (e ^ l).asIso.hom.hom ≫ ξ.of.obj.map =
      ξ.of.obj.map ≫ (A.act (Over.mk k) (g ^ l)).hom := by
    induction l with
    | zero =>
      erw [pow_zero,pow_zero,A.act_one,Category.comp_id]
      exact Category.id_comp _
    | succ l ih =>
      rw [pow_succ' e,pow_succ' g,A.act_mul]
      change ((e ^ l).asIso.hom.hom ≫ φ.hom.hom) ≫ _ = _
      rw [Category.assoc,lift,← Category.assoc,ih,Category.assoc]
  let N := orderOf g
  have eq : (e ^ N).asIso.hom.hom ≫ ξ.of.obj.map = ξ.of.obj.map := by
    erw [power,show g ^ N = 1 from pow_orderOf_eq_one g,A.act_one,Category.comp_id]
  let b : Aut ξ := Aut.of (Core.isoMk (ObjectProperty.isoMk _
    (PrestableMap.isoMk (e ^ N).asIso eq)))
  let P : Aut ξ →* End C.total := {
    toFun := fun a => End.of a.asIso.hom.iso.hom.hom.curve.hom
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  let Q : Aut C →* End C.total := {
    toFun := fun a => End.of a.asIso.hom.hom
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have eqb : P b = Q (e ^ N) := by
    change End.of b.asIso.hom.iso.hom.hom.curve.hom = _
    unfold b
    simp only [Core.isoMk_hom_iso,ObjectProperty.isoMk_hom,ObjectProperty.homMk_hom,
      PrestableMap.isoMk_hom_curve]
    rfl
  have := bigJFixed_finite_aut ξ hs
  refine ⟨N * orderOf b,mul_ne_zero hg.orderOf_pos.ne' (orderOf_pos b).ne',?_⟩
  change Q e ^ (N * orderOf b) = 1
  rw [pow_mul,← map_pow,← eqb,← map_pow,pow_orderOf_eq_one,map_one]

set_option backward.isDefEq.respectTransparency false in
/-- Every lift of a torsion target element acting trivially on the
represented output line fixes the entire marked component. -/
theorem bigJFixed_torsion_component {S Y : Scheme.{0}} {sY : Y ⟶ S} {K : Type}
    [Field K] [CharZero K] [IsAlgClosed K] {k : Spec (.of K) ⟶ S} {n : ℕ}
    (ξ : MarkedMapObject sY k n) (hs : ξ.of.obj.IsStableMap)
    {G : (Over S)ᵒᵖ ⥤ GrpCat.{0}} (A : TargetPresheafAction sY G)
    (g : G.obj (op (Over.mk k))) (hg : IsOfFinOrder g)
    (φ : ξ.of.obj.curve ≅ ξ.of.obj.curve)
    (lift : φ.hom.hom ≫ ξ.of.obj.map = ξ.of.obj.map ≫ (A.act (Over.mk k) g).hom)
    (i : Fin n) (hG : IsGroupoidValued (markedCurveStack.{0} n))
    (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
    (L : StackFiniteLocallyFreeModule (⟨markedCurveStack.{0} n,hG,hS⟩ : StackInGroupoids))
    (hL : IsPrestableMarkedCotangentRepresentation i hG hS L)
    (x : MarkedCurveSections.Family n (Spec (.of K)))
    (e : MarkedCurveFamily.ofPointed ξ.of.obj.curve ≅ MarkedCurveSections.familyOf x) :
    let X : (markedCurveStack n).CoGrothendieck := ⟨Spec (.of K),x⟩
    ∀ t : X ⟶ X, t.base = 𝟙 _ → (∀ a, L.carrier.val.map t.op a = a) →
    let arrow := (MarkedCurveSections.familyHom t.fiber).left.hom ≫
      pullback.fst (MarkedCurveSections.familyOf x).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
    yoneda.map φ.hom.hom = e.hom.1.left.hom ≫ arrow ≫ e.inv.1.left.hom →
    ∀ {Z : Scheme.{0}} [IsIntegral Z] (j : Z ⟶ ξ.of.obj.curve.total),
      ξ.of.obj.curve.marking i (IsLocalRing.closedPoint K) ∈ Set.range j →
      j ≫ φ.hom.hom = j ∧ j ≫ ξ.of.obj.map ≫ (A.act (Over.mk k) g).hom = j ≫ ξ.of.obj.map := by
  intro X t ht h arrow hφ Z _ j hj
  obtain ⟨m,hm,per⟩ := bigJFixed_torsion_lift ξ hs A g hg φ lift
  have eq := bigJFixed_line_component _ i hG hS L hL x e φ m hm per t ht h hφ j hj
  exact ⟨eq,by rw [← lift,← Category.assoc,eq]⟩

end HodgeAtoms
