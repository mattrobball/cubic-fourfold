module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.prestable_extra_mark_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_genus_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_descent_glue_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option backward.isDefEq.respectTransparency false in
/-- Cancel a scheme epimorphism on a representable chart by lifting both
endomorphisms to the same chart, where Yoneda is fully faithful. -/
@[blueprint "HodgeAtoms.Stack.insertion_cancel_chart"]
theorem insertion_cancel_chart {S U P Q : Scheme.{0}} {X : Scheme.{0}ᵒᵖ ⥤ Type}
    (p : X ⟶ yoneda.obj S) (f : U ⟶ S) (c : P ⟶ Q) [Epi c]
    (b : pullback p (yoneda.map f) ≅ yoneda.obj Q)
    (u v : X ⟶ X) (hu : u ≫ p = p) (hv : v ≫ p = p)
    (h : yoneda.map c ≫ b.inv ≫ pullback.fst _ _ ≫ u =
        yoneda.map c ≫ b.inv ≫ pullback.fst _ _ ≫ v) :
    pullback.fst p (yoneda.map f) ≫ u = pullback.fst p (yoneda.map f) ≫ v := by
  let t (a : X ⟶ X) (ha : a ≫ p = p) :=
    pullback.lift (pullback.fst p (yoneda.map f) ≫ a) (pullback.snd p (yoneda.map f))
      (by rw [Category.assoc, ha, pullback.condition])
  have ht : yoneda.map c ≫ b.inv ≫ t u hu = yoneda.map c ≫ b.inv ≫ t v hv := by
    apply pullback.hom_ext
    · simpa only [t, Category.assoc, pullback.lift_fst] using h
    · simp only [t, Category.assoc, pullback.lift_snd]
  have cancel (x y : yoneda.obj Q ⟶ yoneda.obj Q)
      (e : yoneda.map c ≫ x = yoneda.map c ≫ y) : x = y := by
    have eq : c ≫ yoneda.preimage x = c ≫ yoneda.preimage y := by
      apply yoneda.map_injective
      rwa [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
    simpa only [Functor.map_preimage] using congrArg yoneda.map ((cancel_epi c).mp eq)
  have he : t u hu = t v hv := by
    apply (cancel_epi b.inv).mp
    apply (cancel_mono b.hom).mp
    apply cancel
    simpa only [Category.assoc] using congrArg (fun a => a ≫ b.hom) ht
  simpa only [t, pullback.lift_fst] using
    congrArg (fun a => a ≫ pullback.fst p (yoneda.map f)) he

set_option backward.isDefEq.respectTransparency false in
/-- An extra-mark modification detects equality of endomorphisms of the old family. -/
@[blueprint "HodgeAtoms.Stack.insertion_cancel_family"]
theorem insertion_cancel_family {S : Scheme.{0}} {n : ℕ}
    (A : MarkedCurveFamily S n) (B : MarkedCurveFamily S (n+1))
    (hA : A.GenusZero) (hB : B.GenusZero)
    (r : B.space.left.obj ⟶ A.space.left.obj)
    (l k : A.space.left.obj ⟶ A.space.left.obj)
    (hl : l ≫ A.space.hom.hom = A.space.hom.hom)
    (hk : k ≫ A.space.hom.hom = A.space.hom.hom)
    (h0 : r ≫ l = r ≫ k)
    (cover : Scheme.Cover.{0} Scheme.etalePrecoverage S)
    (hc : ∀ j : cover.I₀, let U := cover.X j
      let f := cover.f j
      ∃ (P : PointedPrestableFamily U (n + 1)) (Q : PointedPrestableFamily U n)
        (a : B.pullback f ≅ MarkedCurveFamily.ofPointed P)
        (b : A.pullback f ≅ MarkedCurveFamily.ofPointed Q)
        (c : P.total ⟶ Q.total) (hc : c ≫ Q.toBase = P.toBase)
        (δ : U ⟶ Q.total) (hδ : δ ≫ Q.toBase = 𝟙 U),
        a.hom.1.left.hom ≫ yoneda.map c ≫ b.inv.1.left.hom ≫
          pullback.fst A.space.hom.hom (yoneda.map f) =
          pullback.fst B.space.hom.hom (yoneda.map f) ≫ r ∧
        extraMarkFiberDescription (Nat.succ_pos n)
          (PrestableMap.const (q := 𝟙 U) P (𝟙 U) (by simp))
          (PrestableMap.const (q := 𝟙 U) Q (𝟙 U) (by simp)) (Iso.refl U) c hc δ hδ) :
    l = k := by
  let p := A.space.hom.hom
  have hf : Sieve.ofArrows cover.X cover.f ∈ Scheme.fppfTopology S :=
    Scheme.etaleTopology_le_fppfTopology S cover.mem_grothendieckTopology
  have hw : Presieve.IsSheaf Scheme.fppfTopology A.space.left.obj :=
    (isSheaf_iff_isSheaf_of_type _ _).mp A.space.left.property.isSheaf
  refine (expansion_descent_glue_hom cover.f hf p hw
    (fun j => pullback.fst p (yoneda.map (cover.f j)) ≫ k)
    (by intro V j j' g g' eq z z' hz hz' h; rw [← Category.assoc, h, Category.assoc])).unique
      ?_ (fun _ => rfl)
  intro j
  obtain ⟨P,Q,d,w,c,hc,δ,hδ,ha,hx⟩ := hc j
  have hP := genusZero_of_markedChart B hB _ (cover.map_prop j) P d
  have hQ := genusZero_of_markedChart A hA _ (cover.map_prop j) Q w
  have : IsContraction c := extraMark_isContraction
    (PrestableMap.const (q := 𝟙 (cover.X j)) P (𝟙 _) (by simp))
    (PrestableMap.const (q := 𝟙 (cover.X j)) Q (𝟙 _) (by simp)) hP hQ c hc δ hδ hx
  let z : pullback p (yoneda.map (cover.f j)) ≅ yoneda.obj Q.total :=
    ⟨w.hom.1.left.hom, w.inv.1.left.hom,
      congrArg (fun m : A.pullback (cover.f j) ⟶ _ => m.1.left.hom) w.hom_inv_id,
      congrArg (fun m : MarkedCurveFamily.ofPointed Q ⟶ _ => m.1.left.hom) w.inv_hom_id⟩
  refine insertion_cancel_chart p (cover.f j) c z l k hl hk ?_
  have hd : d.inv.1.left.hom ≫ d.hom.1.left.hom = 𝟙 _ :=
    congrArg (fun m : MarkedCurveFamily.ofPointed P ⟶ _ => m.1.left.hom) d.inv_hom_id
  have hh := congrArg (fun m => d.inv.1.left.hom ≫ m) ha
  erw [← Category.assoc, hd, Category.id_comp] at hh
  change yoneda.map c ≫ w.inv.1.left.hom ≫ pullback.fst p (yoneda.map (cover.f j)) ≫ l =
    yoneda.map c ≫ w.inv.1.left.hom ≫ pullback.fst p (yoneda.map (cover.f j)) ≫ k
  have hh' := congrArg (fun m => m ≫ l) hh
  have hh'' := congrArg (fun m => m ≫ k) hh
  simp only [Category.assoc] at hh' hh''
  refine hh'.trans (Eq.trans ?_ hh''.symm)
  rw [h0]


set_option backward.isDefEq.respectTransparency false in
/-- A vertical arrow of sectioned curves is determined by its image under insertion. -/
@[blueprint "HodgeAtoms.Stack.insertion_faithful"]
theorem insertion_faithful {S : Scheme.{0}} {n : ℕ}
    (i : (universalPrestableCurve.{0} n).over S ⟶ prestableCurveStack (n+1) S)
    (hi : IsPrestableExtraMarkMorphism i) (T : Over S)
    (hg : IsGroupoid (((universalPrestableCurve.{0} n).over S).obj ⟨op T⟩)) :
    (i.app ⟨op T⟩).toFunctor.Faithful := by
  obtain ⟨r, hr, -, hloc⟩ := hi.exists_witness
  constructor
  intro x y u v huv
  apply (cancel_mono (inv v)).mp
  let a := u ≫ inv v
  let b := v ≫ inv v
  have e : (i.app ⟨op T⟩).toFunctor.map a = (i.app ⟨op T⟩).toFunctor.map b := by
    unfold a b
    rw [Functor.map_comp, Functor.map_comp, huv]
  have he := (hr T x x a).symm.trans ((congrArg
    (fun m => familyHom m ≫ r T x) e).trans (hr T x x b))
  change a = b
  apply Functor.Elements.hom_ext
  apply familyHom_injective
  let A := familyOf x.obj
  let Y := (i.app ⟨op T⟩).toFunctor.obj x
  let B := familyOf Y
  let l := (familyHom a.hom).left.hom
  let k := (familyHom b.hom).left.hom
  obtain ⟨cover, hc⟩ := (hloc T x).2.2
  exact insertion_cancel_family A B
    ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T.left⟩)).obj x.obj).property
    ((ShrinkHoms.inverse ((markedCurveFamilies (n+1)).obj ⟨op T.left⟩)).obj Y).property
    (r T x).left.hom l k
    (congrArg InducedCategory.Hom.hom (familyHom a.hom).w)
    (congrArg InducedCategory.Hom.hom (familyHom b.hom).w)
    (congrArg (fun m => m.left.hom) he) cover (by
      intro j
      obtain ⟨P,Q,d,w,c,hc,h,hδ,-,ha,hx⟩ := hc j
      exact ⟨P,Q,d,w,c,hc,h,hδ,ha,hx⟩)

end HodgeAtoms.Stack
