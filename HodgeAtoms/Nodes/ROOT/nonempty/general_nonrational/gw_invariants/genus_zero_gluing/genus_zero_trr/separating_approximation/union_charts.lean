module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement.api
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.slice_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.closed_substack_avoidance_open_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_lift
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- The two scheme complements provide charts with unique parameters and no stabilizers. Their inverse images are open and cover each test scheme. -/
theorem schemeOpenUnion_charts {W : StackOver S₀} (Z Z₁ Z₂ : ClosedSubstack W.X)
    (hz : ∀ (T : Scheme.{0}) (x : W.X.toSchPseudofunctor.obj ⟨op T⟩),
      Z.objects.prop ⟨op T⟩ x ↔ Z₁.objects.prop ⟨op T⟩ x ∧
        Z₂.objects.prop ⟨op T⟩ x)
    (h₁ : ∃ (U : Over S₀) (e : StackOver.Hom (schemeOverStack U) (Z₁.openComplement W).1),
      e.left.IsFiberwiseEquiv)
    (h₂ : ∃ (U : Over S₀) (e : StackOver.Hom (schemeOverStack U) (Z₂.openComplement W).1),
      e.left.IsFiberwiseEquiv) :
    let X := (Z.openComplement W).1
    ∃ (U : Bool → Scheme.{0}) (a : ∀ i, X.X.toSchPseudofunctor.obj ⟨op (U i)⟩), (∀ (i : Bool) (T : Scheme.{0}) (g h : T ⟶ U i),
      ((X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj (a i) ≅ (X.X.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj (a i)) → g = h) ∧
    (∀ (i : Bool) (T : Scheme.{0}) (g : T ⟶ U i) (y : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      Subsingleton ((X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj (a i) ⟶ y)) ∧
    ∀ (T : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩), ∃ O : Bool → T.Opens,
      (O false ⊔ O true = ⊤) ∧ ∀ (i : Bool) (S : Scheme.{0}) (s : S ⟶ T),
        (∃ g : S ⟶ U i, Nonempty ((X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj (a i) ≅
          (X.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj x)) ↔ ∃ v : S ⟶ (O i).toScheme, v ≫ (O i).ι = s := by
  classical
  intro X
  let D : Bool → ClosedSubstack W.X := fun i => if i then Z₂ else Z₁
  have H (i : Bool) : ∃ (U : Over S₀)
      (e : StackOver.Hom (schemeOverStack U) ((D i).openComplement W).1),
      e.left.IsFiberwiseEquiv := by cases i; exact h₁; exact h₂
  choose U e he using H
  let F := W.X.toSchPseudofunctor
  let j := (Z.openComplement W).2.left
  let k (i : Bool) := ((D i).openComplement W).2.left
  let b (i : Bool) := (e i).left.vcomp (k i)
  let u (i : Bool) := ((b i).app ⟨op (U i).left⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩
  have hu (i : Bool) : (Z.openComplementObjects W.X).prop ⟨op (U i).left⟩ (u i) := by
    have h : ((D i).openComplementObjects W.X).prop ⟨op (U i).left⟩ (u i) :=
      (((e i).left.app ⟨op (U i).left⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩).property
    intro K _ s hs
    apply h K s
    cases i
    · exact ((hz _ _).mp hs).1
    · exact ((hz _ _).mp hs).2
  let a (i : Bool) : X.X.toSchPseudofunctor.obj ⟨op (U i).left⟩ := ⟨u i, hu i⟩
  have hj (T : Scheme.{0}) : (j.app ⟨op T⟩).toFunctor.Full ∧
      (j.app ⟨op T⟩).toFunctor.Faithful :=
    ⟨inferInstanceAs ((Z.openComplementObjects W.X).prop ⟨op T⟩).ι.Full,
      inferInstanceAs ((Z.openComplementObjects W.X).prop ⟨op T⟩).ι.Faithful⟩
  have hb (i : Bool) (T : Scheme.{0}) : ((b i).app ⟨op T⟩).toFunctor.Full ∧
      ((b i).app ⟨op T⟩).toFunctor.Faithful := by
    let L := ((D i).openComplementObjects W.X).prop ⟨op T⟩
    let E := ((e i).left.app ⟨op T⟩).toFunctor
    have hE : E.IsEquivalence := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp (he i) T
    let K := ((k i).app ⟨op T⟩).toFunctor
    have hK : K.Full := inferInstanceAs L.ι.Full
    have hK' : K.Faithful := inferInstanceAs L.ι.Faithful
    exact ⟨inferInstanceAs (E ⋙ K).Full, inferInstanceAs (E ⋙ K).Faithful⟩
  have iso (i : Bool) {T : Scheme.{0}} (g : T ⟶ (U i).left) :
      ((b i).app ⟨op T⟩).toFunctor.obj ⟨⟨g⟩⟩ ≅
        (j.app ⟨op T⟩).toFunctor.obj ((X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj (a i)) :=
    (exists_schemeStack_app_iso (b i) (u i) (Iso.refl _)).choose g
  refine ⟨fun i => (U i).left, a, ?_, ?_, ?_⟩
  · intro i T g h l
    obtain ⟨hfull, hfaith⟩ := hb i T
    exact Discrete.eq_of_hom (((b i).app ⟨op T⟩).toFunctor.preimageIso
      (iso i g ≪≫ (j.app ⟨op T⟩).toFunctor.mapIso l ≪≫ (iso i h).symm)).hom
  · intro i T g y
    obtain ⟨hfull, hfaith⟩ := hb i T
    have := (hj T).2
    have := X.X.isGroupoid T
    refine ⟨fun m n => ?_⟩
    apply (j.app ⟨op T⟩).toFunctor.map_injective
    apply (cancel_mono ((j.app ⟨op T⟩).toFunctor.map (inv m))).mp
    apply (cancel_epi (iso i g).hom).mp
    apply (cancel_mono (iso i g).inv).mp
    let L := ((b i).app ⟨op T⟩).toFunctor
    have thin (v w : L.obj ⟨⟨g⟩⟩ ⟶ L.obj ⟨⟨g⟩⟩) : v = w := by
      rw [← L.map_preimage v, ← L.map_preimage w]
      exact congrArg L.map Discrete.hom_eq
    exact thin _ _
  · intro T x
    let y := (j.app ⟨op T⟩).toFunctor.obj x
    obtain ⟨_, t, ⟨ht⟩⟩ := exists_schemeOverStack_hom (Q := W) y
    obtain ⟨it, -⟩ := exists_schemeStack_app_iso t.left y ht
    have hopen (i : Bool) : ∃ O : T.Opens, ∀ (S : Scheme.{0}) (s : S ⟶ T),
        ((D i).openComplementObjects W.X).prop ⟨op S⟩ ((F.map s.op.toLoc).toFunctor.obj y) ↔
          ∃ v : S ⟶ O.toScheme, v ≫ O.ι = s := by
      have := (D i).isClosedUnderMapObj
      obtain ⟨R, hR⟩ := ((isClosedImmersion_iff_isRepresentableWith _).mp
        (D i).isClosedImmersion).2.2 T t.left
      obtain ⟨O, hO⟩ := closedSubstackAvoidanceOpenFactor W (D i) t.left R hR
      refine ⟨O, fun S s => ?_⟩
      rw [← hO S s]
      let P := (D i).openComplementObjects W.X
      have hP : P.IsClosedUnderIsomorphisms := by unfold P; infer_instance
      have : (P.prop ⟨op S⟩).IsClosedUnderIsomorphisms := hP.isClosedUnderIsomorphisms _
      exact ⟨(P.prop _).prop_of_iso (it s).symm, (P.prop _).prop_of_iso (it s)⟩
    choose O hO using hopen
    refine ⟨O, ?_, ?_⟩
    · apply top_unique
      intro z _
      let s := T.fromSpecResidueField z
      let r := (F.map s.op.toLoc).toFunctor.obj y
      have hx : (Z.openComplementObjects W.X).prop ⟨op T⟩ y := x.property
      have hm (i : Bool) (hi : ¬ (D i).objects.prop ⟨op (Spec (T.residueField z))⟩ r) :
          z ∈ O i := by
        have hK : IsSpecOfField (Spec (T.residueField z)) :=
          ⟨T.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩
        obtain ⟨v, hv⟩ := (D i).openComplement_fieldPoint W ⟨_, hK, r⟩ hi
        have hv' : ((D i).openComplementObjects W.X).prop ⟨op (Spec (T.residueField z))⟩ r := by
          change ((k i).app _).toFunctor.obj v = r at hv
          rw [← hv]
          exact v.property
        obtain ⟨l, hl⟩ := (hO i _ s).mp hv'
        let p : (Spec (T.residueField z) : Scheme.{0}) := default
        have heq : (O i).ι (l p) = z := by
          rw [← Scheme.Hom.comp_apply, hl]
          exact T.fromSpecResidueField_apply z p
        exact heq ▸ (l p).property
      by_cases hc : Z₁.objects.prop ⟨op (Spec (T.residueField z))⟩ r
      · exact Or.inr (hm true fun h => hx (T.residueField z) s ((hz _ _).mpr ⟨hc, h⟩))
      · exact Or.inl (hm false hc)
    · intro i S s
      rw [← hO i S s]
      let P := (D i).openComplementObjects W.X
      have hP : P.IsClosedUnderIsomorphisms := by unfold P; infer_instance
      have : (P.prop ⟨op S⟩).IsClosedUnderIsomorphisms := hP.isClosedUnderIsomorphisms _
      constructor
      · rintro ⟨g, ⟨l⟩⟩
        apply (P.prop _).prop_of_iso (iso i g ≪≫ (j.app ⟨op S⟩).toFunctor.mapIso l)
        exact (((e i).left.app ⟨op S⟩).toFunctor.obj ⟨⟨g⟩⟩).property
      · intro h
        let v : ((D i).openComplement W).1.X.toSchPseudofunctor.obj ⟨op S⟩ :=
          ⟨(F.map s.op.toLoc).toFunctor.obj y, h⟩
        have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp (he i) S
        let E := ((e i).left.app ⟨op S⟩).toFunctor
        let g := (E.objPreimage v).down.as
        obtain ⟨hf, hh⟩ := hj S
        exact ⟨g, ⟨(j.app ⟨op S⟩).toFunctor.preimageIso
          ((iso i g).symm ≪≫ ((k i).app ⟨op S⟩).toFunctor.mapIso (E.objObjPreimageIso v))⟩⟩

end HodgeAtoms.Stack
