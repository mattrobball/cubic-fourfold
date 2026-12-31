module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.schematic_factor
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.lift_triangle
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.lift_cover
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.split_cover
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.split_glue

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections

namespace HodgeAtoms.Stack

universe u v

set_option backward.isDefEq.respectTransparency false

/-- Values natural under triangles of schematic split tests glue uniquely
on the original thickening, for any functor satisfying affine étale descent. -/
theorem markedLift_test_descent {n : ℕ} (hG : IsGroupoidValued (markedCurveStack.{u} n))
    {R : CommRingCat.{u}} (y : Family n (Spec R)) (N : ModuleCat.{u} R)
    (F : CommRingCat.{u} ⥤ Type v)
    (glue : ∀ (R : CommRingCat.{u}) (ι : Type u) (A : ι → CommRingCat.{u}) (f : ∀ i, R ⟶ A i),
      (∀ i, Etale (Spec.map (f i))) →
      (∀ x : Spec R, ∃ i, ∃ y : Spec (A i), Spec.map (f i) y = x) →
      ∀ x : ∀ i, F.obj (A i), (∀ i j (B : CommRingCat.{u}) (p : A i ⟶ B) (q : A j ⟶ B),
        f i ≫ p = f j ≫ q → F.map p (x i) = F.map q (x j)) →
      ∃! t, ∀ i, F.map (f i) t = x i) :
    letI {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : Module (MulOpposite A) P :=
      Module.compHom P (RingEquiv.toOpposite A).symm.toRingHom
    letI {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : IsCentralScalar A P := ⟨fun _ _ => rfl⟩
    let D {A : CommRingCat.{u}} (P : ModuleCat.{u} A) := CommRingCat.of (TrivSqZeroExt A P)
    let obj {R : CommRingCat.{u}} (x : Family n (Spec R)) :
        (markedCurveStack n).CoGrothendieck := ⟨Spec R, x⟩
    let schematic {R : CommRingCat.{u}} (x : Family n (Spec R)) : Prop :=
      ∃ (P : PointedPrestableFamily (Spec R) n)
        (e : (familyOf x).space.left.obj ≅ yoneda.obj P.total),
        e.hom ≫ yoneda.map P.toBase = (familyOf x).space.hom.hom ∧
        ∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf x).marking j).hom
    ∀ z : ∀ (A : CommRingCat.{u}) (a : R ⟶ A) (x : Family n (Spec A)), schematic x →
        ∀ t : obj x ⟶ obj y, t.base = Spec.map a →
        ∀ (P : ModuleCat.{u} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P),
        (∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (a r)) →
        (∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) → F.obj (D P),
      (∀ (A B : CommRingCat.{u}) (a : R ⟶ A) (b : R ⟶ B)
        (x : Family n (Spec A)) (x' : Family n (Spec B)) (hx : schematic x) (hx' : schematic x')
        (t : obj x ⟶ obj y) (t' : obj x' ⟶ obj y) (ht : t.base = Spec.map a) (ht' : t'.base = Spec.map b)
        (P : ModuleCat.{u} A) (Q : ModuleCat.{u} B)
        (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P) (h : TrivSqZeroExt R N →+* TrivSqZeroExt B Q)
        (gl : ∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (a r))
        (gr : ∀ s, (g (TrivSqZeroExt.inr s)).fst = 0)
        (hl : ∀ r, h (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (b r))
        (hr : ∀ s, (h (TrivSqZeroExt.inr s)).fst = 0)
        (u : A ⟶ B) (s : obj x' ⟶ obj x) (m : TrivSqZeroExt A P →+* TrivSqZeroExt B Q),
        s.base = Spec.map u → s ≫ t = t' → a ≫ u = b → m.comp g = h →
        (∀ r, m (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (u r)) →
        (∀ r, (m (TrivSqZeroExt.inr r)).fst = 0) →
        F.map (CommRingCat.ofHom m) (z A a x hx t ht P g gl gr) = z B b x' hx' t' ht' Q h hl hr) →
      ∃! v : F.obj (D N), ∀ (A : CommRingCat.{u}) (a : R ⟶ A) (x : Family n (Spec A))
          (hx : schematic x) (t : obj x ⟶ obj y) (ht : t.base = Spec.map a)
          (P : ModuleCat.{u} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P)
          (gl : ∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (a r))
          (gr : ∀ s, (g (TrivSqZeroExt.inr s)).fst = 0),
          F.map (CommRingCat.ofHom g) v = z A a x hx t ht P g gl gr := by
  intro D obj schematic z hz
  let {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : Module (MulOpposite A) P :=
    Module.compHom P (RingEquiv.toOpposite A).symm.toRingHom
  let {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : IsCentralScalar A P := ⟨fun _ _ => rfl⟩
  let j {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : A ⟶ D P :=
    CommRingCat.ofHom (TrivSqZeroExt.inlHom A P)
  let d {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : D P ⟶ A :=
    CommRingCat.ofHom (TrivSqZeroExt.fstHom A A P).toRingHom
  let good (A : CommRingCat.{u}) (a : R ⟶ A) :=
    ∃ (c : MarkedCotangentChart (familyOf y)) (p : Spec A ⟶ c.U), p ≫ c.f = Spec.map a
  have stable (A B : CommRingCat.{u}) (a : R ⟶ A) (u : A ⟶ B) (ha : good A a) :
      good B (a ≫ u) := by
    obtain ⟨c, p, hp⟩ := ha
    exact ⟨c, Spec.map u ≫ p, by rw [Category.assoc, hp, Spec.map_comp]⟩
  let X (A : CommRingCat.{u}) (a : R ⟶ A) : Family n (Spec A) :=
    ((markedCurveStack n).map (Spec.map a).op.toLoc).toFunctor.obj y
  let T (A : CommRingCat.{u}) (a : R ⟶ A) : obj (X A a) ⟶ obj y := ⟨Spec.map a, 𝟙 _⟩
  have hX (A : CommRingCat.{u}) (a : R ⟶ A) (ha : good A a) : schematic (X A a) := by
    obtain ⟨c, p, hp⟩ := ha
    exact markedLift_schematic_of_factor (T A a) c p hp
  have right {A B : CommRingCat.{u}} {P : ModuleCat.{u} A} {Q : ModuleCat.{u} B}
      (u : A ⟶ B) (m : D P ⟶ D Q) (hm : m ≫ d Q = d P ≫ u) (r : P) :
      (m.hom (TrivSqZeroExt.inr r)).fst = 0 := by
    exact (congrArg (fun l => l.hom (TrivSqZeroExt.inr r)) hm).trans (map_zero u.hom)
  have aug {A : CommRingCat.{u}} (a : R ⟶ A) (P : ModuleCat.{u} A)
      (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P)
      (gl : ∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (a r))
      (gr : ∀ r, (g (TrivSqZeroExt.inr r)).fst = 0) :
      CommRingCat.ofHom g ≫ d P = d N ≫ a := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro v
    change (g v).fst = a v.fst
    conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq v, map_add, gl]
    rw [TrivSqZeroExt.fst_add, gr, add_zero]
    rfl
  let Z (A : CommRingCat.{u}) (a : R ⟶ A) (ha : good A a) (P : ModuleCat.{u} A)
      (g : D N ⟶ D P) (hl : a ≫ j P = j N ≫ g) (hr : g ≫ d P = d N ≫ a) :=
    z A a (X A a) (hX A a ha) (T A a) rfl P g.hom
      (fun r => congrArg (fun l => l.hom r) hl.symm) (right a g hr)
  obtain ⟨ι, A, a, he, hs, ha⟩ := markedLift_affine_cover (familyOf y)
  obtain ⟨P, g, hp, hgr, he', hs'⟩ := markedLift_split_cover R N ι A a he hs
  have left (i : ι) : a i ≫ j (P i) = j N ≫ CommRingCat.ofHom (g i) := (hp i).w
  have hgl (i : ι) (r : R) : g i (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (a i r) :=
    congrArg (fun l => l.hom r) (left i).symm
  have H := markedLift_split_glue N F good stable glue
    ⟨ι, A, a, P, fun i => CommRingCat.ofHom (g i), ha, left,
      fun i => aug _ _ _ (hgl i) (hgr i), he', hs'⟩ Z
  clear he hs ha hp hgr he' hs' hgl left g P a A ι
  obtain ⟨v, hv, hu⟩ := H (by
    intro A B a b ha hb P Q g h gl gr hl hr u m hab hml hgm hmr
    obtain ⟨s, hs, hc⟩ := markedLift_triangle hG (T B b) (T A a) (Spec.map u)
      (by change Spec.map u ≫ Spec.map a = Spec.map b; rw [← Spec.map_comp, hab])
    exact hz A B a b _ _ (hX A a ha) (hX B b hb) (T A a) (T B b) rfl rfl P Q
      g.hom h.hom _ _ _ _ u s m.hom hs hc hab (congrArg CommRingCat.Hom.hom hgm)
      (fun r => congrArg (fun l => l.hom r) hml) (right u m hmr))
  refine ⟨v, ?_, fun v' hv' => hu v' (fun A a ha P g gl gr =>
    hv' A a _ (hX A a ha) (T A a) rfl P g.hom _ _)⟩
  intro A a x hx t ht P g gl gr
  have ha : good A a := by
    obtain ⟨Y, e, hb, hm⟩ := hx
    obtain ⟨sq, mark⟩ := markedLift_arrow_cartesian t
    let p := (familyHom t.fiber).left.hom ≫
      pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
    refine ⟨⟨Spec A, t.base, Y, e.inv ≫ p, ?_, ?_⟩, 𝟙 _, (Category.id_comp _).trans ht⟩
    · refine sq.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
      · simp [p]
        rfl
      · erw [hb, Iso.refl_hom, Category.comp_id]
      · simp
        rfl
      · simp
    · intro i
      rw [← Category.assoc, hm]
      exact mark i
  have hgl : a ≫ j P = j N ≫ CommRingCat.ofHom g :=
    CommRingCat.hom_ext (RingHom.ext fun r => (gl r).symm)
  have h := hv A a ha P (CommRingCat.ofHom g) hgl (aug a P g gl gr)
  obtain ⟨s, hs, hc⟩ := markedLift_triangle hG t (T A a) (Spec.map (𝟙 A))
    (by change Spec.map (𝟙 A) ≫ Spec.map a = t.base; rw [Spec.map_id, Category.id_comp, ht])
  have h' := hz A A a a _ x (hX A a ha) hx (T A a) t rfl ht P P g g gl gr gl gr
    (𝟙 A) s (RingHom.id _) hs hc (Category.comp_id _) rfl (fun _ => rfl) (fun _ => rfl)
  change F.map (𝟙 (D P)) _ = _ at h'
  rw [F.map_id] at h'
  exact h.trans h'

end HodgeAtoms.Stack
