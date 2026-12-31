module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.test_descent
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.linear_values
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.glue_affine
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.glue_ring

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections

namespace HodgeAtoms.Stack

universe u v

set_option backward.isDefEq.respectTransparency false

/-- Semilinear values on split schematic tests compatible with refinement
come from a unique linear map with values in the original coefficients. -/
theorem markedLift_coeff_descent {n : ℕ} (hG : IsGroupoidValued (markedCurveStack.{u} n))
    {R : CommRingCat.{u}} (y : Family n (Spec R)) (M N : ModuleCat.{u} R) :
    letI {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : Module (MulOpposite A) P :=
      Module.compHom P (RingEquiv.toOpposite A).symm.toRingHom
    letI {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : IsCentralScalar A P := ⟨fun _ _ => rfl⟩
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
        (∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) → (M ⟶ (ModuleCat.restrictScalars a.hom).obj P),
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
        ∀ r : M, (m (TrivSqZeroExt.inr (z A a x hx t ht P g gl gr r))).snd =
          z B b x' hx' t' ht' Q h hl hr r) →
      ∃! ω : M ⟶ N, ∀ (A : CommRingCat.{u}) (a : R ⟶ A) (x : Family n (Spec A))
          (hx : schematic x) (t : obj x ⟶ obj y) (ht : t.base = Spec.map a)
          (P : ModuleCat.{u} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P)
          (gl : ∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (a r))
          (gr : ∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) (r : M),
          z A a x hx t ht P g gl gr r = (g (TrivSqZeroExt.inr (ω r))).snd := by
  intro obj schematic z hz
  let {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : Module (MulOpposite A) P :=
    Module.compHom P (RingEquiv.toOpposite A).symm.toRingHom
  let {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : IsCentralScalar A P := ⟨fun _ _ => rfl⟩
  let I := Σ (A : CommRingCat.{u}) (a : R ⟶ A) (x : {x : Family n (Spec A) // schematic x})
      (_ : {t : obj x.val ⟶ obj y // t.base = Spec.map a}) (P : ModuleCat.{u} A),
      {g : TrivSqZeroExt R N →+* TrivSqZeroExt A P //
        (∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (a r)) ∧
        (∀ s, (g (TrivSqZeroExt.inr s)).fst = 0)}
  let A (k : I) := k.1
  let f (k : I) : R ⟶ A k := k.2.1
  let P (k : I) : ModuleCat.{u} (A k) := k.2.2.2.2.1
  let g (k : I) := CommRingCat.ofHom k.2.2.2.2.2.val
  let c (k : I) : M ⟶ (ModuleCat.restrictScalars (f k).hom).obj (P k) :=
    z (A k) (f k) k.2.2.1.val k.2.2.1.property k.2.2.2.1.val k.2.2.2.1.property (P k)
      k.2.2.2.2.2.val k.2.2.2.2.2.property.1 k.2.2.2.2.2.property.2
  have H := markedLift_linear_of_values M N A f P g
    (fun k => k.2.2.2.2.2.property.1) (fun k => k.2.2.2.2.2.property.2)
    (fun k r => c k r) (fun k r s => (c k).hom.map_add r s)
    (fun k r s => (c k).hom.map_smul r s)
  have descent := markedLift_test_descent hG y N (forget CommRingCat.{u}) (by
    intro S ι B a he hs x hx
    apply markedLift_glue_ring S ι B a _ x hx
    intro Z w hw
    exact markedLift_glue_affine S ι B a he hs (yoneda.obj (Spec Z))
      ((isSheaf_iff_isSheaf_of_type _ _).mpr
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)) w hw)
  obtain ⟨ω, hω, hu⟩ := H (by
    intro r
    obtain ⟨v, hv, hu⟩ := descent
      (fun A a x hx t ht P g gl gr => (TrivSqZeroExt.inr (z A a x hx t ht P g gl gr r) :
        TrivSqZeroExt A P)) (by
        intro A B a b x x' hx hx' t t' ht ht' P Q g h gl gr hl hr u s m hs hc ha hg ml mr
        exact TrivSqZeroExt.ext (mr _) (hz A B a b x x' hx hx' t t' ht ht' P Q g h gl gr hl hr
          u s m hs hc ha hg ml mr r))
    refine ⟨v, ?_, fun v' hv' => hu v' ?_⟩
    · rintro ⟨A, a, ⟨x, hx⟩, ⟨t, ht⟩, P, g, gl, gr⟩
      exact hv A a x hx t ht P g gl gr
    · intro A a x hx t ht P g gl gr
      exact hv' ⟨A, a, ⟨x, hx⟩, ⟨t, ht⟩, P, g, gl, gr⟩)
  refine ⟨ω, ?_, fun ω' hω' => hu ω' ?_⟩
  · intro A a x hx t ht P g gl gr r
    exact congrArg (fun b : TrivSqZeroExt A P => b.snd)
      (hω ⟨A, a, ⟨x, hx⟩, ⟨t, ht⟩, P, g, gl, gr⟩ r).symm
  · rintro ⟨A, a, ⟨x, hx⟩, ⟨t, ht⟩, P, g, gl, gr⟩ r
    exact TrivSqZeroExt.ext (gr _) (hω' A a x hx t ht P g gl gr r).symm

end HodgeAtoms.Stack
