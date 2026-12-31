module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import Mathlib.Tactic.CategoryTheory.Reassoc
import Mathlib.CategoryTheory.EpiMono

public section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms HodgeAtoms.Stack

namespace HodgeAtoms.Cones

section

universe v u

variable {R : Type*} [MonoidWithZero R]
  {D₁ D₂ E : Type*} [Category D₁] [Category D₂] [Category E]
  {π₁ : D₁ ⥤ E} {π₂ : D₂ ⥤ E} {φ : D₁ ⥤ D₂} (ov : φ ⋙ π₂ ≅ π₁)
  {m₁ : R → D₁ ⥤ D₁} {m₂ : R → D₂ ⥤ D₂}
  {e₁ : E ⥤ D₁} {e₂ : E ⥤ D₂}
  (O₁ : ∀ s, m₁ s ⋙ π₁ ≅ π₁) (O₂ : ∀ s, m₂ s ⋙ π₂ ≅ π₂)
  (ζ₁ : e₁ ⋙ π₁ ≅ 𝟭 E) (ζ₂ : e₂ ⋙ π₂ ≅ 𝟭 E)
  (a₁ : ∀ s t, m₁ (s * t) ≅ m₁ t ⋙ m₁ s) (a₂ : ∀ s t, m₂ (s * t) ≅ m₂ t ⋙ m₂ s)
  (z₁ : m₁ 0 ≅ π₁ ⋙ e₁) (z₂ : m₂ 0 ≅ π₂ ⋙ e₂)
  (hO₁ : ∀ s t z, π₁.map ((a₁ s t).hom.app z) ≫ (O₁ s).hom.app ((m₁ t).obj z) ≫ (O₁ t).hom.app z
    = (O₁ (s * t)).hom.app z)
  (hO₂ : ∀ s t z, π₂.map ((a₂ s t).hom.app z) ≫ (O₂ s).hom.app ((m₂ t).obj z) ≫ (O₂ t).hom.app z
    = (O₂ (s * t)).hom.app z)
  (hz₁ : ∀ z, π₁.map (z₁.hom.app z) ≫ ζ₁.hom.app (π₁.obj z) = (O₁ 0).hom.app z)
  (hz₂ : ∀ z, π₂.map (z₂.hom.app z) ≫ ζ₂.hom.app (π₂.obj z) = (O₂ 0).hom.app z)
  (act : ∀ s, m₁ s ⋙ φ ≅ φ ⋙ m₂ s) (zm : e₁ ⋙ φ ≅ e₂)
  (hassoc : ∀ s t z, (act (s * t)).hom.app z ≫ (a₂ s t).hom.app (φ.obj z) =
    φ.map ((a₁ s t).hom.app z) ≫ (act s).hom.app ((m₁ t).obj z) ≫ (m₂ s).map ((act t).hom.app z))
  (hzero : ∀ z, φ.map (z₁.hom.app z) ≫ zm.hom.app (π₁.obj z) =
    (act 0).hom.app z ≫ z₂.hom.app (φ.obj z) ≫ e₂.map (ov.hom.app z))

include hO₁ hO₂ hz₁ hz₂ hassoc hzero in
private theorem over_both :
    (∀ x, π₂.map (zm.hom.app x) ≫ ζ₂.hom.app x = ov.hom.app (e₁.obj x) ≫ ζ₁.hom.app x) ∧
    (∀ s z, π₂.map ((act s).hom.app z) ≫ (O₂ s).hom.app (φ.obj z) ≫ ov.hom.app z =
      ov.hom.app ((m₁ s).obj z) ≫ (O₁ s).hom.app z) := by
  -- second route over X
  obtain ⟨P, hPdef⟩ : ∃ P : ∀ s z, π₁.obj ((m₁ s).obj z) ⟶ π₁.obj z, ∀ s z, P s z =
    ov.inv.app ((m₁ s).obj z) ≫ π₂.map ((act s).hom.app z) ≫ (O₂ s).hom.app (φ.obj z) ≫
      ov.hom.app z := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ∀ x : E, x ⟶ x, ∀ x, ε x =
    ζ₁.inv.app x ≫ ov.inv.app (e₁.obj x) ≫ π₂.map (zm.hom.app x) ≫ ζ₂.hom.app x :=
    ⟨_, fun _ => rfl⟩
  have isoε : ∀ x, IsIso (ε x) := fun x => by rw [hε]; infer_instance
  have natO₂ : ∀ s {x y} (f : x ⟶ y), π₂.map ((m₂ s).map f) ≫ (O₂ s).hom.app y =
      (O₂ s).hom.app x ≫ π₂.map f := fun s x y f => (O₂ s).hom.naturality f
  have natov : ∀ {x y} (f : x ⟶ y), π₂.map (φ.map f) ≫ ov.hom.app y = ov.hom.app x ≫ π₁.map f :=
    fun f => ov.hom.naturality f
  have natov' : ∀ {x y} (f : x ⟶ y), π₁.map f ≫ ov.inv.app y = ov.inv.app x ≫ π₂.map (φ.map f) :=
    fun f => ov.inv.naturality f
  have natζ₂ : ∀ {x y} (f : x ⟶ y), π₂.map (e₂.map f) ≫ ζ₂.hom.app y = ζ₂.hom.app x ≫ f :=
    fun f => ζ₂.hom.naturality f
  have hP : ∀ s t z, P (s * t) z = π₁.map ((a₁ s t).hom.app z) ≫ P s ((m₁ t).obj z) ≫ P t z := by
    intro s t z
    have h := congrArg π₂.map (hassoc s t z)
    simp only [Functor.map_comp] at h
    rw [hPdef, hPdef, hPdef, ← hO₂ s t (φ.obj z)]
    simp only [Category.assoc]
    rw [reassoc_of% h, reassoc_of% (natO₂ s ((act t).hom.app z)),
      reassoc_of% (natov' ((a₁ s t).hom.app z))]
    erw [Iso.hom_inv_id_app_assoc]
  have hP0 : ∀ z, P 0 z = (O₁ 0).hom.app z ≫ ε (π₁.obj z) := by
    intro z
    have h := congrArg π₂.map (hzero z)
    simp only [Functor.map_comp] at h
    rw [hPdef, hε, ← hz₂ (φ.obj z), ← hz₁ z]
    have n := natζ₂ (ov.hom.app z)
    simp only [Category.assoc]
    erw [← n, ← reassoc_of% h]
    erw [Iso.hom_inv_id_app_assoc, reassoc_of% (natov' (z₁.hom.app z))]
  have natε : ∀ {x y} (f : x ⟶ y), ε x ≫ f = f ≫ ε y := by
    intro x y f
    have n1 := ζ₁.inv.naturality f
    have n2 := ov.inv.naturality (e₁.map f)
    have n3 := congrArg π₂.map (zm.hom.naturality f)
    have n4 := ζ₂.hom.naturality f
    simp only [Functor.map_comp] at n3
    dsimp at n1 n2 n3 n4
    rw [hε, hε]
    simp only [Category.assoc]
    erw [← n4, ← reassoc_of% n3, ← reassoc_of% n2, reassoc_of% n1]
  have cong0 : ∀ r z, r = 0 → P r z = (O₁ r).hom.app z ≫ ε (π₁.obj z) := by
    rintro _ z rfl; exact hP0 z
  have ε1 : ∀ z, ε (π₁.obj ((m₁ 0).obj z)) = 𝟙 _ := by
    intro z
    have h := hP 0 0 z
    rw [cong0 _ z (mul_zero 0), ← hO₁, hP0, hP0] at h
    simp only [Category.assoc] at h
    have h2 := (cancel_epi _).mp ((cancel_epi _).mp h)
    have := isoε (π₁.obj z)
    have h3 : 𝟙 _ ≫ ((O₁ 0).hom.app z ≫ ε (π₁.obj z)) =
      ε (π₁.obj ((m₁ 0).obj z)) ≫ ((O₁ 0).hom.app z ≫ ε (π₁.obj z)) := (Category.id_comp _).trans h2
    exact ((cancel_mono _).mp h3).symm
  have ε2 : ∀ x, ε x = 𝟙 x := by
    intro x
    have h6 := natε ((O₁ 0).hom.app (e₁.obj x) ≫ ζ₁.hom.app x)
    erw [ε1, Category.id_comp] at h6
    have h7 : ((O₁ 0).hom.app (e₁.obj x) ≫ ζ₁.hom.app x) ≫ 𝟙 _ =
      ((O₁ 0).hom.app (e₁.obj x) ≫ ζ₁.hom.app x) ≫ ε x := (Category.comp_id _).trans h6
    exact ((cancel_epi _).mp h7).symm
  have hPall : ∀ s z, P s z = (O₁ s).hom.app z := by
    intro s z
    have h := hP 0 s z
    rw [cong0 _ z (zero_mul s), ε2, Category.comp_id, ← hO₁, hP0, ε2, Category.comp_id] at h
    exact ((cancel_epi _).mp ((cancel_epi _).mp h)).symm
  refine ⟨fun x => ?_, fun s z => ?_⟩
  · have h := ε2 x
    rw [hε] at h
    have h' := congrArg (fun k => ov.hom.app (e₁.obj x) ≫ ζ₁.hom.app x ≫ k) h
    simpa using h'
  · have h := congrArg (fun k => ov.hom.app ((m₁ s).obj z) ≫ k) (hPall s z)
    rw [hPdef] at h
    simpa using h

end

universe w

set_option quotPrecheck false
local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor

/-- An isomorphism of strong transformations, read on the fibre over one test scheme. -/
private def fibreIso {F G : SchPseudofunctor.{w}} {a b : F ⟶ G} (e : a ≅ b) (T : Scheme.{w}) :
    atTest(a, T) ≅ atTest(b, T) :=
  Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op T⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The zero and action comparisons of an equivariant morphism lie over `X`, although the
structure records only its unit, zero and multiplication laws. -/
@[blueprint "equivariant_morphism_over_base"]
theorem EquivariantMorphism.zeroMod_actMod_over {S : Scheme.{w}} {X Z₁ Z₂ : StackInGroupoids.{w}}
    {πZ₁ : Z₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₂ : Z₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (HodgeAtoms.Stack.schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z₁ πZ₁ πX} {B : PointedContractingA1Action X Z₂ πZ₂ πX}
    (M : EquivariantMorphism A B) (T : Scheme.{w}) :
    (∀ x : fibre(X, T),
      atTest(πZ₂, T).map ((M.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app x) ≫
          (B.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app x =
        (M.overX.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(A.zeroSection, T).obj x) ≫
          (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app x) ∧
    (∀ (s : Γ(T, ⊤)) (z : fibre(Z₁, T)),
      atTest(πZ₂, T).map ((M.actMod T s).hom.app z) ≫
          scalarOverAt πZ₂ πX B.action B.action_over T s (atTest(M.φ, T).obj z) ≫
          (M.overX.hom.as.app ⟨op T⟩).toNatTrans.app z =
        (M.overX.hom.as.app ⟨op T⟩).toNatTrans.app ((A.m T s).obj z) ≫
          scalarOverAt πZ₁ πX A.action A.action_over T s z) := by
  have hA := A.coherence
  have hB := B.coherence
  have fibreIso_hom :
      ∀ {F G : SchPseudofunctor.{w}} {a b : F ⟶ G} (e : a ≅ b) (T : Scheme.{w})
        (x : F.obj ⟨op T⟩),
        (fibreIso e T).hom.app x = (e.hom.as.app ⟨op T⟩).toNatTrans.app x := by
    intro F G a b e T x
    simp [fibreIso]
  have hmain := over_both (R := Γ(T, ⊤))
    (π₁ := atTest(πZ₁, T)) (π₂ := atTest(πZ₂, T)) (φ := atTest(M.φ, T))
    (fibreIso M.overX T)
    (m₁ := A.m T) (m₂ := B.m T)
    (e₁ := atTest(A.zeroSection, T)) (e₂ := atTest(B.zeroSection, T))
    (fun s => Functor.isoWhiskerLeft (scalarSectionOnTest πZ₁ πX T s)
      (fibreIso A.action_over T))
    (fun s => Functor.isoWhiskerLeft (scalarSectionOnTest πZ₂ πX T s)
      (fibreIso B.action_over T))
    (fibreIso A.zeroSection_over T)
    (fibreIso B.zeroSection_over T)
    (A.assocIso T) (B.assocIso T) (A.zeroIso T) (B.zeroIso T)
    (fun s t z => by
      simpa [fibreIso_hom, scalarOverAt, PointedContractingA1Action.m] using hA.2.2.1 T s t z)
    (fun s t z => by
      simpa [fibreIso_hom, scalarOverAt, PointedContractingA1Action.m] using hB.2.2.1 T s t z)
    (fun z => by
      simpa [fibreIso_hom, scalarOverAt, PointedContractingA1Action.m] using hA.2.1 T z)
    (fun z => by
      simpa [fibreIso_hom, scalarOverAt, PointedContractingA1Action.m] using hB.2.1 T z)
    (M.actMod T) (fibreIso M.zeroMod T)
    (M.respectAssoc T) (fun z => by simpa [fibreIso_hom] using M.respectZero T z)
  simpa [fibreIso_hom, scalarOverAt, PointedContractingA1Action.m] using hmain

end HodgeAtoms.Cones
