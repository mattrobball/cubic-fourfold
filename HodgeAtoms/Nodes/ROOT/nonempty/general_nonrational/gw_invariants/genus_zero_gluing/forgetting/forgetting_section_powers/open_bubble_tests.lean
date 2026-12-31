module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.bubble_cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.open_cotangent
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed.open_immersion_fibre

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A bubble coordinate defined on a natural open containing the section trivializes its line. -/
theorem trivial_section_of_open_bubble_tests {P M : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hP : IsDeligneMumford P)
    (s : StackInGroupoids.Hom M (schemeStack (Spec (.of ℂ))))
    (π : StackInGroupoids.Hom P M) (t : StackInGroupoids.Hom M P)
    (ht : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.toSchPseudofunctor) (G := M.toSchPseudofunctor))
      (t.vcomp π) (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor))
    (tests : ∃ (O : ∀ T : Scheme.{0}, P.toSchPseudofunctor.obj ⟨op T⟩ → T.Opens)
      (w : ∀ (T : Scheme.{0}) (x : P.toSchPseudofunctor.obj ⟨op T⟩), O T x = ⊤ → Γ(T, ⊤)),
      (∀ T x h, IsUnit (w T x h - 1)) ∧
      (∀ (T : Scheme.{0}) (m : M.toSchPseudofunctor.obj ⟨op T⟩),
        ∃ h : O T ((t.app ⟨op T⟩).toFunctor.obj m) = ⊤,
          w T ((t.app ⟨op T⟩).toFunctor.obj m) h = 0) ∧
      (∀ (T : Scheme.{0}) (x y : P.toSchPseudofunctor.obj ⟨op T⟩), (x ⟶ y) →
        O T x = O T y ∧ ∀ hx hy, w T x hx = w T y hy) ∧
      (∀ (T V : Scheme.{0}) (f : V ⟶ T) (x : P.toSchPseudofunctor.obj ⟨op T⟩),
        O V ((P.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) = f ⁻¹ᵁ O T x ∧
        ∀ hx hy, w V ((P.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) hy =
          f.appTop (w T x hx)) ∧
      (∀ (T : Scheme.{0}) (x y : P.toSchPseudofunctor.obj ⟨op T⟩)
        (hx : O T x = ⊤) (hy : O T y = ⊤), w T x hx = w T y hy →
        ∀ f : (π.app ⟨op T⟩).toFunctor.obj x ⟶ (π.app ⟨op T⟩).toFunctor.obj y,
          ∃! g : x ⟶ y, (π.app ⟨op T⟩).toFunctor.map g = f) ∧
      (∀ (T : Scheme.{0}) (m : M.toSchPseudofunctor.obj ⟨op T⟩)
        (v : Γ(T, ⊤)), IsUnit (v - 1) →
        ∃ (x : P.toSchPseudofunctor.obj ⟨op T⟩) (hx : O T x = ⊤),
          w T x hx = v ∧ Nonempty ((π.app ⟨op T⟩).toFunctor.obj x ≅ m))) :
    Nonempty ((SheafOfModules.restrictScalars.{1} (structureSheafComparison M).inv).obj
      (stackSectionCotangentModule hM hP π t) ≅
        SheafOfModules.unit (structureSheaf M.toSchPseudofunctor)) := by
  obtain ⟨O,w,unit,zero,inv,nat,arrows,points⟩ := tests
  obtain ⟨A,hA,j,r,hj,image,⟨er⟩,⟨cot⟩⟩ := exists_open_cotangent_neighbourhood hM hP π t O
    (fun T x y e => (inv T x y e.hom).1) (fun T V f x => (nat T V f x).1)
    (fun T x => (zero T x).choose)
  have mem (T : Scheme.{0}) (x : A.toSchPseudofunctor.obj ⟨op T⟩) :
      O T ((j.app ⟨op T⟩).toFunctor.obj x) = ⊤ :=
    (image T _).mp ⟨x,⟨Iso.refl _⟩⟩
  let u := fun T x => w T _ (mem T x)
  have tr : Nonempty ((SheafOfModules.restrictScalars.{1} (structureSheafComparison M).inv).obj
      (stackSectionCotangentModule hM hA (j.vcomp π) r) ≅
        SheafOfModules.unit (structureSheaf M.toSchPseudofunctor)) := by
    let r₀ : M.toSchPseudofunctor ⟶ A.toSchPseudofunctor := r
    let j₀ : A.toSchPseudofunctor ⟶ P.toSchPseudofunctor := j
    let π₀ : P.toSchPseudofunctor ⟶ M.toSchPseudofunctor := π
    let t₀ : M.toSchPseudofunctor ⟶ P.toSchPseudofunctor := t
    let e₀ : r₀ ≫ j₀ ≅ t₀ := er
    let e₁ : t₀ ≫ π₀ ≅ 𝟙 M.toSchPseudofunctor := ht
    let e₂ : r₀ ≫ j₀ ≫ π₀ ≅ 𝟙 M.toSchPseudofunctor :=
      (Bicategory.associator r₀ j₀ π₀).symm ≪≫ Bicategory.whiskerRightIso e₀ π₀ ≪≫ e₁
    refine trivial_section_of_bubble_tests hM hA s (j.vcomp π) r
      e₂
      u (fun T x => unit T _ _) ?_ ?_ ?_ ?_ ?_
    · intro T x
      obtain ⟨hx,hz⟩ := zero T x
      let e := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp er ⟨op T⟩)).app x
      exact ((inv T _ _ e.hom).2 (mem T _) hx).trans hz
    · intro T x y a
      exact (inv T _ _ ((j.app ⟨op T⟩).toFunctor.map a)).2 (mem T x) (mem T y)
    · intro T V f x
      let e := (j.naturality f.op.toLoc).hom.toNatTrans.app x
      have h : O V ((P.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          ((j.app ⟨op T⟩).toFunctor.obj x)) = ⊤ :=
        (inv V _ _ e).1.symm.trans (mem V _)
      exact ((inv V _ _ e).2 (mem V _) h).trans ((nat T V f _).2 (mem T x) h)
    · intro T x y hw f
      obtain ⟨faithful,full⟩ := representableOpenImmersion_fibre_fullyFaithful j hj T
      let J := (j.app ⟨op T⟩).toFunctor
      obtain ⟨a,ha,uniq⟩ := arrows T _ _ (mem T x) (mem T y) hw f
      refine ⟨J.preimage a, ?_, ?_⟩
      · change (π.app ⟨op T⟩).toFunctor.map (J.map (J.preimage a)) = f
        rw [J.map_preimage, ha]
      · intro b hb
        apply J.map_injective
        rw [J.map_preimage]
        exact uniq (J.map b) hb
    · intro T m v hv
      obtain ⟨x,hx,hv',⟨e⟩⟩ := points T m v hv
      obtain ⟨y,⟨ey⟩⟩ := (image T x).mpr hx
      exact ⟨y, ((inv T _ _ ey.hom).2 (mem T y) hx).trans hv',
        ⟨(π.app ⟨op T⟩).toFunctor.mapIso ey ≪≫ e⟩⟩
  exact ⟨(SheafOfModules.restrictScalars.{1} (structureSheafComparison M).inv).mapIso cot ≪≫
    tr.some⟩

end HodgeAtoms.Stack
