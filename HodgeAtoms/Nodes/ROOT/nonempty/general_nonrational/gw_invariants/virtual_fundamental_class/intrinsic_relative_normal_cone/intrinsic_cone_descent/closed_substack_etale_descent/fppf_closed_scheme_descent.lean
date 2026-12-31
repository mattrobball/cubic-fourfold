module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_order_reflection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_effectivity

/-!
# Fppf descent of native ideal sheaves

The two proof obligations are effectivity (including affine descent and Zariski gluing)
and reflection of ideal inclusion. All remaining assertions are proved from them using
native ideal sheaves, their full kernels, and scheme-theoretic pullbacks.
-/

public section

universe u v w

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace HodgeAtoms.FppfClosedSchemeDescent



/-- Descent, order, arbitrary base change, closed immersions and fppf refinements. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent"]
theorem fppf_closed_scheme_descent
    {A : Type v} {T : Scheme.{u}} {Ta : A → Scheme.{u}}
    (p : ∀ a, Ta a ⟶ T) [∀ a, Flat (p a)] [∀ a, LocallyOfFinitePresentation (p a)]
    (hcover : ∀ t : T, ∃ a x, p a x = t)
    (Ja : ∀ a, (Ta a).IdealSheafData)
    (hcompat : ∀ a b,
      (Ja a).comap (pullback.fst (p a) (p b)) =
        (Ja b).comap (pullback.snd (p a) (p b))) :
    ∃ J : T.IdealSheafData,
      (∀ a, J.comap (p a) = Ja a) ∧
      (∀ K : T.IdealSheafData, (∀ a, K.comap (p a) = Ja a) → K = J) ∧
      (∃ e : T.IdealSheafData ≃o
        {K : ∀ a, (Ta a).IdealSheafData //
          ∀ a b, (K a).comap (pullback.fst (p a) (p b)) =
            (K b).comap (pullback.snd (p a) (p b))},
        ∀ K a, (e K).val a = K.comap (p a)) ∧
      (∀ (T' : Scheme.{u}) (q : T' ⟶ T),
        (∀ a, (J.comap q).comap (pullback.snd (p a) q) =
          (Ja a).comap (pullback.fst (p a) q)) ∧
        (∀ K : T'.IdealSheafData,
          (∀ a, K.comap (pullback.snd (p a) q) =
            (Ja a).comap (pullback.fst (p a) q)) → K = J.comap q)) ∧
      IsClosedImmersion J.subschemeι ∧
      (∀ a, ∃! e : (Ja a).subscheme ≅ pullback (p a) J.subschemeι,
        e.hom ≫ pullback.fst (p a) J.subschemeι = (Ja a).subschemeι) ∧
      (∀ a b, ∃! e :
        ((Ja a).comap (pullback.fst (p a) (p b))).subscheme ≅
          ((Ja b).comap (pullback.snd (p a) (p b))).subscheme,
        e.hom ≫ ((Ja b).comap (pullback.snd (p a) (p b))).subschemeι =
          ((Ja a).comap (pullback.fst (p a) (p b))).subschemeι) ∧
      (∀ (W : Scheme.{u}) (a b : A) (ra : W ⟶ Ta a) (rb : W ⟶ Ta b),
        ra ≫ p a = rb ≫ p b →
        ∃! e : ((Ja a).comap ra).subscheme ≅ ((Ja b).comap rb).subscheme,
          e.hom ≫ ((Ja b).comap rb).subschemeι = ((Ja a).comap ra).subschemeι) ∧
      (∀ (W : Scheme.{u}) (a b c : A)
        (ra : W ⟶ Ta a) (rb : W ⟶ Ta b) (rc : W ⟶ Ta c)
        (eab : ((Ja a).comap ra).subscheme ≅ ((Ja b).comap rb).subscheme)
        (ebc : ((Ja b).comap rb).subscheme ≅ ((Ja c).comap rc).subscheme)
        (eac : ((Ja a).comap ra).subscheme ≅ ((Ja c).comap rc).subscheme),
        eab.hom ≫ ((Ja b).comap rb).subschemeι = ((Ja a).comap ra).subschemeι →
        ebc.hom ≫ ((Ja c).comap rc).subschemeι = ((Ja b).comap rb).subschemeι →
        eac.hom ≫ ((Ja c).comap rc).subschemeι = ((Ja a).comap ra).subschemeι →
        eab ≪≫ ebc = eac) ∧
      (∀ (Za : A → Scheme.{u}) (ia : ∀ a, Za a ⟶ Ta a),
        (∀ a, IsClosedImmersion (ia a)) →
        (∀ a, (ia a).ker = Ja a) →
        ∀ a, ∃! e : Za a ≅ pullback (p a) J.subschemeι,
          e.hom ≫ pullback.fst (p a) J.subschemeι = ia a) ∧
      (∀ (Z : Scheme.{u}) (i : Z ⟶ T), IsClosedImmersion i →
        (∀ a, i.ker.comap (p a) = Ja a) →
        ∃! e : Z ≅ J.subscheme, e.hom ≫ J.subschemeι = i) ∧
      (∀ (B : Type w) (Tb : B → Scheme.{u}) (r : ∀ b, Tb b ⟶ T),
        (∀ b, Flat (r b)) → (∀ b, LocallyOfFinitePresentation (r b)) →
        (∀ t : T, ∃ b x, r b x = t) →
        ∀ (α : B → A) (s : ∀ b, Tb b ⟶ Ta (α b)),
          (∀ b, s b ≫ p (α b) = r b) →
          (∀ K : T.IdealSheafData,
            (∀ b, K.comap (r b) = (Ja (α b)).comap (s b)) ↔ K = J) ∧
          (∀ I K : T.IdealSheafData,
            I ≤ K ↔ ∀ b, I.comap (r b) ≤ K.comap (r b)) ∧
          (∀ I K : T.IdealSheafData,
            (∃ f : K.subscheme ⟶ I.subscheme, f ≫ I.subschemeι = K.subschemeι) ↔
            ∀ b, ∃ f : (K.comap (r b)).subscheme ⟶ (I.comap (r b)).subscheme,
              f ≫ (I.comap (r b)).subschemeι = (K.comap (r b)).subschemeι)) := by
  classical
  have hle (I K : T.IdealSheafData) :
      I ≤ K ↔ ∀ a, I.comap (p a) ≤ K.comap (p a) :=
    ⟨fun h a ↦ comap_mono (p a) h, ideal_order_reflection p hcover I K⟩
  have heq (I K : T.IdealSheafData)
      (h : ∀ a, I.comap (p a) = K.comap (p a)) : I = K :=
    le_antisymm ((hle I K).mpr fun a ↦ (h a).le)
      ((hle K I).mpr fun a ↦ (h a).symm.le)
  have hiso {X Z₁ Z₂ : Scheme.{u}} (i₁ : Z₁ ⟶ X) (i₂ : Z₂ ⟶ X)
      [IsClosedImmersion i₁] [IsClosedImmersion i₂]
      (h : i₁.ker = i₂.ker) :
      ∃! e : Z₁ ≅ Z₂, e.hom ≫ i₂ = i₁ := by
    let f := IsClosedImmersion.lift i₂ i₁ h.symm.le
    have : IsIso f := IsClosedImmersion.isIso_lift i₂ i₁ h.symm
    refine ⟨asIso f, IsClosedImmersion.lift_fac i₂ i₁ h.symm.le, ?_⟩
    intro e he
    apply Iso.ext
    apply (cancel_mono i₂).mp
    exact he.trans (IsClosedImmersion.lift_fac i₂ i₁ h.symm.le).symm
  obtain ⟨J, hJ⟩ := ideal_effectivity p hcover Ja hcompat
  refine ⟨J, hJ, ?_, ?_, ?_, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hK
    exact heq K J fun a ↦ (hK a).trans (hJ a).symm
  · let C := {K : ∀ a, (Ta a).IdealSheafData //
        ∀ a b, (K a).comap (pullback.fst (p a) (p b)) =
          (K b).comap (pullback.snd (p a) (p b))}
    let F : T.IdealSheafData → C := fun K ↦ ⟨fun a ↦ K.comap (p a), by
      intro a b
      rw [← comap_comp, ← comap_comp, pullback.condition]⟩
    have hF : Function.Bijective F := by
      constructor
      · intro I K h
        exact heq I K fun a ↦ congrArg (fun L : C ↦ L.val a) h
      · intro K
        obtain ⟨I, hI⟩ := ideal_effectivity p hcover K.val K.property
        refine ⟨I, ?_⟩
        apply Subtype.ext
        exact funext hI
    let e : T.IdealSheafData ≃o C :=
      { toEquiv := Equiv.ofBijective F hF
        map_rel_iff' := by
          intro I K
          exact (hle I K).symm }
    exact ⟨e, fun _ _ ↦ rfl⟩
  · intro T' q
    have hc : ∀ t : T', ∃ a x, pullback.snd (p a) q x = t := by
      intro t
      obtain ⟨a, x, hx⟩ := hcover (q t)
      obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback x t hx
      exact ⟨a, z, hz⟩
    have hb a : (J.comap q).comap (pullback.snd (p a) q) =
        (Ja a).comap (pullback.fst (p a) q) := by
      rw [← comap_comp, ← hJ a, ← comap_comp, pullback.condition]
    refine ⟨hb, ?_⟩
    intro K hK
    apply le_antisymm
    · exact ideal_order_reflection (fun a ↦ pullback.snd (p a) q) hc K (J.comap q)
        fun a ↦ ((hK a).trans (hb a).symm).le
    · exact ideal_order_reflection (fun a ↦ pullback.snd (p a) q) hc (J.comap q) K
        fun a ↦ ((hb a).trans (hK a).symm).le
  · intro a
    rw [← hJ a]
    refine ⟨J.comapIso (p a), comapIso_hom_fst J (p a), ?_⟩
    intro e he
    apply Iso.ext
    apply (cancel_mono (pullback.fst (p a) J.subschemeι)).mp
    exact he.trans (comapIso_hom_fst J (p a)).symm
  · intro a b
    apply hiso
    simpa only [ker_subschemeι] using hcompat a b
  · intro W a b ra rb h
    apply hiso
    simp only [ker_subschemeι]
    rw [← hJ a, ← hJ b, ← comap_comp, ← comap_comp, h]
  · intro W a b c ra rb rc eab ebc eac hab hbc hac
    apply Iso.ext
    apply (cancel_mono ((Ja c).comap rc).subschemeι).mp
    change (eab.hom ≫ ebc.hom) ≫ _ = eac.hom ≫ _
    rw [Category.assoc, hbc, hab, hac]
  · intro Za ia hi hk a
    let : IsClosedImmersion (ia a) := hi a
    apply hiso
    rw [hk a, ker_fst_of_isClosedImmersion, ker_subschemeι, hJ]
  · intro Z i hi hk
    let : IsClosedImmersion i := hi
    apply hiso
    rw [ker_subschemeι]
    exact heq _ _ fun a ↦ (hk a).trans (hJ a).symm
  · intro B Tb r hr hfp hc α s hs
    let : ∀ b, Flat (r b) := hr
    have hJr b : J.comap (r b) = (Ja (α b)).comap (s b) := by
      rw [← hs b, comap_comp, hJ]
    have horder (I K : T.IdealSheafData) :
        I ≤ K ↔ ∀ b, I.comap (r b) ≤ K.comap (r b) :=
      ⟨fun h b ↦ comap_mono (r b) h, ideal_order_reflection r hc I K⟩
    refine ⟨?_, horder, ?_⟩
    · intro K
      constructor
      · intro hK
        apply le_antisymm
        · exact ideal_order_reflection r hc K J fun b ↦ ((hK b).trans (hJr b).symm).le
        · exact ideal_order_reflection r hc J K fun b ↦ ((hJr b).trans (hK b).symm).le
      · rintro rfl
        exact hJr
    · have hfactor {X : Scheme.{u}} (I K : X.IdealSheafData) :
          (∃ f : K.subscheme ⟶ I.subscheme, f ≫ I.subschemeι = K.subschemeι) ↔
          I ≤ K := by
        constructor
        · rintro ⟨f, hf⟩
          rw [← I.ker_subschemeι, ← K.ker_subschemeι, ← hf]
          exact Scheme.Hom.le_ker_comp f I.subschemeι
        · intro h
          exact ⟨inclusion h, inclusion_subschemeι h⟩
      intro I K
      simp only [hfactor, horder]

end HodgeAtoms.FppfClosedSchemeDescent
