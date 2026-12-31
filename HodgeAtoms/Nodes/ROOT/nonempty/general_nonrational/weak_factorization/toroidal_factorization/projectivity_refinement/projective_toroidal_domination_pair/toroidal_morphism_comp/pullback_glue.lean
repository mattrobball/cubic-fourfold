module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import StacksFrontier.AlgebraicGeometry.OpensCoverHom
import StacksFrontier.Deformation.Examples.Geometric.SchemesTwoOpenCover

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Cartesian squares over the members of an open cover of the base, against one separated morphism
which is an isomorphism over an open whose preimage is dense, glue to a cartesian square. -/
@[blueprint "isPullback_of_openCover_of_dense"]
theorem isPullback_of_openCover_of_dense {A Z X Y : Scheme.{u}} [IsReduced A]
    (f : A ⟶ Z) (t : Y ⟶ X) [IsSeparated t] (b : Z ⟶ X)
    (T : X.Opens) [IsIso (t ∣_ T)] (hT : Dense (f ⁻¹ᵁ b ⁻¹ᵁ T : Set A))
    {ι : Type*} (V : ι → Z.Opens) (hV : iSup V = ⊤)
    (q : ∀ i, (f ⁻¹ᵁ V i).toScheme ⟶ Y)
    (h : ∀ i, IsPullback (f ∣_ V i) (q i) ((V i).ι ≫ b) t) :
    ∃ r : A ⟶ Y, IsPullback f r b t := by
  have hq : ∀ i, q i ≫ t = (f ⁻¹ᵁ V i).ι ≫ f ≫ b := by
    intro i
    rw [← (h i).w, morphismRestrict_ι_assoc]
  -- A morphism into the preimage of `T` is determined by its composite with `t`.
  have huniq : ∀ {S : Scheme.{u}} (a a' : S ⟶ Y), a ≫ t = a' ≫ t →
      Set.range (a ≫ t) ⊆ (T : Set X) → a = a' := by
    intro S a a' haa hrange
    have hlift : ∀ c : S ⟶ Y, c ≫ t = a ≫ t → Set.range c ⊆ Set.range (t ⁻¹ᵁ T).ι := by
      rintro c hc _ ⟨s, rfl⟩
      rw [Scheme.Opens.range_ι]
      have h1 : (c ≫ t) s ∈ (T : Set X) := by
        rw [hc]
        exact hrange ⟨s, rfl⟩
      rwa [Scheme.Hom.comp_apply] at h1
    let l := IsOpenImmersion.lift (t ⁻¹ᵁ T).ι a (hlift a rfl)
    let l' := IsOpenImmersion.lift (t ⁻¹ᵁ T).ι a' (hlift a' haa.symm)
    have hl : l ≫ (t ⁻¹ᵁ T).ι = a := IsOpenImmersion.lift_fac _ _ _
    have hl' : l' ≫ (t ⁻¹ᵁ T).ι = a' := IsOpenImmersion.lift_fac _ _ _
    have : l = l' := by
      rw [← cancel_mono (t ∣_ T), ← cancel_mono T.ι, Category.assoc, Category.assoc,
        morphismRestrict_ι, ← Category.assoc, hl, ← Category.assoc, hl', haa]
    rw [← hl, ← hl', this]
  have hcover : ∀ x : A, ∃ i, x ∈ f ⁻¹ᵁ V i := by
    intro x
    have hx : f x ∈ iSup V := by
      rw [hV]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    exact ⟨i, hi⟩
  have hglue : ∀ i j,
      A.homOfLE (inf_le_left : f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j ≤ f ⁻¹ᵁ V i) ≫ q i =
        A.homOfLE (inf_le_right : f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j ≤ f ⁻¹ᵁ V j) ≫ q j := by
    intro i j
    let O : A.Opens := f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j
    have h1 : (A.homOfLE (inf_le_left : O ≤ f ⁻¹ᵁ V i) ≫ q i) ≫ t = O.ι ≫ f ≫ b := by
      rw [Category.assoc, hq i, Scheme.homOfLE_ι_assoc]
    have h2 : (A.homOfLE (inf_le_right : O ≤ f ⁻¹ᵁ V j) ≫ q j) ≫ t = O.ι ≫ f ≫ b := by
      rw [Category.assoc, hq j, Scheme.homOfLE_ι_assoc]
    let D : O.toScheme.Opens := O.ι ⁻¹ᵁ (f ⁻¹ᵁ b ⁻¹ᵁ T)
    have hD : Dense (D : Set O.toScheme) :=
      hT.preimage O.ι.isOpenEmbedding.isOpenMap
    have : IsDominant D.ι := ⟨by
      rw [DenseRange, Scheme.Opens.range_ι]
      exact hD⟩
    refine ext_of_isDominant_of_isSeparated t (h1.trans h2.symm) D.ι (huniq _ _ ?_ ?_)
    · rw [Category.assoc D.ι, Category.assoc D.ι, h1, h2]
    · rintro _ ⟨d, rfl⟩
      rw [Category.assoc D.ι, h1, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
        Scheme.Hom.comp_apply]
      exact d.2
  obtain ⟨r, hr, -⟩ := Stacks.AlgebraicGeometry.Scheme.existsUnique_hom_of_opens_cover
    (fun i => f ⁻¹ᵁ V i) hcover q hglue
  have hcov : TopologicalSpace.IsOpenCover (fun i => f ⁻¹ᵁ V i) :=
    top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (hcover x)
  have hw : f ≫ b = r ≫ t := by
    refine (A.openCoverOfIsOpenCover _ hcov).hom_ext _ _ fun i => ?_
    change (f ⁻¹ᵁ V i).ι ≫ f ≫ b = (f ⁻¹ᵁ V i).ι ≫ r ≫ t
    rw [← Category.assoc (f ⁻¹ᵁ V i).ι r t, hr i, hq i]
  refine ⟨r, Stacks.Deformation.Examples.isPullback_of_iSup_eq_top hw V hV fun i => ?_⟩
  have h3 := h i
  rw [← hr i] at h3
  exact h3

end HodgeAtoms
