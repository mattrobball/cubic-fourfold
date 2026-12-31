module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace HodgeAtoms

/-!
# Restrict helpers for scheme gluing: extensionality over a dense open, and monomorphism
and density of preimages under restriction morphisms.
-/

/-- Two morphisms into the source of a separated morphism `g` that is a monomorphism over an open
`U` agree once their composites with `g` agree and the preimage of `U` is dense in a reduced
source. -/
theorem hom_ext_over {W P T : Scheme.{u}} {U : W.Opens} (g : P ⟶ W)
    [IsSeparated g] [IsReduced T] (hU : Mono (g ∣_ U)) (a b : T ⟶ P)
    (hab : a ≫ g = b ≫ g) (hd : Dense (((a ≫ g) ⁻¹ᵁ U : T.Opens) : Set T)) : a = b := by
  set O := (a ≫ g) ⁻¹ᵁ U with hO
  have : IsDominant O.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hd⟩
  refine ext_of_isDominant_of_isSeparated g hab O.ι ?_
  have hf : Set.range (O.ι ≫ a).base ⊆ Set.range (g ⁻¹ᵁ U).ι.base := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact x.2
  have hg : Set.range (O.ι ≫ b).base ⊆ Set.range (g ⁻¹ᵁ U).ι.base := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hx : (b ≫ g).base x.1 ∈ U := by rw [← hab]; exact x.2
    exact hx
  rw [← IsOpenImmersion.lift_fac (g ⁻¹ᵁ U).ι _ hf, ← IsOpenImmersion.lift_fac (g ⁻¹ᵁ U).ι _ hg]
  congr 1
  have hm : Mono ((g ⁻¹ᵁ U).ι ≫ g) := by
    haveI := hU
    rw [← morphismRestrict_ι]
    infer_instance
  rw [← cancel_mono ((g ⁻¹ᵁ U).ι ≫ g), ← Category.assoc, ← Category.assoc,
    IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac]
  simp [hab]

/-- Restricting a morphism that is a monomorphism over `U` to `V`, then to the part of `V` over
`U`, is still a monomorphism. -/
theorem mono_morphismRestrict_preimage {W P : Scheme.{u}} (f : P ⟶ W)
    {U : W.Opens} (hU : Mono (f ∣_ U)) (V : W.Opens) :
    Mono ((f ∣_ V) ∣_ (V.ι ⁻¹ᵁ U)) := by
  refine ⟨?_⟩
  intro Z a b hab
  haveI := hU
  have happly : ∀ x : (f ⁻¹ᵁ V).toScheme, ((f ∣_ V) x).1 = f x.1 :=
    fun x => morphismRestrict_base_coe f V x
  have hrange : ∀ c : Z ⟶ ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U)).toScheme,
      Set.range (c ≫ ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U)).ι ≫ (f ⁻¹ᵁ V).ι).base ⊆
        Set.range (f ⁻¹ᵁ U).ι.base := by
    intro c y hy
    obtain ⟨z, rfl⟩ := hy
    rw [Scheme.Opens.range_ι]
    have hz : ((f ∣_ V) (c z).1).1 ∈ U := (c z).2
    rw [happly] at hz
    exact hz
  set aa := IsOpenImmersion.lift (f ⁻¹ᵁ U).ι
    (a ≫ ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U)).ι ≫ (f ⁻¹ᵁ V).ι) (hrange a) with haa
  set bb := IsOpenImmersion.lift (f ⁻¹ᵁ U).ι
    (b ≫ ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U)).ι ≫ (f ⁻¹ᵁ V).ι) (hrange b) with hbb
  have ej : (((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U)).ι ≫ (f ⁻¹ᵁ V).ι) ≫ f =
      ((f ∣_ V) ∣_ (V.ι ⁻¹ᵁ U)) ≫ (V.ι ⁻¹ᵁ U).ι ≫ V.ι := by
    rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, ← morphismRestrict_ι]
    simp only [Category.assoc]
  have h1 : aa ≫ (f ∣_ U) = bb ≫ (f ∣_ U) := by
    apply (cancel_mono U.ι).mp
    have ea : (aa ≫ (f ∣_ U)) ≫ U.ι =
        a ≫ ((((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U)).ι ≫ (f ⁻¹ᵁ V).ι) ≫ f) := by
      rw [haa, Category.assoc, morphismRestrict_ι, ← Category.assoc,
        IsOpenImmersion.lift_fac]
      simp only [Category.assoc]
    have eb : (bb ≫ (f ∣_ U)) ≫ U.ι =
        b ≫ ((((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U)).ι ≫ (f ⁻¹ᵁ V).ι) ≫ f) := by
      rw [hbb, Category.assoc, morphismRestrict_ι, ← Category.assoc,
        IsOpenImmersion.lift_fac]
      simp only [Category.assoc]
    rw [ea, eb, ej]
    simp only [← Category.assoc, hab]
  have hab2 : aa = bb := (cancel_mono (f ∣_ U)).mp h1
  apply (cancel_mono (((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U)).ι ≫ (f ⁻¹ᵁ V).ι)).mp
  have hfa : aa ≫ (f ⁻¹ᵁ U).ι = a ≫ ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U)).ι ≫ (f ⁻¹ᵁ V).ι := by
    rw [haa]; exact IsOpenImmersion.lift_fac _ _ _
  have hfb : bb ≫ (f ⁻¹ᵁ U).ι = b ≫ ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U)).ι ≫ (f ⁻¹ᵁ V).ι := by
    rw [hbb]; exact IsOpenImmersion.lift_fac _ _ _
  rw [← hfa, ← hfb, hab2]

/-- A morphism that is a monomorphism over `U`, restricted to `V` and followed by the inclusion
`V ⟶ W`, is still a monomorphism over `U`. -/
theorem mono_morphismRestrict_comp_morphismRestrict_ι {W P : Scheme.{u}} (f : P ⟶ W)
    {U : W.Opens} (hU : Mono (f ∣_ U)) (V : W.Opens) :
    Mono (((f ∣_ V) ≫ V.ι) ∣_ U) := by
  refine ⟨?_⟩
  intro Z a b hab
  haveI := hU
  have happly : ∀ x : (f ⁻¹ᵁ V).toScheme, ((f ∣_ V) x).1 = f x.1 :=
    fun x => morphismRestrict_base_coe f V x
  have hrange : ∀ c : Z ⟶ (((f ∣_ V) ≫ V.ι) ⁻¹ᵁ U).toScheme,
      Set.range (c ≫ (((f ∣_ V) ≫ V.ι) ⁻¹ᵁ U).ι ≫ (f ⁻¹ᵁ V).ι).base ⊆
        Set.range (f ⁻¹ᵁ U).ι.base := by
    intro c y hy
    obtain ⟨z, rfl⟩ := hy
    rw [Scheme.Opens.range_ι]
    have hz : f (c z).1.1 ∈ U := by
      have hz3 : ((f ∣_ V) ≫ V.ι) (c z).1 ∈ U := (c z).2
      have hpt : ((f ∣_ V) ≫ V.ι) (c z).1 = f (c z).1.1 := by
        rw [Scheme.Hom.comp_apply]
        show ((f ∣_ V) (c z).1).1 = f (c z).1.1
        exact morphismRestrict_base_coe f V (c z).1
      rwa [hpt] at hz3
    exact hz
  set aa := IsOpenImmersion.lift (f ⁻¹ᵁ U).ι
    (a ≫ (((f ∣_ V) ≫ V.ι) ⁻¹ᵁ U).ι ≫ (f ⁻¹ᵁ V).ι) (hrange a) with haa
  set bb := IsOpenImmersion.lift (f ⁻¹ᵁ U).ι
    (b ≫ (((f ∣_ V) ≫ V.ι) ⁻¹ᵁ U).ι ≫ (f ⁻¹ᵁ V).ι) (hrange b) with hbb
  have ej : ((((f ∣_ V) ≫ V.ι) ⁻¹ᵁ U).ι ≫ (f ⁻¹ᵁ V).ι) ≫ f =
      (((f ∣_ V) ≫ V.ι) ∣_ U) ≫ U.ι := by
    simp only [Category.assoc, morphismRestrict_ι]
  have h1 : aa ≫ (f ∣_ U) = bb ≫ (f ∣_ U) := by
    apply (cancel_mono U.ι).mp
    have ea : (aa ≫ (f ∣_ U)) ≫ U.ι =
        a ≫ ((((f ∣_ V) ≫ V.ι) ⁻¹ᵁ U).ι ≫ (f ⁻¹ᵁ V).ι) ≫ f := by
      rw [haa, Category.assoc, morphismRestrict_ι f U, ← Category.assoc,
        IsOpenImmersion.lift_fac]
      simp only [Category.assoc]
    have eb : (bb ≫ (f ∣_ U)) ≫ U.ι =
        b ≫ ((((f ∣_ V) ≫ V.ι) ⁻¹ᵁ U).ι ≫ (f ⁻¹ᵁ V).ι) ≫ f := by
      rw [hbb, Category.assoc, morphismRestrict_ι f U, ← Category.assoc,
        IsOpenImmersion.lift_fac]
      simp only [Category.assoc]
    rw [ea, eb, ej]
    simp only [← Category.assoc, hab]
  have hab2 : aa = bb := (cancel_mono (f ∣_ U)).mp h1
  apply (cancel_mono ((((f ∣_ V) ≫ V.ι) ⁻¹ᵁ U).ι ≫ (f ⁻¹ᵁ V).ι)).mp
  have hfa : aa ≫ (f ⁻¹ᵁ U).ι = a ≫ (((f ∣_ V) ≫ V.ι) ⁻¹ᵁ U).ι ≫ (f ⁻¹ᵁ V).ι := by
    rw [haa]; exact IsOpenImmersion.lift_fac _ _ _
  have hfb : bb ≫ (f ⁻¹ᵁ U).ι = b ≫ (((f ∣_ V) ≫ V.ι) ⁻¹ᵁ U).ι ≫ (f ⁻¹ᵁ V).ι := by
    rw [hbb]; exact IsOpenImmersion.lift_fac _ _ _
  rw [← hfa, ← hfb, hab2]

/-- The preimage of a dense open under a restriction morphism is dense. -/
theorem dense_preimage_morphismRestrict {W P : Scheme.{u}} (f : P ⟶ W)
    {U : W.Opens} (hd : Dense ((f ⁻¹ᵁ U : P.Opens) : Set P)) (V : W.Opens) :
    Dense (((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U) : ((f ⁻¹ᵁ V).toScheme).Opens) :
      Set ((f ⁻¹ᵁ V).toScheme)) := by
  have happly : ∀ x : (f ⁻¹ᵁ V).toScheme, ((f ∣_ V) x).1 = f x.1 :=
    fun x => morphismRestrict_base_coe f V x
  have hset : (((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U) : ((f ⁻¹ᵁ V).toScheme).Opens) :
        Set ((f ⁻¹ᵁ V).toScheme)) =
      ⇑(f ⁻¹ᵁ V).ι ⁻¹' ((f ⁻¹ᵁ U : P.Opens) : Set P) := by
    ext t
    show ((f ∣_ V) t).1 ∈ U ↔ f t.1 ∈ U
    rw [happly]
  rw [hset]
  exact hd.preimage (f ⁻¹ᵁ V).ι.isOpenEmbedding.isOpenMap

end HodgeAtoms
